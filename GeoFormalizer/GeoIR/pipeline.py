"""
End-to-end pipeline: natural language -> GeoIR -> Lean -> pass/fail.

`run_dataset` drives the whole flow over `data/geometry_problems.json`;
`run_demo` runs the offline path (hand-written GeoIR few-shots through
transpile + Lean check) so the back half can be exercised without an API key.
"""

from __future__ import annotations

import json
from dataclasses import asdict
from pathlib import Path

from .IR import lint
from .Eval import project_root, run_files, summarize, write_report
from .Transpile import transpile

GENERATED_DIR = project_root() / "results" / "formalizer" / "generated"
RESULTS_DIR = project_root() / "results" / "formalizer" / "reports"
DATA_PATH = project_root() / "data" / "geometry_problems.json"


def _write_lean(problem_id: str, lean_code: str, out_dir: Path,
                informal: str | None = None) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    from .Transpile.template import lean_ident, with_informal
    if informal:
        lean_code = with_informal(lean_code, informal)
    path = out_dir / f"{lean_ident(problem_id)}.lean"
    path.write_text(lean_code, encoding="utf-8")
    return path


def load_problems(data_path: Path | str = DATA_PATH) -> list[dict]:
    data = json.loads(Path(data_path).read_text(encoding="utf-8"))
    return data["problems"] if isinstance(data, dict) else data


# --------------------------------------------------------------------------
# Concurrency: threads (in-process) or processes (sharded across the OS).
#
# `batch_size` gives in-process thread concurrency over LLM conversations —
# right for API backends. The `claude` CLI backend, though, holds a per-process
# login session and trips session limits under many concurrent conversations,
# so for it we want true OS-process parallelism (`--procs N`). Both reuse the
# SAME module-level worker: a per-process context (translator/prover + config)
# is populated once — in the main process for the thread path, and in each
# child via the ProcessPoolExecutor initializer — so the worker pickles cleanly
# (no closures) and one code path serves both.
# --------------------------------------------------------------------------

_IR_CTX: dict = {}      # context for the GeoIR worker
_LEAN_CTX: dict = {}     # context for the no-IR Lean-baseline worker


def _execute(items, *, worker, procs: int, batch_size: int,
             proc_init, proc_initargs):
    """Yield ``worker(idx, item)`` results as they complete.

    ``procs > 1`` distributes items across that many OS processes (each set up
    via ``proc_init(*proc_initargs)``); otherwise ``batch_size`` threads run
    in-process; ``batch_size == 1`` is plain sequential. Results stream back via
    ``as_completed`` so a progress bar in the caller stays live.
    """
    procs = max(1, procs or 1)
    batch_size = max(1, batch_size)
    if procs > 1:
        from concurrent.futures import ProcessPoolExecutor, as_completed
        with ProcessPoolExecutor(max_workers=procs, initializer=proc_init,
                                 initargs=proc_initargs) as pool:
            futs = [pool.submit(worker, i, it) for i, it in enumerate(items)]
            for fut in as_completed(futs):
                yield fut.result()
    elif batch_size > 1:
        from concurrent.futures import ThreadPoolExecutor, as_completed
        with ThreadPoolExecutor(max_workers=batch_size) as pool:
            futs = [pool.submit(worker, i, it) for i, it in enumerate(items)]
            for fut in as_completed(futs):
                yield fut.result()
    else:
        for i, it in enumerate(items):
            yield worker(i, it)


def _init_ir_worker(model, llm_backend, timeout, out_dir, prove,
                     simp_grind, translator=None, faithful_judge=None,
                     samples=1, faithful_threshold=0.5, faithful_repairs=1,
                     model_finder=False, mf_restarts=60):
    """Populate the GeoIR worker context (one translator per process).

    When ``samples>1``, a ``faithful_judge``, or ``model_finder`` is given,
    builds a per-process faithfulness scorer + :class:`FaithfulConfig` so each
    worker does faithfulness-guided generation (best-of-N + model-finder /
    structural / judge repair)."""
    if translator is None:
        from .LLM import DEFAULT_MODEL, GeoIRTranslator
        translator = GeoIRTranslator(model=model or DEFAULT_MODEL,
                                      backend=llm_backend, timeout=timeout)
    faithful = None
    if (samples > 1 or faithful_judge or faithful_threshold != 0.5
            or model_finder):
        from .LLM.client import FaithfulConfig
        from .Eval import make_inloop_scorer
        scorer, _ = make_inloop_scorer(faithful_judge,
                                       threshold=faithful_threshold)
        faithful = FaithfulConfig(samples=samples, threshold=faithful_threshold,
                                  judge_repairs=faithful_repairs, scorer=scorer,
                                  model_finder=model_finder,
                                  mf_restarts=mf_restarts)
    _IR_CTX.update(translator=translator,
                    out_dir=Path(out_dir), prove=prove, simp_grind=simp_grind,
                    faithful=faithful)


def _ir_worker(idx: int, p: dict):
    """Translate + transpile one problem. Returns (idx, envelope, log_lines,
    generated_entry_or_None). Pure-ish: no shared mutation."""
    c = _IR_CTX
    translator = c["translator"]
    out_dir, prove, simp_grind = c["out_dir"], c["prove"], c["simp_grind"]
    faithful = c.get("faithful")
    pid = p.get("id", "problem")
    lines = [f"[translate] {pid}: {p['problem_nl'][:70]}..."]
    try:
        tr = translator.translate_problem(p, faithful=faithful)
    except Exception as e:  # noqa: BLE001 - never let one problem abort the run
        # TranslationError is the expected case, but lint/parse can also raise
        # e.g. RecursionError on pathological model output; isolate any failure
        # to this single problem.
        lines.append(f"  translator error: {e}")
        env = {
            "id": pid, "problem_nl": p.get("problem_nl", ""),
            "geoir": "", "answer": None, "comment": "",
            "lint_ok": False, "lint_errors": [],
            "attempts": 0, "translator_error": str(e),
            "tags": p.get("tags", []),
            "difficulty": p.get("difficulty"),
            "transpile_ok": False,
        }
        return idx, env, lines, None
    env = tr.to_envelope()
    env["tags"] = p.get("tags", [])
    env["difficulty"] = p.get("difficulty")
    if not tr.ok:
        lines.append(f"  lint failed after {tr.attempts} attempt(s): "
                     f"{tr.lint_errors}")
        env["transpile_ok"] = False
        return idx, env, lines, None
    try:
        res = transpile(pid, tr.geoir,
                        tags=p.get("tags"), prove=prove,
                        simp_grind=simp_grind)
        path = _write_lean(pid, res.lean_code, out_dir,
                           informal=p.get("problem_nl"))
        env["transpile_ok"] = True
        env["lean_file"] = str(path)
        lines.append(f"  -> {path.name}  (strategy: {res.strategy})")
        return idx, env, lines, (pid, str(path))
    except Exception as e:                       # noqa: BLE001
        env["transpile_ok"] = False
        env["transpile_error"] = str(e)
        lines.append(f"  transpile failed: {e}")
        return idx, env, lines, None


def _init_lean_worker(model, llm_backend, timeout, prove, out_dir,
                      translator=None):
    """Populate the no-IR Lean-baseline worker context."""
    if translator is None:
        from .LLM import LeanTranslator
        from .LLM.lean_baseline import DEFAULT_MODEL
        translator = LeanTranslator(model=model or DEFAULT_MODEL,
                                    backend=llm_backend, timeout=timeout,
                                    prove=prove)
    _LEAN_CTX.update(translator=translator, out_dir=Path(out_dir))


def _lean_worker(idx: int, p: dict):
    """Translate one problem straight to Lean (no GeoIR). Same return shape as
    :func:`_ir_worker`."""
    from .LLM.lean_baseline import normalize_lean
    from .Transpile.template import header, lean_ident
    c = _LEAN_CTX
    translator, out_dir = c["translator"], c["out_dir"]
    pid = p.get("id", "problem")
    lines = [f"[lean-baseline] {pid}: {p['problem_nl'][:70]}..."]
    try:
        tr = translator.translate_problem(p)
    except Exception as e:                    # noqa: BLE001
        lines.append(f"  translator error: {e}")
        env = {"id": pid, "problem_nl": p.get("problem_nl", ""),
               "lean": "", "answer": None, "comment": "", "lint_ok": False,
               "lint_errors": [], "attempts": 0, "translator_error": str(e),
               "tags": p.get("tags", []), "difficulty": p.get("difficulty"),
               "transpile_ok": False}
        return idx, env, lines, None
    env = tr.to_envelope()
    env["tags"] = p.get("tags", [])
    env["difficulty"] = p.get("difficulty")
    if not tr.ok:
        lines.append(f"  lint failed after {tr.attempts} attempt(s): "
                     f"{tr.lint_errors}")
        env["transpile_ok"] = False
        return idx, env, lines, None
    # Wrap the model's theorem in the standard header (imports + options) and
    # give it a stable, id-derived name.
    name = lean_ident(pid)
    body = normalize_lean(tr.lean, name)
    lean_code = header(pid, "lean_baseline",
                       ["GeoIR.IR.GeoIR",
                        "GeoTheorem.Euclidean"]) + body
    if not lean_code.endswith("\n"):
        lean_code += "\n"
    path = _write_lean(pid, lean_code, out_dir, informal=p.get("problem_nl"))
    env["transpile_ok"] = True
    env["lean_file"] = str(path)
    lines.append(f"  -> {path.name}")
    return idx, env, lines, (pid, str(path))


# --------------------------------------------------------------------------
# Full pipeline (needs the Claude API)
# --------------------------------------------------------------------------


def run_dataset(*, data_path: Path | str = DATA_PATH,
                limit: int | None = None, problem_ids: list[str] | None = None,
                out_dir: Path = GENERATED_DIR, results_dir: Path = RESULTS_DIR,
                check: bool = False, prove: bool = False,
                simp_grind: bool = False,
                workers: int = 4, batch_size: int = 1, procs: int = 1,
                timeout: int = 300, model: str | None = None,
                llm_backend: str = "auto", translator=None,
                faithful_judge: str | None = None, samples: int = 1,
                faithful_threshold: float = 0.5, faithful_repairs: int = 1,
                model_finder: bool = False, mf_restarts: int = 60,
                log=print) -> dict:
    """Translate, transpile, and (optionally) Lean-check the demo dataset.

    ``batch_size`` controls how many problems are translated in parallel via
    in-process threads (each worker drives its own LLM conversation;
    ``translate_problem`` is stateless across calls). ``procs`` instead spreads
    the problems across that many OS processes — use it for the `claude` CLI
    backend, whose per-process login session trips limits under thread
    concurrency. ``workers`` controls the downstream Lean check.
    """
    from tqdm import tqdm

    problems = load_problems(data_path)
    if problem_ids:
        problems = [p for p in problems if p.get("id") in set(problem_ids)]
    if limit:
        problems = problems[:limit]

    if procs and procs > 1 and translator is not None:
        raise ValueError("cannot inject a translator with procs>1 "
                         "(it can't cross the process boundary)")
    # Set up the shared worker context in this process (used by the thread /
    # sequential paths) — also surfaces config errors eagerly. Child processes
    # re-run the initializer themselves.
    _init_ir_worker(model, llm_backend, timeout, str(out_dir), prove,
                     simp_grind, translator, faithful_judge, samples,
                     faithful_threshold, faithful_repairs, model_finder,
                     mf_restarts)

    # Preserve input order in envelopes/generated even when workers complete
    # out of order — keeps translations.json deterministic across batch sizes.
    envelopes_by_idx: dict[int, dict] = {}
    generated_by_idx: dict[int, tuple[str, str]] = {}

    bar = tqdm(total=len(problems), desc="formalize",
               unit="prob", dynamic_ncols=True)
    try:
        results_iter = _execute(
            problems, worker=_ir_worker, procs=procs, batch_size=batch_size,
            proc_init=_init_ir_worker,
            proc_initargs=(model, llm_backend, timeout, str(out_dir),
                           prove, simp_grind, None, faithful_judge, samples,
                           faithful_threshold, faithful_repairs, model_finder,
                           mf_restarts))
        for idx, env, lines, gen in results_iter:
            for ln in lines:
                tqdm.write(ln)
            envelopes_by_idx[idx] = env
            if gen is not None:
                generated_by_idx[idx] = gen
            bar.update(1)
            bar.set_postfix(
                ok=sum(1 for e in envelopes_by_idx.values() if e.get("lint_ok")),
                gen=len(generated_by_idx))
    finally:
        bar.close()

    envelopes = [envelopes_by_idx[i] for i in range(len(problems))]
    generated = [generated_by_idx[i] for i in range(len(problems))
                 if i in generated_by_idx]

    results_dir = Path(results_dir)
    results_dir.mkdir(parents=True, exist_ok=True)
    (results_dir / "translations.json").write_text(
        json.dumps(envelopes, indent=2), encoding="utf-8")

    summary: dict = {
        "backend": "irlean",
        "total": len(problems),
        "translated_ok": sum(1 for e in envelopes if e.get("lint_ok")),
        "generated": len(generated),
        "translations_report": str(results_dir / "translations.json"),
    }

    if check and generated:
        log(f"[check] running lean on {len(generated)} file(s)...")
        results = run_files(generated, workers=workers, timeout=timeout,
                            on_result=lambda r: log(
                                f"  {r.status:18} {r.problem_id}"))
        report = summarize(results)
        write_report(report, results_dir / "eval.json")
        summary["eval"] = {
            "counts": report.counts,
            "solve_rate": round(report.solve_rate, 4),
            "formalize_rate": round(report.formalize_rate, 4),
            "report": str(results_dir / "eval.json"),
        }
    return summary


# --------------------------------------------------------------------------
# Proving experiment: how far does the uniform tactic close the statements?
# --------------------------------------------------------------------------


def run_reprove(entries: list[dict], *,
                out_dir: Path = GENERATED_DIR, results_dir: Path = RESULTS_DIR,
                simp_grind: bool = False, tolerant: bool = False,
                ids: set[str] | None = None,
                workers: int = 4, timeout: int = 300, log=print) -> dict:
    """Re-transpile existing GeoIR formalizations WITH a proof attempt and
    measure how many the uniform tactic skeleton (`dsimp/simp [defs]; grind`,
    or `nlinarith` for inequalities) actually closes — i.e. the real
    ``solve_rate`` of "just run grind" on the translated statements.

    Reuses the GeoIR already in ``entries`` (no LLM call); the files exercise
    the `fromExternal` (irlean) path, same as the pipeline output.
    ``simp_grind`` swaps `dsimp` for `simp` before the closer.
    """
    out_dir = Path(out_dir)
    results_dir = Path(results_dir)
    results_dir.mkdir(parents=True, exist_ok=True)

    eligible = [e for e in entries if e.get("lint_ok") and e.get("geoir")
                and (ids is None or e.get("id") in ids)]
    generated: list[tuple[str, str]] = []
    skipped = 0
    for e in eligible:
        pid = e.get("id", "problem")
        try:
            res = transpile(pid, e["geoir"],
                            tags=e.get("tags"), prove=True,
                            simp_grind=simp_grind, tolerant=tolerant)
        except Exception as ex:                    # noqa: BLE001
            skipped += 1
            log(f"  transpile failed {pid}: {ex}")
            continue
        path = _write_lean(pid, res.lean_code, out_dir,
                           informal=e.get("problem_nl"))
        generated.append((pid, str(path)))

    log(f"[reprove] transpiled {len(generated)} provable file(s); "
        f"{skipped} skipped")
    summary: dict = {"backend": "irlean", "simp_grind": simp_grind,
                     "tolerant": tolerant,
                     "eligible": len(eligible), "generated": len(generated)}
    if generated:
        log(f"[reprove] running lean on {len(generated)} file(s)...")
        results = run_files(generated, workers=workers, timeout=timeout,
                            on_result=lambda r: log(
                                f"  {r.status:18} {r.problem_id}"))
        report = summarize(results)
        write_report(report, results_dir / "proof_eval.json")
        summary["eval"] = {
            "counts": report.counts,
            "solve_rate": round(report.solve_rate, 4),
            "report": str(results_dir / "proof_eval.json"),
        }
    return summary


# --------------------------------------------------------------------------
# No-IR baseline: NL -> Lean directly (the GeoIR ablation)
# --------------------------------------------------------------------------


def run_lean_baseline(*, data_path: Path | str = DATA_PATH,
                      limit: int | None = None,
                      problem_ids: list[str] | None = None,
                      out_dir: Path = GENERATED_DIR,
                      results_dir: Path = RESULTS_DIR,
                      check: bool = False, prove: bool = False,
                      workers: int = 4, batch_size: int = 1, procs: int = 1,
                      timeout: int = 300,
                      model: str | None = None, llm_backend: str = "auto",
                      translator=None, log=print) -> dict:
    """Direct NL -> Lean 4 baseline (no GeoIR intermediate, no static linter).

    Mirrors :func:`run_dataset` so the two are directly comparable: same
    dataset, same downstream Lean type-check and metrics, same ``batch_size`` /
    ``procs`` concurrency knobs. The only difference is that the model emits
    Lean directly (via :class:`LeanTranslator`) instead of GeoIR, so this
    isolates the contribution of the GeoIR layer.
    """
    from tqdm import tqdm

    problems = load_problems(data_path)
    if problem_ids:
        problems = [p for p in problems if p.get("id") in set(problem_ids)]
    if limit:
        problems = problems[:limit]

    if procs and procs > 1 and translator is not None:
        raise ValueError("cannot inject a translator with procs>1 "
                         "(it can't cross the process boundary)")
    _init_lean_worker(model, llm_backend, timeout, prove, str(out_dir),
                      translator)

    envelopes_by_idx: dict[int, dict] = {}
    generated_by_idx: dict[int, tuple[str, str]] = {}
    bar = tqdm(total=len(problems), desc="lean-baseline", unit="prob",
               dynamic_ncols=True)
    try:
        results_iter = _execute(
            problems, worker=_lean_worker, procs=procs, batch_size=batch_size,
            proc_init=_init_lean_worker,
            proc_initargs=(model, llm_backend, timeout, prove, str(out_dir),
                           None))
        for idx, env, lines, gen in results_iter:
            for ln in lines:
                tqdm.write(ln)
            envelopes_by_idx[idx] = env
            if gen is not None:
                generated_by_idx[idx] = gen
            bar.update(1)
            bar.set_postfix(
                ok=sum(1 for e in envelopes_by_idx.values() if e.get("lint_ok")),
                gen=len(generated_by_idx))
    finally:
        bar.close()

    envelopes = [envelopes_by_idx[i] for i in range(len(problems))]
    generated = [generated_by_idx[i] for i in range(len(problems))
                 if i in generated_by_idx]

    results_dir = Path(results_dir)
    results_dir.mkdir(parents=True, exist_ok=True)
    (results_dir / "translations.json").write_text(
        json.dumps(envelopes, indent=2), encoding="utf-8")

    summary: dict = {
        "backend": "lean_baseline",
        "total": len(problems),
        "translated_ok": sum(1 for e in envelopes if e.get("lint_ok")),
        "generated": len(generated),
        "translations_report": str(results_dir / "translations.json"),
    }
    if check and generated:
        log(f"[check] running lean on {len(generated)} file(s)...")
        results = run_files(generated, workers=workers, timeout=timeout,
                            on_result=lambda r: log(
                                f"  {r.status:18} {r.problem_id}"))
        report = summarize(results)
        write_report(report, results_dir / "eval.json")
        summary["eval"] = {
            "counts": report.counts,
            "solve_rate": round(report.solve_rate, 4),
            "formalize_rate": round(report.formalize_rate, 4),
            "report": str(results_dir / "eval.json"),
        }
    return summary


# --------------------------------------------------------------------------
# Offline demo (no API key) — transpile the few-shot GeoIR examples
# --------------------------------------------------------------------------


def run_demo(*, out_dir: Path = GENERATED_DIR,
             check: bool = False, prove: bool = False,
             simp_grind: bool = False,
             workers: int = 4, timeout: int = 300,
             log=print) -> dict:
    """Transpile (and optionally Lean-check) the built-in few-shot examples."""
    from .LLM.prompt import FEW_SHOTS

    generated: list[tuple[str, str]] = []
    for i, (nl, geoir) in enumerate(FEW_SHOTS, 1):
        pid = f"demo_{i:02d}"
        result = lint(geoir)
        if not result.ok:
            log(f"[demo] {pid}: lint FAILED {result.errors}")
            continue
        res = transpile(pid, geoir, prove=prove,
                        simp_grind=simp_grind)
        path = _write_lean(pid, res.lean_code, out_dir, informal=nl)
        generated.append((pid, str(path)))
        log(f"[demo] {pid}: {nl[:60]}...\n       -> {path}")

    summary: dict = {"backend": "irlean", "generated": len(generated)}
    if check and generated:
        log(f"[check] running lean on {len(generated)} file(s)...")
        results = run_files(generated, workers=workers, timeout=timeout,
                            on_result=lambda r: log(
                                f"  {r.status:18} {r.problem_id}"))
        report = summarize(results)
        write_report(report, RESULTS_DIR / "demo_eval.json")
        summary["eval"] = {"counts": report.counts,
                           "solve_rate": round(report.solve_rate, 4)}
    return summary
