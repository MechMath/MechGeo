"""Command-line interface for GeoFormalizer.

    geoformalizer lint       <geoir|file>
    geoformalizer transpile  <id> <geoir|file> [-o out.lean]
    geoformalizer translate  <nl|file> [--id ID] [--model M]
    geoformalizer check      <file.lean ...> [--build]
    geoformalizer prove      <file.lean ...> [--max-attempts N] [--model M]
    geoformalizer run        [--limit N] [--ids a,b] [--check]
    geoformalizer demo       [--check]
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

from .IR import format_errors, lint
from .Eval import check_file, lake_build, summarize
from .LLM.providers import provider_names
from .Transpile import transpile

# auto/api/cli plus every OpenAI-compatible provider in the registry, so a new
# model is selectable with `--llm-backend <name>` the moment it is registered.
_LLM_BACKEND_CHOICES = ["auto", "cli", "api", *provider_names()]
_LLM_BACKEND_HELP = (
    "cli = `claude` login (no key); api = ANTHROPIC_API_KEY; "
    "auto = api if a key is set, else cli; or an OpenAI-compatible provider "
    f"({', '.join(provider_names())}), each keyed by its own env var")


def _read_arg(value: str) -> str:
    """Treat the argument as a file path if it exists, else a literal string."""
    p = Path(value)
    if p.is_file():
        return p.read_text(encoding="utf-8")
    return value


# --------------------------------------------------------------------------
# subcommands
# --------------------------------------------------------------------------


def _cmd_lint(args) -> int:
    src = _read_arg(args.geoir)
    result = lint(src)
    print(format_errors(result))
    return 0 if result.ok else 1


def _cmd_transpile(args) -> int:
    src = _read_arg(args.geoir)
    result = lint(src)
    if not result.ok:
        print(format_errors(result), file=sys.stderr)
        return 1
    res = transpile(args.id, src, prove=args.prove,
                    simp_grind=args.simp_grind)
    if args.output:
        Path(args.output).write_text(res.lean_code, encoding="utf-8")
        print(f"wrote {args.output}  (strategy: {res.strategy})")
    else:
        print(res.lean_code)
    return 0


def _cmd_translate(args) -> int:
    from .LLM import GeoIRTranslator, TranslationError
    from .LLM.client import FaithfulConfig
    nl = _read_arg(args.nl)
    faithful = None
    mf = getattr(args, "model_finder", False)
    if (args.samples > 1 or args.faithful_judge or args.faithful_threshold != 0.5
            or mf):
        from .Eval import make_inloop_scorer
        scorer, _ = make_inloop_scorer(args.faithful_judge,
                                       threshold=args.faithful_threshold)
        faithful = FaithfulConfig(samples=args.samples,
                                  threshold=args.faithful_threshold,
                                  judge_repairs=args.faithful_repairs,
                                  scorer=scorer, model_finder=mf,
                                  mf_restarts=getattr(args, "mf_restarts", 60))
    try:
        translator = GeoIRTranslator(model=args.model,
                                      backend=args.llm_backend)
        result = translator.translate(nl, args.id, faithful=faithful)
    except TranslationError as e:
        print(f"translation error: {e}", file=sys.stderr)
        return 1
    print(json.dumps(result.to_envelope(), indent=2))
    return 0 if result.ok else 1


def _cmd_check(args) -> int:
    if args.build:
        print("[lake build] GeoTheorem GeoIR ...")
        build = lake_build(["GeoTheorem", "GeoIR"])
        if build.status != "solved":
            print(build.output, file=sys.stderr)
            print("lake build failed", file=sys.stderr)
            return 1
    results = [check_file(f, timeout=args.timeout) for f in args.files]
    for r in results:
        print(f"{r.status:18} {r.problem_id}  ({r.elapsed:.1f}s)  {r.message}")
        if r.status not in ("solved",) and r.output:
            print("  " + r.output.strip().replace("\n", "\n  "))
    report = summarize(results)
    print(f"\n{report.counts}")
    return 0 if report.counts.get("solved", 0) == len(results) else 1


# Prover worker context. Populated once per process — in the main process for
# the thread/sequential paths, and in each child via the ProcessPoolExecutor
# initializer — so `_prove_worker` pickles cleanly (no closures) and one code
# path serves both. Mirrors the translator workers in GeoIR.pipeline.
_PROVE_CTX: dict = {}


def _load_geoir_map(path: str | None) -> dict:
    """{problem_id: geoir} from a translations.json, for cascade stage-1."""
    if not path:
        return {}
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if isinstance(data, dict):
        data = data.get("results") or data.get("problems") or []
    return {e["id"]: e["geoir"] for e in data
            if e.get("id") and e.get("geoir")}


def _load_informal_map(path: str | None) -> dict:
    """{key: informal} from a bench JSON, keyed by every name a stub file
    might carry (raw id, sanitized id, theorem_name, lean_file stem) so the
    worker can look the problem up by ``Path(f).stem``."""
    if not path:
        return {}
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if isinstance(data, dict):
        data = data.get("problems") or data.get("results") or []
    out: dict = {}
    for e in data:
        informal, pid = e.get("informal"), e.get("id")
        if not informal or not pid:
            continue
        out[pid] = informal
        out[re.sub(r"[^A-Za-z0-9_.-]", "_", pid)] = informal
        if e.get("theorem_name"):
            out[e["theorem_name"]] = informal
        if e.get("lean_file"):
            out[Path(e["lean_file"]).stem] = informal
    return out


def _init_prove_worker(model, llm_backend, max_attempts, timeout, no_write,
                       out_dir, decompose=False, max_replans=2,
                       max_subattempts=3, grind_close=False, cascade=False,
                       geoir_from=None, agentic=False, mcp=False,
                       max_rounds=12, feedback=False, freeform=False,
                       claude_code=False, informal_from=None,
                       agent_timeout=21600, max_resumes=5,
                       claude_exe="claude", cc_planner=False,
                       cc_no_web=False, cc_bwrap=False, cc_settings=None):
    from GeoProver import GeoProver
    _PROVE_CTX.update(
        prover=GeoProver(model=model, backend=llm_backend,
                         max_attempts=max_attempts, lean_timeout=timeout,
                         max_tokens=32768),
        no_write=no_write,
        out_dir=Path(out_dir) if out_dir else None,
        decompose=decompose, max_replans=max_replans,
        max_subattempts=max_subattempts, grind_close=grind_close,
        cascade=cascade, geoir_map=_load_geoir_map(geoir_from),
        agentic=agentic or mcp, mcp=mcp, max_rounds=max_rounds,
        feedback=feedback, freeform=freeform,
        claude_code=claude_code,
        informal_map=_load_informal_map(informal_from),
        agent_timeout=agent_timeout, max_resumes=max_resumes,
        claude_exe=claude_exe, cc_planner=cc_planner,
        cc_no_web=cc_no_web, cc_bwrap=cc_bwrap, cc_settings=cc_settings)


def _prove_worker(f: str):
    from GeoProver import ProofError
    c = _PROVE_CTX
    # With --out-dir, proven files land in <dir>/<name> instead of being
    # rewritten in place.
    out_path = c["out_dir"] / Path(f).name if c["out_dir"] else None
    # Per-file log lines are buffered and emitted via tqdm.write after the call
    # returns, so concurrent workers don't interleave on stdout.
    lines: list[str] = [f"[prove] {f}"]
    prover = c["prover"]
    try:
        if c.get("claude_code"):
            # The IMO-2025-P2 recipe: a headless Claude Code session owns the
            # whole proving loop — no planner, no grind pre-pass. The harness
            # only verifies (frozen statement + sorry-free + axiom check) and
            # resumes the session with the verdict. The bench's informal
            # statement (via --informal-from) is injected when available.
            res = prover.prove_file_claude_code(
                f, write_back=not c["no_write"], out_path=out_path,
                informal=c.get("informal_map", {}).get(Path(f).stem),
                planner=c.get("cc_planner", False),
                agent_timeout=c.get("agent_timeout", 21600),
                max_resumes=c.get("max_resumes", 5),
                claude_exe=c.get("claude_exe", "claude"),
                no_web=c.get("cc_no_web", False),
                claude_settings=c.get("cc_settings"),
                bwrap=c.get("cc_bwrap", False),
                log=lines.append)
        elif c.get("feedback"):
            # Model-driven feedback loop (numina proof-agent style): one
            # conversation owns the whole proof and iterates against live Lean
            # goal-state feedback — no planner, no grind gate hiding the core.
            res = prover.prove_file_feedback(
                f, write_back=not c["no_write"], out_path=out_path,
                max_rounds=c.get("max_rounds", 24),
                geoir=c.get("geoir_map", {}).get(Path(f).stem),
                log=lines.append)
        elif c.get("cascade"):
            # Full pipeline: whole-theorem grind first (no LLM), decompose the
            # residual it cannot close (method M). With --agentic, a third
            # stage lets the model fill the holes method M leaves. The exact
            # stage-1 tactic needs the problem's GeoIR, looked up by id.
            res = prover.prove_file_cascade(
                f, write_back=not c["no_write"], out_path=out_path,
                max_replans=c["max_replans"],
                geoir=c.get("geoir_map", {}).get(Path(f).stem),
                agentic=c.get("agentic", False), mcp=c.get("mcp", False),
                freeform=c.get("freeform", False),
                max_subattempts=c["max_subattempts"],
                max_rounds=c.get("max_rounds", 12), log=lines.append)
        elif c.get("agentic"):
            # Agentic: planner builds the framework, the grind ladder closes
            # what it can, the model fills the residual holes with Lean
            # feedback. mcp=True routes the residual through a Claude+MCP
            # session (numina-style, Claude only).
            res = prover.prove_file_agentic(
                f, write_back=not c["no_write"], out_path=out_path,
                max_replans=c["max_replans"],
                max_subattempts=c["max_subattempts"],
                max_rounds=c.get("max_rounds", 12), mcp=c.get("mcp", False),
                log=lines.append)
        elif c.get("grind_close"):
            # Method M: planner proposes grind-solvable subgoals, a fixed
            # symbolic ladder (grind/nlinarith/positivity) closes each one.
            res = prover.prove_file_grind_decomposed(
                f, write_back=not c["no_write"], out_path=out_path,
                max_replans=c["max_replans"], log=lines.append)
        elif c.get("decompose"):
            # Planner + per-lemma LLM sub-prover subgoal decomposition.
            res = prover.prove_file_decomposed(
                f, write_back=not c["no_write"], out_path=out_path,
                max_replans=c["max_replans"],
                max_subattempts=c["max_subattempts"], log=lines.append)
        else:
            res = prover.prove_file(f, write_back=not c["no_write"],
                                    out_path=out_path, log=lines.append)
    except ProofError as e:
        return f, None, str(e), lines
    return f, res, None, lines


def _stub_from_record(rec: dict, pid: str) -> str:
    """Rebuild a sorry-stub `.lean` from a JSON record lacking ``lean_stub``.

    Falls back to the record's ``formal_statement`` (a theorem head) or, failing
    that, a raw ``geoir`` string wrapped in ``fromExternal GeoIR``. The result
    always ends in ``:= by`` / ``sorry`` so ``split_theorem`` can attach a proof.
    """
    stmt = (rec.get("formal_statement") or "").strip()
    if not stmt:
        geoir = (rec.get("geoir") or "").strip()
        if not geoir:
            raise ValueError(
                f"record {pid!r} has no lean_stub/formal_statement/geoir")
        stmt = f'theorem {pid} :\n    fromExternal GeoIR\n      "{geoir}"'
    if ":= by" not in stmt:
        stmt = stmt.rstrip() + " := by"
    if not stmt.rstrip().endswith("sorry"):
        stmt = stmt.rstrip() + "\n  sorry"
    header = ("import GeoIR.IR.GeoIR\n\n"
              "set_option maxHeartbeats 1000000\n"
              "set_option maxRecDepth 100000\n")
    return header + stmt + "\n"


def _expand_prove_inputs(files: list[str]) -> list[str]:
    """Expand any ``.json`` problem set among *files* into concrete `.lean` paths.

    ``geoprove`` proves `.lean` stubs. As a convenience it also accepts a JSON
    bundle (a list, or ``{"problems"/"results": [...]}``) whose entries carry a
    ``lean_stub`` (full theorem text) — or enough to rebuild one. Each entry is
    written to ``<json_stem>_stubs/<id>.lean`` and proved like any other file.
    Non-JSON paths pass through untouched.
    """
    out: list[str] = []
    for f in files:
        if not f.lower().endswith(".json"):
            out.append(f)
            continue
        p = Path(f)
        data = json.loads(p.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            data = data.get("problems") or data.get("results") or []
        dest = p.with_name(p.stem + "_stubs")
        dest.mkdir(parents=True, exist_ok=True)
        for i, rec in enumerate(data):
            pid = rec.get("id") or rec.get("name") or f"problem_{i}"
            # `lean` (autoformalizer benches: the full compilable sorry-file)
            # is as good as `lean_stub`; only synthesize a stub when neither
            # is present. Use the basename of `lean_file` (some benches store
            # an absolute path) and sanitize ids like "IMOBench/IMO_2025_p2"
            # so the stub always lands inside <json>_stubs/.
            stub = (rec.get("lean_stub") or rec.get("lean")
                    or _stub_from_record(rec, pid))
            fname = Path(rec.get("lean_file") or "").name \
                or re.sub(r"[^A-Za-z0-9_.-]", "_", pid) + ".lean"
            path = dest / fname
            path.write_text(stub, encoding="utf-8")
            out.append(str(path))
        print(f"[prove] expanded {p.name} -> {len(data)} stub(s) in {dest}/")
    return out


def _cmd_prove(args) -> int:
    from tqdm import tqdm

    from GeoProver import ProofError
    from GeoProver.normalize_imports import normalize_file
    args.files = _expand_prove_inputs(args.files)
    for lean_file in args.files:
        if Path(lean_file).suffix.lower() == ".lean":
            normalize_file(lean_file)
    out_dir = Path(args.out_dir) if args.out_dir else None
    batch_size = max(1, args.batch_size)
    procs = max(1, args.procs)
    # Set up the shared prover context in this process (used by the thread /
    # sequential paths) — also surfaces config errors eagerly. Child processes
    # re-run the initializer themselves via ProcessPoolExecutor.
    initargs = (args.model, args.llm_backend, args.max_attempts, args.timeout,
                args.no_write, str(out_dir) if out_dir else None,
                args.decompose, args.max_replans, args.max_subattempts,
                args.grind_close, args.cascade, args.geoir_from,
                args.agentic, args.mcp, args.max_rounds, args.feedback,
                args.freeform, args.claude_code, args.informal_from,
                args.agent_timeout, args.max_resumes, args.claude_exe,
                args.cc_planner, args.cc_no_web, args.cc_bwrap,
                args.cc_settings)
    try:
        _init_prove_worker(*initargs)
    except ProofError as e:
        print(f"prover error: {e}", file=sys.stderr)
        return 1

    n_proved = 0
    results = []
    total = len(args.files)

    def _drain(iterator, bar):
        nonlocal n_proved
        for f, res, err, lines in iterator:
            for ln in lines:
                tqdm.write(ln)
            if err is not None:
                tqdm.write(f"  error: {err}")
            else:
                n_proved += res.proved
                results.append(res)
                verdict = "PROVED" if res.proved else f"unproved ({res.status})"
                tqdm.write(f"  -> {verdict} in {res.attempts} attempt(s); "
                           f"{res.comment}")
                if res.proved and not args.no_write:
                    tqdm.write(f"     proof written to {res.lean_file}")
                elif not res.proved and res.output:
                    tqdm.write("  " + res.output.strip().replace("\n", "\n  "))
            bar.update(1)
            bar.set_postfix(proved=f"{n_proved}/{bar.n}")

    # batch_size/procs == 1 keeps sequential behavior; threads parallelize
    # in-process; procs spreads files across OS processes (for the cli backend,
    # whose per-process `claude` session trips limits under thread concurrency).
    with tqdm(total=total, desc="prove", unit="file",
              dynamic_ncols=True) as bar:
        if procs > 1:
            from concurrent.futures import ProcessPoolExecutor, as_completed
            with ProcessPoolExecutor(max_workers=procs,
                                     initializer=_init_prove_worker,
                                     initargs=initargs) as pool:
                futures = [pool.submit(_prove_worker, f) for f in args.files]
                _drain((fut.result() for fut in as_completed(futures)), bar)
        elif batch_size == 1:
            _drain((_prove_worker(f) for f in args.files), bar)
        else:
            from concurrent.futures import ThreadPoolExecutor, as_completed
            with ThreadPoolExecutor(max_workers=batch_size) as pool:
                futures = [pool.submit(_prove_worker, f) for f in args.files]
                _drain((fut.result() for fut in as_completed(futures)), bar)

    # Persist a JSON report. --results wins; else <out-dir>/proofs.json;
    # else the default GeoIR/Eval/results/proofs.json.
    from .Eval import project_root
    if args.results:
        report_path = Path(args.results)
    elif out_dir:
        report_path = out_dir / "proofs.json"
    else:
        report_path = project_root() / "GeoIR" / "Eval" / "results" / "proofs.json"
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps({
        "total": len(args.files),
        "proved": n_proved,
        "results": [r.to_dict() for r in results],
    }, indent=2), encoding="utf-8")

    print(f"\nproved {n_proved}/{len(args.files)}")
    print(f"report: {report_path}")
    return 0 if n_proved == len(args.files) else 1


def _cmd_vacuity(args) -> int:
    from .Eval import (project_root, restrict_to_typechecked, run_lean_vacuity,
                       run_vacuity)

    entries = json.loads(Path(args.translations).read_text(encoding="utf-8"))
    if isinstance(entries, dict):                 # tolerate {"problems": [...]}
        entries = entries.get("results") or entries.get("problems") or []
    # Auto-detect the arm: GeoIR envelopes carry `geoir`; the no-IR baseline
    # carries `lean`. --lean / --geoir override the guess.
    has_geoir = any(e.get("geoir") for e in entries)
    has_lean = any(e.get("lean") for e in entries)
    lean_mode = args.lean or (has_lean and not has_geoir)
    base = Path(args.out_dir) if args.out_dir else \
        project_root() / "GeoIR" / "Eval"
    ids = None
    if args.eval:
        ids = restrict_to_typechecked(entries, args.eval)
        print(f"[vacuity] restricting to {len(ids)} type-checked statement(s) "
              f"from {args.eval}")
    if lean_mode:
        print("[vacuity] mode: lean baseline (raw-Lean theorems)")
        report = run_lean_vacuity(
            entries, base / "vacuity_lean_probes", base / "results", ids=ids,
            workers=args.workers, timeout=args.timeout)
    else:
        report = run_vacuity(
            entries, base / "vacuity_probes", base / "results",
            strategy=args.strategy, simp_grind=not args.no_simp, ids=ids,
            workers=args.workers, timeout=args.timeout)
    print("\n=== vacuity summary ===")
    print(json.dumps({"total_eligible": report.total, "probed": report.probed,
                      "counts": report.counts,
                      "vacuous_rate": round(report.vacuous_rate, 4)}, indent=2))
    return 0


def _cmd_audit(args) -> int:
    from .Eval import project_root, run_audit, solved_entries_from_proofs

    if args.proofs_dir:
        entries = solved_entries_from_proofs(args.proofs_dir)
        print(f"[audit] {len(entries)} solved problem(s) from {args.proofs_dir}")
    else:
        raw = json.loads(Path(args.translations).read_text(encoding="utf-8"))
        if isinstance(raw, dict):
            raw = raw.get("results") or raw.get("problems") or []
        entries = [{"id": e.get("id") or e.get("problem_id"),
                    "geoir": e["geoir"]} for e in raw if e.get("geoir")]
    if not entries:
        print("[audit] nothing to audit", file=sys.stderr)
        return 1
    base = Path(args.out_dir) if args.out_dir else \
        project_root() / "GeoIR" / "Eval"
    report = run_audit(
        entries, base / "audit_probes", base / "results",
        workers=args.workers, timeout=args.timeout)
    print("\n=== audit summary ===")
    print(json.dumps({"total_solved": report.total, "counts": report.counts,
                      "genuine_rate": round(report.genuine_rate, 4)}, indent=2))
    genuine = [r.problem_id for r in report.results if r.verdict == "genuine"]
    if genuine:
        print("GENUINE:", genuine)
    return 0


def _cmd_faithfulness(args) -> int:
    from .Eval import (project_root, run_audit, run_faithfulness,
                       solved_entries_from_proofs)

    if args.proofs_dir:
        entries = solved_entries_from_proofs(args.proofs_dir)
    else:
        raw = json.loads(Path(args.translations).read_text(encoding="utf-8"))
        if isinstance(raw, dict):
            raw = raw.get("results") or raw.get("problems") or []
        entries = [{"id": e.get("id") or e.get("problem_id"),
                    "geoir": e["geoir"],
                    "nl": e.get("problem_nl") or e.get("nl") or ""}
                   for e in raw if e.get("geoir")]
    if not entries:
        print("[faithfulness] nothing to score", file=sys.stderr)
        return 1

    base = Path(args.out_dir) if args.out_dir else \
        project_root() / "GeoIR" / "Eval"

    # The veto needs soundness verdicts: read a cached audit.json or run audit.
    audit_verdicts = {}
    if args.audit_json:
        data = json.loads(Path(args.audit_json).read_text(encoding="utf-8"))
        audit_verdicts = {r["problem_id"]: r["verdict"]
                          for r in data.get("results", [])}
    elif not args.no_audit:
        print("[faithfulness] running soundness audit for the veto...")
        rep = run_audit(entries, base / "audit_probes", base / "results",
                        workers=args.workers, timeout=args.timeout)
        audit_verdicts = {r.problem_id: r.verdict for r in rep.results}

    labels = None
    if args.labels:
        labels = json.loads(Path(args.labels).read_text(encoding="utf-8"))

    weights = None
    if args.weights:
        parts = [float(x) for x in args.weights.split(",")]
        weights = dict(zip(("judge", "struct", "cos"), parts))

    payload = run_faithfulness(
        entries, base / "results", judge_spec=args.judge, weights=weights,
        threshold=args.threshold, audit_verdicts=audit_verdicts, labels=labels)
    print("\n=== faithfulness summary ===")
    summary = {k: payload[k] for k in
               ("total", "faithful", "threshold", "weights", "judge_spec")}
    print(json.dumps(summary, indent=2))
    if "calibration" in payload:
        c = payload["calibration"]
        print(f"[calibrate] best τ={c['threshold']} P={c['precision']} "
              f"R={c['recall']} F1={c['f1']} weights={c['weights']}")
    return 0


def _cmd_run(args) -> int:
    from .pipeline import (DATA_PATH, GENERATED_DIR, RESULTS_DIR, run_dataset)
    if args.data and not Path(args.data).is_file():
        print(f"data file not found: {args.data}", file=sys.stderr)
        return 1
    # --out-dir is a base: generated Lean -> <dir>/generated, reports -> <dir>/results
    if args.out_dir:
        base = Path(args.out_dir)
        out_dir, results_dir = base / "generated", base / "results"
    else:
        out_dir, results_dir = GENERATED_DIR, RESULTS_DIR
    ids = args.ids.split(",") if args.ids else None
    summary = run_dataset(
        data_path=args.data or DATA_PATH, out_dir=out_dir,
        results_dir=results_dir,
        limit=args.limit, problem_ids=ids,
        check=args.check, prove=args.prove, simp_grind=args.simp_grind,
        workers=args.workers, batch_size=args.batch_size, procs=args.procs,
        timeout=args.timeout,
        model=args.model, llm_backend=args.llm_backend,
        faithful_judge=args.faithful_judge, samples=args.samples,
        faithful_threshold=args.faithful_threshold,
        faithful_repairs=args.faithful_repairs,
        model_finder=getattr(args, "model_finder", False),
        mf_restarts=getattr(args, "mf_restarts", 60))
    print("\n=== summary ===")
    print(json.dumps(summary, indent=2))
    return 0


def _cmd_reprove(args) -> int:
    from .Eval import (project_root, restrict_to_typechecked,
                       run_lean_reprove)
    from .pipeline import run_reprove

    entries = json.loads(Path(args.translations).read_text(encoding="utf-8"))
    if isinstance(entries, dict):
        entries = entries.get("results") or entries.get("problems") or []
    has_geoir = any(e.get("geoir") for e in entries)
    has_lean = any(e.get("lean") for e in entries)
    lean_mode = args.lean or (has_lean and not has_geoir)
    base = Path(args.out_dir) if args.out_dir else project_root() / "GeoIR" / "Eval"
    ids = None
    if args.eval:
        ids = restrict_to_typechecked(entries, args.eval)
        print(f"[reprove] restricting to {len(ids)} type-checked statement(s)")
    if lean_mode:
        print("[reprove] mode: lean baseline (raw-Lean theorems)")
        summary = run_lean_reprove(entries, base / "proofs_lean_generated",
                                   base / "results", simp_grind=args.simp_grind,
                                   ids=ids, workers=args.workers,
                                   timeout=args.timeout)
    else:
        summary = run_reprove(entries,
                              out_dir=base / "proofs_generated",
                              results_dir=base / "results",
                              simp_grind=args.simp_grind, tolerant=args.tolerant,
                              ids=ids, workers=args.workers,
                              timeout=args.timeout)
    print("\n=== reprove summary ===")
    print(json.dumps(summary, indent=2))
    return 0


def _cmd_baseline(args) -> int:
    from .pipeline import GENERATED_DIR, RESULTS_DIR, run_lean_baseline
    from .pipeline import DATA_PATH
    if args.data and not Path(args.data).is_file():
        print(f"data file not found: {args.data}", file=sys.stderr)
        return 1
    if args.out_dir:
        base = Path(args.out_dir)
        out_dir, results_dir = base / "generated", base / "results"
    else:
        out_dir, results_dir = GENERATED_DIR, RESULTS_DIR
    ids = args.ids.split(",") if args.ids else None
    summary = run_lean_baseline(
        data_path=args.data or DATA_PATH, out_dir=out_dir,
        results_dir=results_dir, limit=args.limit, problem_ids=ids,
        check=args.check, prove=args.prove, workers=args.workers,
        batch_size=args.batch_size, procs=args.procs, timeout=args.timeout,
        model=args.model, llm_backend=args.llm_backend)
    print("\n=== summary ===")
    print(json.dumps(summary, indent=2))
    return 0


def _cmd_demo(args) -> int:
    from .pipeline import run_demo
    summary = run_demo(check=args.check,
                       prove=args.prove, simp_grind=args.simp_grind,
                       workers=args.workers, timeout=args.timeout)
    print("\n=== summary ===")
    print(json.dumps(summary, indent=2))
    return 0


# --------------------------------------------------------------------------
# parser
# --------------------------------------------------------------------------


def _add_run_args(sp: argparse.ArgumentParser) -> argparse.ArgumentParser:
    """Attach the arguments for the formalize / `run` workflow.

    Used by both the ``geoformalizer run`` subparser and the flat
    ``geoformalize`` top-level CLI (see ``main_formalize``)."""
    sp.add_argument("--data", default=None,
                    help="path to a problems JSON file "
                         "(default: data/geometry_problems.json)")
    sp.add_argument("--out-dir", default=None, dest="out_dir",
                    help="base dir for outputs: generated Lean -> <dir>/generated, "
                         "reports -> <dir>/results "
                         "(default: GeoIR/Eval/{generated,results})")
    sp.add_argument("--limit", type=int, default=None)
    sp.add_argument("--ids", default=None, help="comma-separated problem ids")
    sp.add_argument("--check", action="store_true", help="Lean-check results")
    sp.add_argument("--prove", action="store_true",
                    help="attempt proofs (grind/nlinarith) instead of emitting "
                         "`sorry` stubs; required for a meaningful solve_rate")
    sp.add_argument("--simp-grind", action="store_true", dest="simp_grind",
                    help="unfold with `simp [...] at *` instead of `dsimp` "
                         "before the solver (the simp + grind combination); "
                         "only affects `--prove`")
    sp.add_argument("--workers", type=int, default=4,
                    help="Lean-check parallelism (downstream `--check` stage)")
    sp.add_argument("--batch-size", type=int, default=1, dest="batch_size",
                    help="number of problems to translate (NL->GeoIR) in "
                         "parallel via separate LLM conversations / in-process "
                         "threads (default 1 = sequential). Independent from "
                         "--workers, which controls Lean-check parallelism")
    sp.add_argument("--procs", type=int, default=1,
                    help="spread the problems across this many OS processes "
                         "instead of in-process threads (default 1). Use it for "
                         "--llm-backend cli, whose per-process `claude` session "
                         "trips limits under thread concurrency; results merge "
                         "back into one report automatically")
    sp.add_argument("--timeout", type=int, default=300)
    sp.add_argument("--model", default=None, help="Claude model id")
    sp.add_argument("--llm-backend", choices=_LLM_BACKEND_CHOICES,
                    default="auto", dest="llm_backend", help=_LLM_BACKEND_HELP)
    # Faithfulness-guided generation (best-of-N + structural/judge repair).
    sp.add_argument("--samples", type=int, default=1,
                    help="best-of-N formalization: generate N candidates per "
                         "problem and keep the most faithful (default 1)")
    sp.add_argument("--faithful-judge", default=None, dest="faithful_judge",
                    help="judge backend for in-loop faithfulness scoring/repair "
                         "(e.g. deepseek, cli:opus); enables the judge signal")
    sp.add_argument("--faithful-threshold", type=float, default=0.5,
                    dest="faithful_threshold",
                    help="accept/stop-repairing once F >= this (default 0.5)")
    sp.add_argument("--faithful-repairs", type=int, default=1,
                    dest="faithful_repairs",
                    help="max faithfulness-feedback repair turns (default 1)")
    sp.add_argument("--model-finder", action="store_true", dest="model_finder",
                    help="deterministic model-finder gate: refute unsound/vacuous "
                         "formalizations and repair from a directed diagnosis "
                         "(GeoCert.diagnose) before the LLM judge")
    sp.add_argument("--mf-restarts", type=int, default=60, dest="mf_restarts",
                    help="model-finder sampling restarts per check (default 60)")
    sp.set_defaults(func=_cmd_run)
    return sp


def _add_prove_args(sp: argparse.ArgumentParser) -> argparse.ArgumentParser:
    """Attach the arguments for the prove workflow.

    Used by both the ``geoformalizer prove`` subparser and the flat
    ``geoprove`` top-level CLI (see ``main_prove``)."""
    sp.add_argument("files", nargs="+",
                    help="generated .lean files (sorry stubs), and/or a .json "
                         "bundle (list or {\"problems\": [...]}) whose entries "
                         "carry a `lean_stub` / `formal_statement` / `geoir` — "
                         "each is expanded to a stub under <json>_stubs/ first")
    sp.add_argument("--max-attempts", type=int, default=4, dest="max_attempts",
                    help="Lean-feedback repair attempts per file (default 4)")
    sp.add_argument("--out-dir", default=None, dest="out_dir",
                    help="save proven .lean files here (as <dir>/<name>) and "
                         "the report to <dir>/proofs.json, instead of "
                         "rewriting inputs in place")
    sp.add_argument("--no-write", action="store_true", dest="no_write",
                    help="do not write proven .lean files (dry run); the "
                         "JSON report is still saved")
    sp.add_argument("--results", default=None,
                    help="explicit path for the JSON report (overrides "
                         "--out-dir; default GeoIR/Eval/results/proofs.json)")
    sp.add_argument("--timeout", type=int, default=300,
                    help="per-attempt Lean timeout in seconds")
    sp.add_argument("--batch-size", type=int, default=1, dest="batch_size",
                    help="number of files to prove in parallel via in-process "
                         "threads (default 1 = sequential). Each worker drives "
                         "its own LLM conversation + Lean check, so the "
                         "wall-clock speedup is roughly min(batch_size, #files)")
    sp.add_argument("--procs", type=int, default=1,
                    help="spread the files across this many OS processes "
                         "instead of in-process threads (default 1). Use it for "
                         "--llm-backend cli, whose per-process `claude` session "
                         "trips limits under thread concurrency")
    sp.add_argument("--decompose", action="store_true",
                    help="subgoal-decomposition mode: a planner splits the "
                         "theorem into ordered `have` lemmas, each proved by its "
                         "own sub-prover, then assembled and Lean-checked "
                         "(instead of proving the whole theorem in one go)")
    sp.add_argument("--grind-close", action="store_true", dest="grind_close",
                    help="method M: a planner proposes grind-solvable subgoals "
                         "(statements only) and a fixed symbolic ladder "
                         "(grind/nlinarith/positivity) closes each — the LLM "
                         "never writes a tactic. Implies decomposition")
    sp.add_argument("--feedback", action="store_true",
                    help="model-driven feedback loop (numina proof-agent style): "
                         "one conversation owns the whole proof and iterates "
                         "against live Lean goal-state feedback for --max-rounds "
                         "rounds — no planner, no grind gate hiding the core. The "
                         "model decomposes with `have` and writes the closing "
                         "tactic for the central identity itself")
    sp.add_argument("--freeform", action="store_true",
                    help="(with --cascade) replace the rigid hole-filler residual "
                         "with a backend-agnostic free-form whole-file prover "
                         "(numina-style): the model owns the ENTIRE file, may add "
                         "top-level helper lemmas / gauge-fix, and — seeded by the "
                         "GeoCert model-finder — refutes a FALSE formalization or "
                         "ex-falsos a vacuous one. Outcomes are classified "
                         "genuine / vacuous / refuted (a refutation is never "
                         "counted as a genuine proof)")
    sp.add_argument("--cascade", action="store_true",
                    help="full pipeline: try whole-theorem grind first (no LLM "
                         "call), and only decompose the residual it cannot close "
                         "(method M). Spends the LLM only on the hard tail")
    sp.add_argument("--agentic", action="store_true",
                    help="numina-style agentic mode: a planner builds the "
                         "framework (intros + `have` subgoals + `main`), the "
                         "grind ladder closes every subgoal it can, and the "
                         "model fills the residual holes one at a time with "
                         "Lean feedback. Backend-agnostic. With --cascade it "
                         "runs as stage 3 (after whole-theorem grind + method M)")
    sp.add_argument("--agentic-mcp", action="store_true", dest="mcp",
                    help="(with --agentic) route the residual holes through a "
                         "Claude-CLI + lean-lsp MCP agentic session instead of "
                         "the harness sub-prover. Claude only; needs the lean-"
                         "lsp MCP server configured")
    sp.add_argument("--claude-code", action="store_true", dest="claude_code",
                    help="the IMO-2025-P2 recipe: a headless Claude Code "
                         "session owns the whole proving loop (no planner, no "
                         "grind pre-pass); the harness independently verifies "
                         "(frozen statement + sorry-free + `#print axioms`) "
                         "and resumes the session with the verdict. Needs the "
                         "`claude` CLI; --model is passed to it directly")
    sp.add_argument("--informal-from", default=None, dest="informal_from",
                    help="(--claude-code) bench JSON whose entries carry "
                         "`id` + `informal`: the informal statement is "
                         "injected into the agent prompt (the winning "
                         "configuration on IMO 2025 P2)")
    sp.add_argument("--agent-timeout", type=int, default=21600,
                    dest="agent_timeout",
                    help="(--claude-code) total wall seconds per problem for "
                         "the agent, across all resume rounds (default 21600 "
                         "= 6h)")
    sp.add_argument("--max-resumes", type=int, default=5, dest="max_resumes",
                    help="(--claude-code) max session resumes after the agent "
                         "exits without a verified proof (default 5)")
    sp.add_argument("--claude-exe", default="claude", dest="claude_exe",
                    help="(--claude-code) claude CLI executable (default "
                         "`claude`)")
    sp.add_argument("--cc-no-web", action="store_true", dest="cc_no_web",
                    help="(--claude-code) clean-room mode: disallow "
                         "WebSearch/WebFetch and append the no-web / "
                         "no-prior-work prompt rule (for post-cutoff "
                         "problems)")
    sp.add_argument("--cc-bwrap", action="store_true", dest="cc_bwrap",
                    help="(--claude-code) run the agent in a Bubblewrap "
                         "filesystem sandbox: home hidden, data/ aaai_runs/ "
                         "results/ invisible, toolchain read-only, problem at "
                         "/tmp/work, private per-problem Claude state. "
                         "Verification runs outside the sandbox")
    sp.add_argument("--cc-settings", default=None, dest="cc_settings",
                    help="(--claude-code) Claude Code settings JSON "
                         "(sandboxed permissions); supplying one replaces "
                         "--dangerously-skip-permissions with "
                         "--permission-mode acceptEdits")
    sp.add_argument("--cc-planner", action="store_true", dest="cc_planner",
                    help="(--claude-code) re-enable the Proof Decomposition "
                         "planner in an ADVISORY role: its intros/`have` plan "
                         "is injected into the agent prompt as one candidate "
                         "roadmap (adopt/adapt/discard), never instantiated "
                         "as a rigid hole-filling skeleton. Planner failure "
                         "falls back to the plain prompt")
    sp.add_argument("--max-rounds", type=int, default=12, dest="max_rounds",
                    help="(--agentic) max grind/model escalation rounds per "
                         "plan before re-planning (default 12)")
    sp.add_argument("--geoir-from", default=None, dest="geoir_from",
                    help="a translations.json; for --cascade, look up each "
                         "file's raw GeoIR (by problem id) so stage-1 uses the "
                         "transpiler's exact targeted-grind tactic (== reprove)")
    sp.add_argument("--max-replans", type=int, default=2, dest="max_replans",
                    help="(--decompose) how many times the planner may re-plan "
                         "after a failed assembly (default 2)")
    sp.add_argument("--max-subattempts", type=int, default=3,
                    dest="max_subattempts",
                    help="(--decompose) local retries of the failing lemma's "
                         "sub-prover before escalating to a re-plan (default 3)")
    sp.add_argument("--model", default=None, help="Claude model id")
    sp.add_argument("--llm-backend", choices=_LLM_BACKEND_CHOICES,
                    default="auto", dest="llm_backend", help=_LLM_BACKEND_HELP)
    sp.set_defaults(func=_cmd_prove)
    return sp


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="geoformalizer",
        description="NL -> GeoIR -> Lean 4 autoformalization pipeline.")
    sub = p.add_subparsers(dest="command", required=True)

    sp = sub.add_parser("lint", help="validate a GeoIR program")
    sp.add_argument("geoir", help="GeoIR string or a path to a .geoir file")
    sp.set_defaults(func=_cmd_lint)

    sp = sub.add_parser("transpile", help="GeoIR -> Lean theorem file")
    sp.add_argument("id", help="problem id (becomes the theorem name)")
    sp.add_argument("geoir", help="GeoIR string or a path to a file")
    sp.add_argument("--prove", action="store_true",
                    help="attempt the proof (grind/nlinarith) instead of "
                         "emitting a `sorry` formalization stub")
    sp.add_argument("--simp-grind", action="store_true", dest="simp_grind",
                    help="unfold with `simp [...] at *` instead of `dsimp` "
                         "before the solver (the simp + grind combination); "
                         "only affects `--prove`")
    sp.add_argument("-o", "--output", help="write the .lean file here")
    sp.set_defaults(func=_cmd_transpile)

    sp = sub.add_parser("translate", help="NL -> GeoIR via Claude")
    sp.add_argument("nl", help="problem text or a path to a file")
    sp.add_argument("--id", default="", help="problem id")
    sp.add_argument("--model", default=None, help="Claude model id")
    sp.add_argument("--llm-backend", choices=_LLM_BACKEND_CHOICES,
                    default="auto", dest="llm_backend", help=_LLM_BACKEND_HELP)
    sp.add_argument("--samples", type=int, default=1,
                    help="best-of-N: generate N candidates and keep the most "
                         "faithful (default 1)")
    sp.add_argument("--faithful-judge", default=None, dest="faithful_judge",
                    help="judge backend for faithfulness scoring/repair, e.g. "
                         "deepseek / cli:opus (enables the in-loop judge)")
    sp.add_argument("--faithful-threshold", type=float, default=0.5,
                    dest="faithful_threshold",
                    help="accept/stop-repairing once F >= this (default 0.5)")
    sp.add_argument("--faithful-repairs", type=int, default=1,
                    dest="faithful_repairs",
                    help="max faithfulness-feedback repair turns (default 1)")
    sp.add_argument("--model-finder", action="store_true", dest="model_finder",
                    help="deterministic model-finder gate: refute unsound/vacuous "
                         "formalizations and repair from a directed diagnosis "
                         "(GeoCert.diagnose) before the LLM judge")
    sp.add_argument("--mf-restarts", type=int, default=60, dest="mf_restarts",
                    help="model-finder sampling restarts per check (default 60)")
    sp.set_defaults(func=_cmd_translate)

    sp = sub.add_parser("check", help="run generated Lean files")
    sp.add_argument("files", nargs="+", help="generated .lean files")
    sp.add_argument("--build", action="store_true",
                    help="lake build the libraries first")
    sp.add_argument("--timeout", type=int, default=300)
    sp.set_defaults(func=_cmd_check)

    _add_prove_args(sub.add_parser(
        "prove", help="search for proofs of generated Lean files"))

    sp = sub.add_parser(
        "vacuity",
        help="audit formalized statements for vacuity (contradictory premises)")
    sp.add_argument("translations",
                    help="a translations.json (list of envelopes with `geoir`)")
    sp.add_argument("--out-dir", default=None, dest="out_dir",
                    help="base dir: probes -> <dir>/vacuity_probes, "
                         "report -> <dir>/results/vacuity.json "
                         "(default: GeoIR/Eval)")
    sp.add_argument("--eval", default=None,
                    help="an eval.json; restrict the audit to statements that "
                         "type-checked (status solved/proof_fail)")
    sp.add_argument("--strategy", default="grind",
                    choices=["grind", "nlinarith", "positivity"],
                    help="tactic used to try to derive False (default grind)")
    sp.add_argument("--no-simp", action="store_true", dest="no_simp",
                    help="unfold with `dsimp` instead of the default `simp` "
                         "before the solver (GeoIR mode only)")
    sp.add_argument("--lean", action="store_true",
                    help="force baseline mode: probe the `lean` field "
                         "(raw-Lean theorems) instead of `geoir`")
    sp.add_argument("--workers", type=int, default=4)
    sp.add_argument("--timeout", type=int, default=120,
                    help="per-probe Lean timeout in seconds (default 120)")
    sp.set_defaults(func=_cmd_vacuity)

    sp = sub.add_parser(
        "audit",
        help="soundness-audit PROVED formalizations: separate genuine proofs "
             "from trivial (conclusion = a premise) and vacuous ones")
    sp.add_argument("translations", nargs="?", default=None,
                    help="a translations.json (envelopes with `geoir`); omit "
                         "when using --proofs-dir")
    sp.add_argument("--proofs-dir", default=None, dest="proofs_dir",
                    help="a directory of <id>.json prove results; audits every "
                         "problem marked proved (GeoIR source read from the "
                         "proof's irlean file)")
    sp.add_argument("--out-dir", default=None, dest="out_dir",
                    help="base dir: probes -> <dir>/audit_probes, "
                         "report -> <dir>/results/audit.json (default GeoIR/Eval)")
    sp.add_argument("--workers", type=int, default=4)
    sp.add_argument("--timeout", type=int, default=120,
                    help="per-probe Lean timeout in seconds (default 120)")
    sp.set_defaults(func=_cmd_audit)

    sp = sub.add_parser(
        "faithfulness",
        help="score how faithfully formalizations match the informal problem "
             "(veto × weighted judge/struct/cos blend), with optional "
             "threshold calibration against labels")
    sp.add_argument("translations", nargs="?", default=None,
                    help="a translations.json (envelopes with geoir + "
                         "problem_nl); omit when using --proofs-dir")
    sp.add_argument("--proofs-dir", default=None, dest="proofs_dir",
                    help="a directory of <id>.json prove results to score")
    sp.add_argument("--judge", default=None,
                    help="judge backend spec, e.g. deepseek / cli:opus / gpt "
                         "(omit to score with struct+cos only)")
    sp.add_argument("--threshold", type=float, default=0.5,
                    help="faithful iff F >= threshold (default 0.5)")
    sp.add_argument("--weights", default=None,
                    help="comma-separated judge,struct,cos weights "
                         "(default 0.6,0.25,0.15)")
    sp.add_argument("--audit-json", default=None, dest="audit_json",
                    help="a prior audit.json for the veto (else audit is run)")
    sp.add_argument("--no-audit", action="store_true", dest="no_audit",
                    help="skip the soundness audit (no veto)")
    sp.add_argument("--labels", default=None,
                    help="a JSON {id: bool} of ground-truth faithfulness; "
                         "triggers threshold/PR calibration")
    sp.add_argument("--out-dir", default=None, dest="out_dir")
    sp.add_argument("--workers", type=int, default=4)
    sp.add_argument("--timeout", type=int, default=120,
                    help="per-probe Lean timeout for the audit (default 120)")
    sp.set_defaults(func=_cmd_faithfulness)

    sp = sub.add_parser(
        "reprove",
        help="re-transpile existing GeoIR WITH proofs and measure solve_rate "
             "of the uniform tactic (grind/nlinarith)")
    sp.add_argument("translations",
                    help="a translations.json (envelopes with `geoir`)")
    sp.add_argument("--out-dir", default=None, dest="out_dir")
    sp.add_argument("--eval", default=None,
                    help="an eval.json; restrict to type-checked statements")
    sp.add_argument("--simp-grind", action="store_true", dest="simp_grind",
                    help="unfold with `simp [...] at *` instead of `dsimp`")
    sp.add_argument("--tolerant", action="store_true",
                    help="wrap the unfold in `try` so a no-progress simp/dsimp "
                         "doesn't abort before the solver (GeoIR mode)")
    sp.add_argument("--lean", action="store_true",
                    help="force baseline mode: prove the `lean` field")
    sp.add_argument("--workers", type=int, default=4)
    sp.add_argument("--timeout", type=int, default=300)
    sp.set_defaults(func=_cmd_reprove)

    _add_run_args(sub.add_parser(
        "run", help="full pipeline over a problem dataset"))

    sp = sub.add_parser(
        "baseline",
        help="NO-IR ablation: translate NL straight to Lean (no GeoIR)")
    sp.add_argument("--data", default=None,
                    help="path to a problems JSON (default data/geometry_problems.json)")
    sp.add_argument("--out-dir", default=None, dest="out_dir",
                    help="base dir for outputs (generated/ and results/)")
    sp.add_argument("--limit", type=int, default=None)
    sp.add_argument("--ids", default=None, help="comma-separated problem ids")
    sp.add_argument("--check", action="store_true", help="Lean-check results")
    sp.add_argument("--prove", action="store_true",
                    help="ask the model for a proof instead of a `sorry` stub")
    sp.add_argument("--workers", type=int, default=4)
    sp.add_argument("--batch-size", type=int, default=1, dest="batch_size")
    sp.add_argument("--procs", type=int, default=1,
                    help="spread the problems across this many OS processes "
                         "instead of in-process threads (default 1); for "
                         "--llm-backend cli at scale")
    sp.add_argument("--timeout", type=int, default=300)
    sp.add_argument("--model", default=None)
    sp.add_argument("--llm-backend", choices=_LLM_BACKEND_CHOICES,
                    default="auto", dest="llm_backend", help=_LLM_BACKEND_HELP)
    sp.set_defaults(func=_cmd_baseline)

    sp = sub.add_parser("demo", help="transpile the built-in few-shot examples")
    sp.add_argument("--check", action="store_true", help="Lean-check results")
    sp.add_argument("--prove", action="store_true",
                    help="attempt proofs instead of emitting `sorry` stubs")
    sp.add_argument("--simp-grind", action="store_true", dest="simp_grind",
                    help="unfold with `simp [...] at *` instead of `dsimp` "
                         "before the solver (the simp + grind combination); "
                         "only affects `--prove`")
    sp.add_argument("--workers", type=int, default=4)
    sp.add_argument("--timeout", type=int, default=300)
    sp.set_defaults(func=_cmd_demo)

    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    return args.func(args)


# --------------------------------------------------------------------------
# Flat top-level entry points
#
# `geoformalize` runs the NL -> GeoIR -> Lean pipeline; `geoprove` runs the
# proof-search agent. They expose the same args as `geoformalizer run` /
# `geoformalizer prove` but skip the subcommand level, so they read cleanly
# in shell history (e.g. `geoformalize --batch-size 8` vs
# `geoformalizer run --batch-size 8`).
# --------------------------------------------------------------------------


def main_formalize(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        prog="geoformalize",
        description="NL -> GeoIR -> Lean 4 autoformalization over a dataset.")
    _add_run_args(p)
    args = p.parse_args(argv)
    return _cmd_run(args)


def main_prove(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        prog="geoprove",
        description="LLM proof-search agent for GeoFormalizer's Lean output.")
    _add_prove_args(p)
    args = p.parse_args(argv)
    return _cmd_prove(args)


if __name__ == "__main__":
    sys.exit(main())
