"""Formalize geometry benchmarks with GeoIR and evaluate the results."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import sys
import threading
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PYLIBS = ROOT / ".pylibs"
if PYLIBS.exists():
    sys.path.insert(0, str(PYLIBS))
sys.path.insert(0, str(ROOT / "GeoFormalizer"))
sys.path.insert(0, str(ROOT))

from run_config import open_run, write_json

from GeoIR.Eval import check_file
from GeoIR.LLM import GeoIRTranslator, LeanTranslator
from GeoIR.LLM.lean_baseline import normalize_lean
from GeoIR.Transpile import render_plain
from GeoIR.Transpile.template import header, lean_ident, with_informal

DATASETS = {
    "sample": ROOT / "data/lean_proof_bench_v2_selected.json",
    "imo43": ROOT / "data/legacy/imo_pass1/manifest.jsonl",
    "merged142": ROOT / "data/merged_bench.json",
    "informal200": ROOT / "data/informal_200.json",
}
TYPECHECK_OK = {"solved", "proof_fail"}   # statement typechecked; proof is a sorry



def load_dataset(spec: str) -> list[dict]:
    path = DATASETS.get(spec, Path(spec))
    if not path.exists():
        raise SystemExit(f"dataset not found: {spec}")
    if path.suffix == ".jsonl":
        rows = [json.loads(l) for l in path.read_text(encoding="utf-8").splitlines()
                if l.strip()]
        seen = Counter()
        for row in rows:
            pid = str(row.get("problem_id") or row["id"])
            seen[pid] += 1
            row.update(id=pid, _row_key=pid if seen[pid] == 1 else f"{pid}#{seen[pid]}")
    else:
        data = json.loads(path.read_text(encoding="utf-8"))
        rows = data if isinstance(data, list) else data["problems"]
        counts = Counter(str(row["id"]) for row in rows)
        seen = Counter()
        for row in rows:
            pid = str(row["id"])
            seen[pid] += 1
            row["_row_key"] = pid if counts[pid] == 1 else f"{pid}#{seen[pid]}"
    normalized = []
    for row in rows:
        informal = row.get("informal") or row.get("problem_nl") or row.get("problem")
        if not isinstance(informal, str) or not informal.strip():
            raise ValueError(f"{path}: missing problem text for {row['id']}")
        normalized.append({"row_key": str(row["_row_key"]), "id": str(row["id"]),
                           "informal": informal.strip(), "gold": row.get("formal") or row.get("lean")})
    return normalized


def select(rows: list[dict], only: str | None, limit: int | None) -> list[dict]:
    if only:
        want = {x.strip() for x in only.split(",") if x.strip()}
        rows = [r for r in rows if r["row_key"] in want or r["id"] in want
                or r["id"].split("/")[-1] in want]
    return rows[:limit] if limit else rows


# Stage1 : Sampling
def _ident(row_key: str) -> str:
    stem = re.sub(r"[^A-Za-z0-9_]", "_", row_key)[:96]
    return f"{stem}_{hashlib.sha256(row_key.encode()).hexdigest()[:16]}"


def _sample_key(row_key: str, s: int) -> str:
    return f"{row_key}::s{s}"


def read_jsonl(path: Path, key: str) -> dict[str, dict]:
    out: dict[str, dict] = {}
    if path.exists():
        with path.open("rb+") as sink:
            while True:
                start = sink.tell()
                line = sink.readline()
                if not line:
                    break
                if not line.endswith(b"\n"):
                    sink.truncate(start)
                    break
                if line.strip():
                    rec = json.loads(line)
                    out[rec[key]] = rec
    return out


def _make_faithful(args):
    if not (args.faithful_judge or args.faithful_best > 1):
        return None
    from GeoIR.Eval import make_inloop_scorer
    from GeoIR.LLM.client import FaithfulConfig
    scorer, _ = make_inloop_scorer(args.faithful_judge,
                                   threshold=args.faithful_threshold)
    return FaithfulConfig(samples=args.faithful_best,
                          threshold=args.faithful_threshold,
                          judge_repairs=args.faithful_repairs,
                          scorer=scorer)


def generate_one(args, row: dict, s: int, api_key: str | None,
                 generated_dir: Path) -> dict:
    """One (problem, sample): translate, transpile, write the .lean artifact."""
    rec: dict = {"sample_key": _sample_key(row["row_key"], s),
                 "row_key": row["row_key"], "id": row["id"], "sample": s}
    try:
        if args.arm == "geoir":
            tr = GeoIRTranslator(model=args.model, backend=args.backend,
                                  max_repairs=args.repairs, timeout=args.timeout,
                                  max_tokens=args.max_tokens, api_key=api_key)
            res = tr.translate(row["informal"], row["id"],
                               faithful=_make_faithful(args))
            rec.update(ok=bool(res.ok), geoir=res.geoir,
                       judge_error=getattr(res, "judge_error", None),
                       lint_errors=res.lint_errors, attempts=res.attempts,
                       faith_score=getattr(res, "faith_score", None))
            if not res.ok or rec["judge_error"]:
                return rec
            lean_code = render_plain(row["id"], res.geoir).lean_code
        else:
            tr = LeanTranslator(model=args.model, backend=args.backend,
                                max_repairs=args.repairs, timeout=args.timeout,
                                max_tokens=args.max_tokens, api_key=api_key,
                                prove=False, prompt_style=args.prompt_style)
            res = tr.translate(row["informal"], row["id"])
            rec.update(ok=bool(res.ok), attempts=getattr(res, "attempts", None))
            if not res.ok:
                return rec
            body = normalize_lean(res.lean, lean_ident(row["id"]))
            lean_code = header(
                row["id"], "lean_baseline",
                ["GeoTheorem.Euclidean"],
            ) + body.strip() + "\n"
    except Exception as exc:
        rec.update(ok=False, error=str(exc)[:300])
        return rec
    try:
        generated_dir.mkdir(parents=True, exist_ok=True)
        path = generated_dir / f"{_ident(rec['sample_key'])}.lean"
        path.write_text(with_informal(lean_code, row["informal"]), encoding="utf-8")
        rec.update(lean=lean_code, lean_file=str(path), transpile_ok=True)
    except Exception as exc:
        rec.update(transpile_ok=False, transpile_error=str(exc)[:300])
    return rec


def run_sampling(args, rows: list[dict], out_dir: Path,
                 api_key: str | None) -> dict[str, dict]:
    sink_path = out_dir / "samples.jsonl"
    done = read_jsonl(sink_path, "sample_key")
    todo = [(row, s) for row in rows for s in range(args.samples)
            if (not (prior := done.get(_sample_key(row["row_key"], s)))
                or prior.get("judge_error"))]
    if done:
        print(f"[resume] {len(done)} sample(s) already generated", flush=True)
    if not todo:
        return done
    lock = threading.Lock()
    t0 = time.time()
    with sink_path.open("a", buffering=1) as sink, \
            ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(generate_one, args, row, s, api_key,
                          out_dir / "generated") for row, s in todo]
        for i, fut in enumerate(as_completed(futs), 1):
            rec = fut.result()
            with lock:
                sink.write(json.dumps(rec, ensure_ascii=False) + "\n")
                done[rec["sample_key"]] = rec
                print(f"[gen {i}/{len(todo)}] {rec['sample_key']:48s} "
                      f"ok={rec.get('ok')} transpile={rec.get('transpile_ok')} "
                      f"({time.time() - t0:.0f}s)", flush=True)
    return done

# Stage 2: Check
def run_typecheck(args, samples: dict[str, dict], out_dir: Path) -> dict[str, dict]:
    sink_path = out_dir / "typecheck.jsonl"
    done = read_jsonl(sink_path, "sample_key")
    todo = [r for r in samples.values()
            if r.get("transpile_ok") and r["sample_key"] not in done]
    if todo:
        lock = threading.Lock()
        with sink_path.open("a", buffering=1) as sink, \
                ThreadPoolExecutor(max_workers=args.check_workers) as ex:
            futs = {ex.submit(check_file, r["lean_file"], r["id"],
                              timeout=args.timeout, isolated=True): r for r in todo}
            for i, fut in enumerate(as_completed(futs), 1):
                r = futs[fut]
                try:
                    res = fut.result()
                    rec = {"sample_key": r["sample_key"], "status": res.status,
                           "message": res.message}
                except Exception as exc:  # noqa: BLE001
                    rec = {"sample_key": r["sample_key"], "status": "check_error",
                           "message": str(exc)[:200]}
                with lock:
                    sink.write(json.dumps(rec, ensure_ascii=False) + "\n")
                    done[rec["sample_key"]] = rec
                    print(f"[check {i}/{len(todo)}] {rec['sample_key']:48s} "
                          f"{rec['status']}", flush=True)
    return done


# Stage 3: Summary.
def pass_at_k(n: int, c: int, k: int) -> float:
    """Unbiased pass@k over n samples with c successes (Chen et al., 2021)."""
    if n - c < k:
        return 1.0
    return 1.0 - math.prod((n - c - i) / (n - i) for i in range(k))


def summarize_metric(rows: list[dict], samples: dict[str, dict],
                     success: dict[str, bool], n: int) -> dict:
    ks = sorted({k for k in (1, 2, 4, 8, 16, n) if 1 <= k <= n})
    per_problem = {}
    for row in rows:
        keys = [_sample_key(row["row_key"], s) for s in range(n)]
        judged = [k for k in keys if k in success]
        c = sum(success[k] for k in judged)
        per_problem[row["row_key"]] = {"n": len(judged), "c": c}
    scored = {rk: v for rk, v in per_problem.items() if v["n"]}
    return {
        "problems": len(rows),
        "judged_problems": len(scored),
        "pass_at_k": {
            f"pass@{k}": (sum(pass_at_k(v["n"], v["c"], min(k, v["n"]))
                              for v in scored.values()) / len(scored)
                          if scored else 0.0)
            for k in ks},
        "solved_any": sum(1 for v in scored.values() if v["c"] > 0),
        "per_problem": per_problem,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--dataset", default="sample",
                    help="sample | informal200 | path to a .json/.jsonl bench")
    ap.add_argument("--arm", choices=["geoir", "direct"], default="geoir")
    ap.add_argument("--prompt-style", choices=["full", "simple"],
                    default="full", dest="prompt_style",
                    help="direct arm only: 'full' = notation table + rules + "
                    "few-shots (prompt_lean); 'simple' = bare NL->Lean ask "
                    "(prompt_simple)")
    ap.add_argument("--samples", type=int, default=1,
                    help="independent generations per problem (pass@N)")
    ap.add_argument("--metric", default="typecheck",
                    help="typecheck (default), or an empty string to skip evaluation")
    ap.add_argument("--repairs", type=int, default=0,
                    help="lint-repair turns per generation (0 = pure pass@1 style)")
    # In-loop faithfulness-guided repair (geoir arm only). Off unless
    # --faithful-judge is set (or --faithful-best > 1). See _make_faithful.
    ap.add_argument("--faithful-judge", default=None, dest="faithful_judge",
                    help="judge backend for in-loop faithfulness repair, e.g. "
                         "cli:opus / api:claude-opus-4-8 / deepseek "
                         "(geoir arm only; off by default)")
    ap.add_argument("--faithful-threshold", type=float, default=0.5,
                    dest="faithful_threshold",
                    help="accept / stop repairing a candidate once F >= this "
                         "(default 0.5)")
    ap.add_argument("--faithful-repairs", type=int, default=1,
                    dest="faithful_repairs",
                    help="max faithfulness-feedback repair turns per candidate "
                         "(default 1)")
    ap.add_argument("--faithful-best", type=int, default=1, dest="faithful_best",
                    help="best-of-N candidates per generation, ranked by F "
                         "(default 1 = no best-of-N)")
    ap.add_argument("--backend", default="deepseek",
                    help="deepseek/xiaomi/qwen/glm/minimax/gpt (OpenAI-compatible API) | "
                         "api (Anthropic API) | cli (claude CLI) | "
                         "codex (OpenAI Codex CLI, `codex login`, no key)")
    ap.add_argument("--model", default=None)
    ap.add_argument("--max-tokens", type=int, default=None, dest="max_tokens",
                    help="LLM output budget; default = the provider's full cap "
                         "(reasoning models spend it on thinking too)")
    ap.add_argument("--only", default=None, help="comma-separated row_key/id")
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--workers", type=int, default=8, help="LLM concurrency")
    ap.add_argument("--check-workers", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--key-file", type=Path, default=None,
                    help="file holding the API key (else $DEEPSEEK_API_KEY)")
    ap.add_argument("--out-dir", type=Path, default=None,
                    help="run directory; reuse to resume a previous run")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args(argv)

    metrics = {m.strip() for m in args.metric.split(",") if m.strip()}
    bad = metrics - {"typecheck"}
    if bad:
        raise SystemExit(f"unknown metric(s): {sorted(bad)}")

    faithful_on = bool(args.faithful_judge) or args.faithful_best > 1
    if faithful_on and args.arm != "geoir":
        raise SystemExit("in-loop faithfulness repair (--faithful-*) is geoir-arm "
                         "only; the direct arm produces no GeoIR AST to score")

    rows = select(load_dataset(args.dataset), args.only, args.limit)
    print(f"[select] {len(rows)} problem(s) x {args.samples} sample(s) "
          f"arm={args.arm} metrics={sorted(metrics)}")
    if args.dry_run:
        return 0

    with open_run(ROOT, "formalizer", args.out_dir, args, rows) as out_dir:
        print(f"[out] {out_dir}")
        return run(args, rows, metrics, faithful_on, out_dir)


def run(args, rows, metrics, faithful_on, out_dir):
    api_key = None
    if args.key_file:
        api_key = args.key_file.read_text().strip()
    elif args.backend == "deepseek" and not os.environ.get("DEEPSEEK_API_KEY"):
        print("DEEPSEEK_API_KEY is not set; refusing to call the API.",
              file=sys.stderr)
        return 2

    if args.faithful_judge:
        _make_faithful(args)  # fail before sampling if the requested backend is unavailable
    samples = run_sampling(args, rows, out_dir, api_key)

    summary: dict = {"metadata": {
        "dataset": args.dataset, "arm": args.arm, "samples": args.samples,
        "repairs": args.repairs, "backend": args.backend,
        "model": args.model or "provider default", "metrics": sorted(metrics),
        "faithful": ({"judge": args.faithful_judge,
                      "threshold": args.faithful_threshold,
                      "repairs": args.faithful_repairs,
                      "best": args.faithful_best} if faithful_on else None),
    }}
    judge_errors = sum(bool(r.get("judge_error")) for r in samples.values())
    gen_ok = sum(1 for r in samples.values() if r.get("transpile_ok"))
    summary["generated"] = {"samples": len(samples), "transpiled": gen_ok,
                            "judge_errors": judge_errors}

    # A sample that failed translation/transpile is a FAILED sample: it stays
    # in the pass@k denominator (only never-generated samples are excluded).
    if "typecheck" in metrics:
        tc = run_typecheck(args, samples, out_dir)
        summary["typecheck"] = summarize_metric(
            rows, samples,
            {k: tc.get(k, {}).get("status") in TYPECHECK_OK for k, r in samples.items()
             if not r.get("judge_error")},
            args.samples)
        summary["typecheck"]["counts"] = dict(sorted(Counter(
            v["status"] for v in tc.values()).items()))

    write_json(out_dir / "summary.json", summary)
    printable = {k: ({kk: vv for kk, vv in v.items() if kk != "per_problem"}
                     if isinstance(v, dict) else v) for k, v in summary.items()}
    print(json.dumps(printable, ensure_ascii=False, indent=2))
    print(f"[summary] {out_dir / 'summary.json'}")
    return 1 if any(r.get("judge_error") for r in samples.values()) else 0


if __name__ == "__main__":
    raise SystemExit(main())
