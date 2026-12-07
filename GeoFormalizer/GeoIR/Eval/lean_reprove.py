"""
Proving experiment for the NO-IR baseline.
"""

from __future__ import annotations

import json
from pathlib import Path

from ..Transpile.template import HEARTBEATS, REC_DEPTH, lean_ident
from .lean_vacuity import _split_theorem
from .run import project_root, run_files, summarize, write_report


def build_lean_proof(lean: str, problem_id: str, *, simp_grind: bool = False,
                     ring_steps: int = 100_000) -> str | None:
    """Rebuild a baseline Lean theorem with a real proof attempt instead of
    `sorry`. Returns None if the theorem cannot be parsed.

    Euclidean backend: the proof algebraizes the statement with
    `geo_algebraize` (tolerant: wrapped in `try` so "no progress" never
    aborts), splits conjunctions, then tries `grind` and `nlinarith` —
    mirroring Transpile.template.proof_block. If neither closes the goal the
    tactic fails cleanly (recognized as `proof_fail` by the classifier), so
    the outcome is solved vs not-solved. `simp_grind` is accepted for
    call-site compatibility but no longer affects the unfolding.
    """
    parsed = _split_theorem(lean)
    if parsed is None:
        return None
    _, binders, body = parsed
    name = lean_ident(problem_id) + "_prove"
    head = (f"-- GeoFormalizer baseline proof attempt: {problem_id}\n"
            "import GeoTheorem.Euclidean\n"
            "open Geo\n\n"
            f"set_option maxHeartbeats {HEARTBEATS}\n"
            f"set_option maxRecDepth {REC_DEPTH}\n\n")
    sig = f" {binders}" if binders else ""
    proof = ("  intros\n"
             "  try geo_algebraize\n"
             "  try casesm* _ ∧ _\n"
             "  all_goals (first\n"
             f"    | grind (ringSteps := {ring_steps})\n"
             "    | nlinarith [sq_nonneg (0:ℝ)])\n")
    return head + f"theorem {name}{sig} :\n    {body} := by\n" + proof


def run_lean_reprove(entries: list[dict], out_dir: Path | str,
                     results_dir: Path | str, *, simp_grind: bool = False,
                     ids: set[str] | None = None, workers: int = 4,
                     timeout: int = 300, root: Path | None = None,
                     log=print) -> dict:
    """Attempt `grind`/`nlinarith` proofs of baseline (raw-Lean) statements."""
    out_dir = Path(out_dir)
    results_dir = Path(results_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    results_dir.mkdir(parents=True, exist_ok=True)
    root = root or project_root()

    eligible = [e for e in entries if e.get("lint_ok") and e.get("lean")
                and (ids is None or e.get("id") in ids)]
    generated: list[tuple[str, str]] = []
    skipped = 0
    for e in eligible:
        pid = e.get("id", "problem")
        code = build_lean_proof(e["lean"], pid, simp_grind=simp_grind)
        if code is None:
            skipped += 1
            continue
        path = out_dir / f"{lean_ident(pid)}_prove.lean"
        path.write_text(code, encoding="utf-8")
        generated.append((pid, str(path)))

    log(f"[lean-reprove] built {len(generated)} proof attempt(s); "
        f"{skipped} unparseable")
    summary: dict = {"arm": "lean_baseline", "simp_grind": simp_grind,
                     "eligible": len(eligible), "generated": len(generated)}
    if generated:
        log(f"[lean-reprove] running lean on {len(generated)} file(s)...")
        results = run_files(generated, root=root, workers=workers,
                            timeout=timeout,
                            on_result=lambda r: log(
                                f"  {r.status:18} {r.problem_id}"))
        report = summarize(results)
        write_report(report, results_dir / "proof_eval_lean.json")
        summary["eval"] = {"counts": report.counts,
                           "solve_rate": round(report.solve_rate, 4),
                           "report": str(results_dir / "proof_eval_lean.json")}
    return summary
