"""
Vacuity audit for the NO-IR baseline.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

from ..Transpile.template import HEARTBEATS, REC_DEPTH, lean_ident
from .run import project_root, run_files
from .vacuity import VAC_STATUSES, VacuityReport, VacuityResult, _verdict_for

# Point/number binder types that are NOT hypotheses (everything else in a binder
# is treated as a Prop hypothesis, i.e. a premise).
_NON_HYP_TYPES = {"Point", "Geo.Point", "EuclideanSpace",
                  "ℝ", "ℕ", "ℤ", "ℚ", "Real", "Nat", "Int", "Rat"}

_THEOREM_HEAD = re.compile(r"^\s*theorem\s+([A-Za-z_][A-Za-z0-9_']*)\s*",
                           re.DOTALL)


def _scan_depth_split(s: str, targets: set[str]) -> list[int]:
    """Indices of top-level (paren/brace/bracket depth 0) single-char targets."""
    depth = 0
    out: list[int] = []
    for i, c in enumerate(s):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and c in targets:
            out.append(i)
    return out


def _split_theorem(lean: str) -> tuple[str, str, str] | None:
    """Split `theorem <name> <binders> : <type> := <proof>` into
    (name, binders, type_body). Returns None if it cannot be parsed."""
    s = lean.strip()
    m = _THEOREM_HEAD.match(s)
    if not m:
        return None
    name = m.group(1)
    rest = s[m.end():]
    # First top-level `:` ends the binders and starts the type.
    colons = _scan_depth_split(rest, {":"})
    if not colons:
        return None
    # `:=` registers as a `:` at depth 0 too; the real type-colon is the first
    # `:` that is not immediately followed by `=`.
    type_colon = None
    for c in colons:
        if not rest[c + 1:c + 2] == "=":
            type_colon = c
            break
    if type_colon is None:
        return None
    binders = rest[:type_colon].strip()
    after = rest[type_colon + 1:]
    # `:=` at top level separates the type from the proof — but a `let x := e`
    # inside the statement also contains a top-level `:=`. The real boundary is
    # the `:=` that is followed by the proof, i.e. `:= by`. Prefer that; fall
    # back to the LAST top-level `:=` (the lets all precede the goal, which has
    # no `:=`, so the last one is the proof boundary).
    depth = 0
    by_eq = None
    last_eq = None
    for i, c in enumerate(after):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and c == ":" and after[i + 1:i + 2] == "=":
            last_eq = i
            if by_eq is None and re.match(r"=\s*by\b", after[i + 1:]):
                by_eq = i
    eq0 = by_eq if by_eq is not None else last_eq
    type_body = (after[:eq0] if eq0 is not None else after).strip()
    return name, binders, type_body


def _binder_groups(binders: str) -> list[str]:
    """Top-level `( … )` binder groups, respecting nested parens."""
    groups: list[str] = []
    depth = 0
    start = None
    for i, c in enumerate(binders):
        if c == "(":
            if depth == 0:
                start = i + 1
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0 and start is not None:
                groups.append(binders[start:i])
                start = None
    return groups


def _has_hyp_binder(binders: str) -> bool:
    """True if the signature has a Prop (hypothesis) binder, e.g. `(h : ...)`."""
    for grp in _binder_groups(binders):
        if ":" not in grp:
            continue
        ty = grp.split(":", 1)[1].strip()
        head = ty.split()[0] if ty else ""
        # a binder is a hypothesis unless its type is a point/number type
        if head not in _NON_HYP_TYPES and ty not in _NON_HYP_TYPES:
            return True
    return False


def build_lean_probe(lean: str, problem_id: str) -> str | None:
    """Build a `... → False` probe from a baseline Lean theorem.

    Returns the probe Lean source, or None if the theorem has no premises
    (cannot be vacuous) or could not be parsed.
    """
    parsed = _split_theorem(lean)
    if parsed is None:
        return None
    _, binders, body = parsed
    body = body.replace("->", "→")
    arrows = _scan_depth_split(body, {"→"})
    if arrows:
        # Replace everything after the last top-level arrow with `False`.
        new_body = body[:arrows[-1]].rstrip() + " → False"
    elif _has_hyp_binder(binders):
        new_body = "False"
    else:
        return None                                # no premises → cannot be vacuous

    name = lean_ident(problem_id) + "_lvac"
    head = (f"-- GeoFormalizer baseline vacuity probe: {problem_id}\n"
            "import GeoIR.IR.GeoIR\n"
            "import GeoTheorem.Euclidean\n\n"
            f"set_option maxHeartbeats {HEARTBEATS}\n"
            f"set_option maxRecDepth {REC_DEPTH}\n\n")
    sig = f" {binders}" if binders else ""
    # `try` on the algebraization (so "no progress" never aborts) and on the
    # closers (so a goal we cannot refute is left unsolved → Lean reports
    # "unsolved goals" = proof_fail = not_shown_vacuous, rather than a raw
    # tactic error). Mirrors Transpile.template.proof_block (Euclidean backend).
    proof = ("  intros\n"
             "  try geo_algebraize\n"
             "  try casesm* _ ∧ _\n"
             "  all_goals (try (first\n"
             "    | grind (ringSteps := 100000)\n"
             "    | nlinarith [sq_nonneg (0:ℝ)]))\n")
    return (head + f"theorem {name}{sig} :\n    {new_body} := by\n" + proof)


def run_lean_vacuity(entries: list[dict], out_dir: Path | str,
                     results_dir: Path | str, *, ids: set[str] | None = None,
                     workers: int = 4, timeout: int = 120,
                     root: Path | None = None, log=print) -> VacuityReport:
    """Audit baseline (raw-Lean) formalizations for vacuity. Mirrors
    :func:`Eval.vacuity.run_vacuity` but reads the `lean` field."""
    out_dir = Path(out_dir)
    results_dir = Path(results_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    results_dir.mkdir(parents=True, exist_ok=True)
    root = root or project_root()

    eligible = [e for e in entries if e.get("lint_ok") and e.get("lean")
                and (ids is None or e.get("id") in ids)]
    probe_files: list[tuple[str, str]] = []
    pre: list[VacuityResult] = []
    for e in eligible:
        pid = e.get("id", "problem")
        try:
            code = build_lean_probe(e["lean"], pid)
        except Exception as ex:                    # noqa: BLE001
            pre.append(VacuityResult(pid, "probe_error",
                                     message=f"probe build failed: {ex}"))
            continue
        if code is None:
            pre.append(VacuityResult(pid, "no_hypotheses",
                                     message="no premises / unparseable goal"))
            continue
        path = out_dir / f"{lean_ident(pid)}_lvac.lean"
        path.write_text(code, encoding="utf-8")
        probe_files.append((pid, str(path)))
    log(f"[lean-vacuity] built {len(probe_files)} probe(s); "
        f"{sum(1 for r in pre if r.verdict == 'no_hypotheses')} with no "
        f"premises, {sum(1 for r in pre if r.verdict=='probe_error')} unparseable")

    results: list[VacuityResult] = list(pre)
    if probe_files:
        log(f"[lean-vacuity] running lean on {len(probe_files)} probe(s)...")
        checks = run_files(probe_files, root=root, workers=workers,
                           timeout=timeout,
                           on_result=lambda r: log(
                               f"  {_verdict_for(r.status):18} {r.problem_id} "
                               f"(lean: {r.status})"))
        stem_to_pid = {Path(p).stem: pid for pid, p in probe_files}
        for c in checks:
            pid = stem_to_pid.get(c.problem_id, c.problem_id)
            results.append(VacuityResult(pid, _verdict_for(c.status),
                                         c.status, c.elapsed, c.message, c.file))

    counts = {s: 0 for s in VAC_STATUSES}
    for r in results:
        counts[r.verdict] = counts.get(r.verdict, 0) + 1
    report = VacuityReport(total=len(eligible), probed=len(probe_files),
                           counts=counts,
                           results=sorted(results, key=lambda r: r.problem_id))
    payload = {
        "mode": "lean_baseline",
        "total_eligible": report.total,
        "probed": report.probed,
        "counts": report.counts,
        "vacuous_rate": round(report.vacuous_rate, 4),
        "results": [r.to_dict() for r in report.results],
    }
    (results_dir / "vacuity_lean.json").write_text(
        json.dumps(payload, indent=2), encoding="utf-8")
    log(f"[lean-vacuity] wrote {results_dir / 'vacuity_lean.json'}  "
        f"(vacuous={counts['vacuous']}/{report.probed}, "
        f"rate={report.vacuous_rate:.3f})")
    return report
