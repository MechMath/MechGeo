"""
Vacuity audit for formalized statements.
"""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass, field
from pathlib import Path

from ..IR import GeoIRSyntaxError
from ..Transpile import transpile_vacuity
from ..Transpile.template import lean_ident
from .run import check_file, project_root, run_files

# A probe maps a Lean check status onto a vacuity verdict.
VAC_STATUSES = ("vacuous", "not_shown_vacuous", "no_hypotheses", "probe_error")

# Lean outcomes (from Eval.run.classify) that mean "the contradiction was NOT
# established", as opposed to the probe itself failing to build.
_INCONCLUSIVE = {"proof_fail", "timeout"}


@dataclass
class VacuityResult:
    problem_id: str
    verdict: str                     # one of VAC_STATUSES
    lean_status: str = ""            # raw status of the probe Lean run
    elapsed: float = 0.0
    message: str = ""
    probe_file: str = ""

    def to_dict(self) -> dict:
        return asdict(self)


@dataclass
class VacuityReport:
    total: int                       # problems considered (had a statement)
    probed: int                      # problems with >=1 hypothesis (probe built)
    counts: dict = field(default_factory=dict)
    results: list = field(default_factory=list)

    @property
    def vacuous_rate(self) -> float:
        """Fraction of *probed* problems shown to be vacuous."""
        return self.counts.get("vacuous", 0) / self.probed if self.probed else 0.0


def _verdict_for(lean_status: str) -> str:
    if lean_status == "solved":
        return "vacuous"
    if lean_status in _INCONCLUSIVE:
        return "not_shown_vacuous"
    # type_fail / translation_fail / error on the probe itself: we couldn't even
    # form a well-typed `... → False`, so we can't conclude anything.
    return "probe_error"


def _eligible(entry: dict) -> bool:
    """Only audit statements that actually made it into Lean well-typed."""
    return bool(entry.get("lint_ok")) and bool(entry.get("geoir"))


def restrict_to_typechecked(entries: list[dict],
                            eval_report_path: str | Path) -> set[str]:
    """Ids whose statement type-checked, read from an Eval `eval.json`.

    ``solved`` and ``proof_fail`` both mean the *statement* compiled (only the
    proof was missing/incomplete); ``type_fail``/``translation_fail``/``error``
    mean it never type-checked, so those are excluded from the vacuity base.
    """
    data = json.loads(Path(eval_report_path).read_text(encoding="utf-8"))
    ok = {"solved", "proof_fail"}
    return {r["problem_id"] for r in data.get("results", [])
            if r.get("status") in ok}


def build_probes(entries: list[dict], out_dir: Path, *,
                 strategy: str = "grind", simp_grind: bool = True,
                 ids: set[str] | None = None,
                 log=print) -> tuple[list[tuple[str, str]], list[VacuityResult]]:
    """Write a `<id>_vac.lean` probe for every eligible, hypothesis-bearing
    problem. Returns ``(probe_files, pre_results)`` where ``pre_results`` holds
    the already-decided verdicts (`no_hypotheses` / `probe_error` at build time).
    """
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    probe_files: list[tuple[str, str]] = []
    pre: list[VacuityResult] = []
    for entry in entries:
        pid = entry.get("id", "problem")
        if ids is not None and pid not in ids:
            continue
        if not _eligible(entry):
            continue
        try:
            res = transpile_vacuity(pid, entry["geoir"], strategy=strategy,
                                    simp_grind=simp_grind)
        except (GeoIRSyntaxError, Exception) as e:  # noqa: BLE001
            pre.append(VacuityResult(pid, "probe_error",
                                     message=f"probe build failed: {e}"))
            continue
        if res is None:
            pre.append(VacuityResult(pid, "no_hypotheses",
                                     message="no hypotheses to falsify"))
            continue
        path = out_dir / f"{lean_ident(pid)}_vac.lean"
        path.write_text(res.lean_code, encoding="utf-8")
        probe_files.append((pid, str(path)))
    log(f"[vacuity] built {len(probe_files)} probe(s); "
        f"{sum(1 for r in pre if r.verdict == 'no_hypotheses')} problem(s) "
        f"have no hypotheses")
    return probe_files, pre


def run_vacuity(entries: list[dict], out_dir: Path | str,
                results_dir: Path | str, *, strategy: str = "grind",
                simp_grind: bool = True, ids: set[str] | None = None,
                workers: int = 4, timeout: int = 120,
                root: Path | None = None, log=print) -> VacuityReport:
    """Build probes, run them through Lean, and classify each problem.

    ``ids`` restricts the audit to a set of problem ids (e.g. only those whose
    statement type-checked — see :func:`restrict_to_typechecked`).
    """
    out_dir = Path(out_dir)
    results_dir = Path(results_dir)
    results_dir.mkdir(parents=True, exist_ok=True)
    root = root or project_root()

    probe_files, pre = build_probes(entries, out_dir, strategy=strategy,
                                    simp_grind=simp_grind, ids=ids, log=log)

    results: list[VacuityResult] = list(pre)
    if probe_files:
        log(f"[vacuity] running lean on {len(probe_files)} probe(s)...")
        checks = run_files(probe_files, root=root, workers=workers,
                           timeout=timeout,
                           on_result=lambda r: log(
                               f"  {_verdict_for(r.status):18} {r.problem_id} "
                               f"(lean: {r.status})"))
        by_id = {c.problem_id: c for c in checks}
        # check_file derives the id from the file stem ("<id>_vac"); recover the
        # original problem id from the (pid, path) pairs we submitted.
        stem_to_pid = {Path(p).stem: pid for pid, p in probe_files}
        for c in checks:
            pid = stem_to_pid.get(c.problem_id, c.problem_id)
            results.append(VacuityResult(
                pid, _verdict_for(c.status), c.status, c.elapsed,
                c.message, c.file))

    counts = {s: 0 for s in VAC_STATUSES}
    for r in results:
        counts[r.verdict] = counts.get(r.verdict, 0) + 1
    eligible = [e for e in entries
                if _eligible(e) and (ids is None or e.get("id") in ids)]
    report = VacuityReport(total=len(eligible), probed=len(probe_files),
                           counts=counts,
                           results=sorted(results, key=lambda r: r.problem_id))

    payload = {
        "total_eligible": report.total,
        "probed": report.probed,
        "counts": report.counts,
        "vacuous_rate": round(report.vacuous_rate, 4),
        "strategy": strategy,
        "simp_grind": simp_grind,
        "results": [r.to_dict() for r in report.results],
    }
    (results_dir / "vacuity.json").write_text(
        json.dumps(payload, indent=2), encoding="utf-8")
    log(f"[vacuity] wrote {results_dir / 'vacuity.json'}  "
        f"(vacuous={counts['vacuous']}/{report.probed} probed, "
        f"rate={report.vacuous_rate:.3f})")
    return report
