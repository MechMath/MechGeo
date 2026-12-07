"""
Soundness audit for proved formalizations.
"""
from __future__ import annotations

import json
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path

from ..IR import GeoIRSyntaxError
from ..Transpile import transpile_triviality, transpile_vacuity
from ..Transpile.template import geoir_from_source, lean_ident
from .run import project_root, run_files

AUDIT_VERDICTS = ("genuine", "trivial", "vacuous", "inconclusive",
                  "no_hypotheses")

_PASSED = {"proof_fail"}
_TRIGGERED = "solved"

_INFORMAL = re.compile(r'/- Informal statement:\n(.*?)\n-/', re.DOTALL)

_TOPLEVEL_EXFALSO = re.compile(
    r'(?m)^[ \t]{0,2}(exfalso|apply\s+absurd|exact\s+absurd|'
    r'apply\s+False\.elim|exact\s+False\.elim)\b')


def proof_is_vacuous(proof: str | None) -> bool:
    return bool(proof) and bool(_TOPLEVEL_EXFALSO.search(proof))


@dataclass
class AuditResult:
    problem_id: str
    verdict: str                      # one of AUDIT_VERDICTS
    triv_status: str = ""             # raw Lean status of the triviality probe
    vac_status: str = ""              # raw Lean status of the vacuity probe
    vac_evidence: str = ""            # "probe" | "proof" | "" — how vacuity was shown
    message: str = ""
    triv_file: str = ""
    vac_file: str = ""

    def to_dict(self) -> dict:
        return asdict(self)


@dataclass
class AuditReport:
    total: int                        # solved problems considered
    counts: dict = field(default_factory=dict)
    results: list = field(default_factory=list)

    @property
    def genuine_rate(self) -> float:
        return self.counts.get("genuine", 0) / self.total if self.total else 0.0


def extract_geoir(lean_path: str | Path) -> str | None:
    """Read the GeoIR recorded in a generated Lean file."""
    try:
        return geoir_from_source(Path(lean_path).read_text(encoding="utf-8"))
    except OSError:
        return None


def solved_entries_from_proofs(proofs_dir: str | Path,
                               log=print) -> list[dict]:
    proofs_dir = Path(proofs_dir)
    entries: list[dict] = []
    for jf in sorted(proofs_dir.glob("*.json")):
        try:
            res = json.loads(jf.read_text(encoding="utf-8"))["results"][0]
        except (OSError, json.JSONDecodeError, KeyError, IndexError):
            continue
        if not res.get("proved"):
            continue
        pid = res.get("problem_id", jf.stem)
        # Prefer the recorded proof file; fall back to a sibling <id>.lean.
        candidates = [res.get("lean_file"), proofs_dir / f"{pid}.lean"]
        for candidate in candidates:
            if not candidate:
                continue
            try:
                source = Path(candidate).read_text(encoding="utf-8")
            except OSError:
                continue
            geoir = geoir_from_source(source)
            if geoir:
                break
        else:
            log(f"[audit] {pid}: skipped (no GeoIR source found)")
            continue
        informal = _INFORMAL.search(source)
        nl = informal.group(1).strip() if informal else ""
        entries.append({"id": pid, "geoir": geoir, "nl": nl,
                        "proof": res.get("proof") or ""})
    return entries


def _gate(status: str) -> str:
    """Reduce a probe's Lean status to triggered / passed / unknown."""
    if status == _TRIGGERED:
        return "triggered"
    if status in _PASSED:
        return "passed"
    return "unknown"          # timeout / type_fail / translation_fail / error


def _verdict(triv_status: str, vac_status: str) -> str:
    if _gate(vac_status) == "triggered":
        return "vacuous"
    if _gate(triv_status) == "triggered":
        return "trivial"
    if _gate(triv_status) == "passed" and _gate(vac_status) == "passed":
        return "genuine"
    return "inconclusive"     # a gate could not be applied (probe didn't build)


def _build(entries: list[dict], transpiler, suffix: str, out_dir: Path,
           ids: set[str] | None, log) -> tuple[list[tuple[str, str]],
                                                dict[str, str]]:
    """Write one probe per entry. Returns ``(probe_files, pre)`` where ``pre``
    maps pid -> a pre-decided status (``no_hypotheses`` / ``probe_error``)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    probe_files: list[tuple[str, str]] = []
    pre: dict[str, str] = {}
    for entry in entries:
        pid = entry["id"]
        if ids is not None and pid not in ids:
            continue
        try:
            res = transpiler(pid, entry["geoir"])
        except (GeoIRSyntaxError, Exception) as e:  # noqa: BLE001
            pre[pid] = "probe_error"
            log(f"[audit] {pid}: {suffix} probe build failed: {e}")
            continue
        if res is None:
            pre[pid] = "no_hypotheses"
            continue
        path = out_dir / f"{lean_ident(pid)}_{suffix}.lean"
        path.write_text(res.lean_code, encoding="utf-8")
        probe_files.append((pid, str(path)))
    return probe_files, pre


def run_audit(entries: list[dict], out_dir: Path | str,
              results_dir: Path | str, *, ids: set[str] | None = None,
              workers: int = 4, timeout: int = 120,
              root: Path | None = None, log=print) -> AuditReport:
    """Run the triviality + vacuity probes over ``entries`` (each ``{id,
    geoir}``) and classify every problem as genuine / trivial / vacuous /
    inconclusive."""
    out_dir = Path(out_dir)
    results_dir = Path(results_dir)
    results_dir.mkdir(parents=True, exist_ok=True)
    root = root or project_root()

    triv_files, triv_pre = _build(entries, transpile_triviality, "triv",
                                  out_dir, ids, log)
    vac_files, vac_pre = _build(entries, transpile_vacuity, "vac",
                                out_dir, ids, log)

    def _run(label, files):
        if not files:
            return {}
        log(f"[audit] running {len(files)} {label} probe(s)...")
        checks = run_files(files, root=root, workers=workers, timeout=timeout,
                           on_result=lambda r: log(
                               f"  {label:5} {r.status:14} {r.problem_id}"))
        return {c.problem_id: c for c in checks}

    triv_by = _run("triv", triv_files)
    vac_by = _run("vac", vac_files)

    proof_by = {e["id"]: e.get("proof", "") for e in entries}
    considered = [e["id"] for e in entries
                  if ids is None or e["id"] in ids]
    results: list[AuditResult] = []
    for pid in considered:
        triv_status = (triv_by[pid].status if pid in triv_by
                       else triv_pre.get(pid, "probe_error"))
        vac_status = (vac_by[pid].status if pid in vac_by
                      else vac_pre.get(pid, "probe_error"))
        # A problem with no premises cannot be vacuous; treat the missing gate
        # as passed (an empty-hypothesis goal that "proves" is a different,
        # rarer pathology not in scope here).
        if vac_pre.get(pid) == "no_hypotheses":
            vac_status = "proof_fail"
        if triv_pre.get(pid) == "no_hypotheses":
            triv_status = "proof_fail"
        # The accepted proof itself can witness vacuity (top-level `exfalso`)
        # even when the symbolic probe's grind/nlinarith can't rediscover the
        # contradiction certificate — fold that in as a vacuity gate trigger.
        proof_vac = proof_is_vacuous(proof_by.get(pid))
        verdict = _verdict(triv_status, vac_status)
        vac_evidence = ""
        if _gate(vac_status) == "triggered":
            vac_evidence = "probe"
        elif proof_vac:
            verdict, vac_evidence = "vacuous", "proof"
        msg = ("proof closes goal via top-level exfalso/absurd"
               if vac_evidence == "proof" else "")
        results.append(AuditResult(
            pid, verdict, triv_status, vac_status, vac_evidence, msg,
            triv_file=(triv_by[pid].file if pid in triv_by else ""),
            vac_file=(vac_by[pid].file if pid in vac_by else "")))

    counts = {v: 0 for v in AUDIT_VERDICTS}
    for r in results:
        counts[r.verdict] = counts.get(r.verdict, 0) + 1
    report = AuditReport(total=len(results), counts=counts,
                         results=sorted(results, key=lambda r: r.problem_id))

    payload = {
        "total_solved": report.total,
        "counts": report.counts,
        "genuine_rate": round(report.genuine_rate, 4),
        "results": [r.to_dict() for r in report.results],
    }
    (results_dir / "audit.json").write_text(
        json.dumps(payload, indent=2), encoding="utf-8")
    log(f"[audit] wrote {results_dir / 'audit.json'}  "
        f"(genuine={counts['genuine']}/{report.total}, "
        f"trivial={counts['trivial']}, vacuous={counts['vacuous']}, "
        f"inconclusive={counts['inconclusive']})")
    return report
