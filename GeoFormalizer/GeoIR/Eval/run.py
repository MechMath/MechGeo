"""
Run generated Lean proof files and classify the outcome.
The result is as following:
1. solved : solved without `sorry` and no errors
2. proof_fail : checked but proof did not close (e.g. unsolved goals, or `sorry` used)
3. type_fail : checked but statement is ill-typed (e.g. type mismatch, unknown identifier)
4. translation_fail
5. timeout
6. error
"""

from __future__ import annotations

import json
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field
from pathlib import Path

# Outcome buckets, best -> worst.
STATUSES = ("solved", "proof_fail", "type_fail", "translation_fail",
            "timeout", "error")


@dataclass
class CheckResult:
    problem_id: str
    file: str
    status: str
    elapsed: float
    message: str = ""
    output: str = ""

    def to_dict(self) -> dict:
        return asdict(self)


def project_root() -> Path:
    """The GeoFormalizer repo root (the directory holding `lakefile.toml`)."""
    return Path(__file__).resolve().parents[3]


# --------------------------------------------------------------------------
# Classification
# --------------------------------------------------------------------------

_TRANSLATION_HINTS = (
    "fromexternal", "external", "could not translate", "no translation",
    "failed to parse external", "unexpected token",
    "filling in blank",
)
_TYPE_HINTS = (
    "type mismatch", "failed to synthesize", "unknown identifier",
    "unknown constant", "unknown namespace", "function expected",
    "application type mismatch", "invalid field",
)
_PROOF_HINTS = (
    "unsolved goals", "grind failed", "`grind` failed", "ring failed",
    "linarith failed", "nlinarith failed", "positivity failed",
    "tactic 'grind'", "tactic failed", "the rewrite",
)


_LEAN_ERROR_LINE_RE = re.compile(r":(\d+):\d+:\s*error:", re.IGNORECASE)


def _fromExternal_block_lines(source_text: str) -> set[int]:
    """1-indexed line numbers covered by a `fromExternal ... := by` block.

    The `irlean` template (Transpile/template.py) emits
        fromExternal GeoIR
          "<geoir>" := by
    so an error reported on any of those lines is a external-syntax translation
    failure, not a real proof/type error on the resulting `Prop`.
    """
    block: set[int] = set()
    inside = False
    for i, line in enumerate(source_text.splitlines(), start=1):
        if not inside and "fromExternal" in line:
            inside = True
        if inside:
            block.add(i)
            if ":= by" in line:
                inside = False
                break
    return block


def classify(returncode: int, output: str, timed_out: bool,
             source_text: str | None = None) -> tuple[str, str]:
    """Map a Lean run to a `(status, message)` pair.

    If `source_text` (the contents of the .lean file under check) is
    provided, errors located inside a `fromExternal ... := by` block are
    treated as `translation_fail` regardless of how Lean phrased them — the
    external-syntax expansion typically surfaces as `Type mismatch when filling in
    blank '...'`, which would otherwise be misclassified as `type_fail`.
    """
    if timed_out:
        return "timeout", "lean timed out"
    low = output.lower()
    if returncode == 0 and "error:" not in low:
        if "sorry" in low:
            return "proof_fail", "proof uses sorry"
        return "solved", "checked"

    first_error = ""
    for line in output.splitlines():
        if "error:" in line.lower():
            first_error = line.strip()
            break

    if source_text is not None:
        block = _fromExternal_block_lines(source_text)
        if block:
            err_lines = {int(m.group(1))
                         for m in _LEAN_ERROR_LINE_RE.finditer(output)}
            if err_lines & block:
                return ("translation_fail",
                        first_error or "fromExternal expansion failed")

    if any(h in low for h in _TRANSLATION_HINTS):
        return "translation_fail", first_error or "GeoIR translation failed"
    if any(h in low for h in _PROOF_HINTS):
        return "proof_fail", first_error or "proof did not close"
    if any(h in low for h in _TYPE_HINTS):
        return "type_fail", first_error or "statement ill-typed"
    return "error", first_error or "lean exited non-zero"


# --------------------------------------------------------------------------
# Running Lean
# --------------------------------------------------------------------------


def lake_build(targets: list[str] | None = None, *, root: Path | None = None,
                timeout: int = 3600) -> CheckResult:
    """Build the project libraries (assumes Mathlib is already cached)."""
    root = root or project_root()
    cmd = ["lake", "build"] + (targets or [])
    start = time.time()
    try:
        proc = subprocess.run(cmd, cwd=root, capture_output=True, text=True,
                              timeout=timeout)
        timed_out = False
    except subprocess.TimeoutExpired as e:
        return CheckResult("lake build", str(cmd), "timeout",
                           time.time() - start, "lake build timed out",
                           (e.stdout or "") + (e.stderr or ""))
    out = (proc.stdout or "") + (proc.stderr or "")
    status = "solved" if proc.returncode == 0 else "error"
    return CheckResult("lake build", " ".join(cmd), status,
                       time.time() - start,
                       "build ok" if status == "solved" else "build failed",
                       out)


def check_file(lean_file: str | Path, problem_id: str = "", *,
               root: Path | None = None, timeout: int = 300,
               isolated: bool = False) -> CheckResult:
    """Check one generated `.lean` file with `lake env lean`."""
    root = root or project_root()
    lean_file = Path(lean_file)
    problem_id = problem_id or lean_file.stem
    try:
        source_text = lean_file.read_text(encoding="utf-8")
    except OSError:
        source_text = None
    start = time.time()
    try:
        if isolated:
            from lean_sandbox import check_source
            if source_text is None:
                return CheckResult(problem_id, str(lean_file), "error", 0.0, "cannot read Lean source")
            proc = check_source(root, source_text, timeout)
        else:
            proc = subprocess.run(
                ["lake", "env", "lean", str(lean_file.resolve())],
                cwd=root, capture_output=True, text=True, timeout=timeout)
        out = (proc.stdout or "") + (proc.stderr or "")
        status, msg = classify(proc.returncode, out, timed_out=False,
                               source_text=source_text)
    except subprocess.TimeoutExpired as e:
        # On a killed-by-timeout process the partial stdout/stderr may come back
        # as undecoded bytes even with text=True, so decode defensively before
        # concatenating (a raw bytes+str concat raises TypeError and crashes the
        # whole batch — and the report never gets written).
        def _as_text(v):
            if v is None:
                return ""
            return v.decode("utf-8", "replace") if isinstance(v, bytes) else v
        out = _as_text(e.stdout) + _as_text(e.stderr)
        status, msg = classify(-1, out, timed_out=True,
                               source_text=source_text)
    except FileNotFoundError:
        return CheckResult(problem_id, str(lean_file), "error", 0.0,
                           "`lake` not found on PATH", "")
    return CheckResult(problem_id, str(lean_file), status,
                       time.time() - start, msg, out)


def run_files(files: list[tuple[str, str]], *, root: Path | None = None,
              workers: int = 4, timeout: int = 300,
              on_result=None) -> list[CheckResult]:
    """Check many `(problem_id, lean_file)` pairs in parallel."""
    root = root or project_root()
    results: list[CheckResult] = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = {
            pool.submit(check_file, path, pid, root=root, timeout=timeout): pid
            for pid, path in files
        }
        for fut in futs:
            res = fut.result()
            results.append(res)
            if on_result:
                on_result(res)
    results.sort(key=lambda r: r.problem_id)
    return results


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------


@dataclass
class EvalReport:
    total: int
    counts: dict = field(default_factory=dict)
    results: list = field(default_factory=list)

    @property
    def solve_rate(self) -> float:
        return self.counts.get("solved", 0) / self.total if self.total else 0.0

    @property
    def formalize_rate(self) -> float:
        """Fraction whose statement at least type-checked (not transl/error)."""
        good = self.total - self.counts.get("translation_fail", 0) \
            - self.counts.get("error", 0)
        return good / self.total if self.total else 0.0


def summarize(results: list[CheckResult]) -> EvalReport:
    counts = {s: 0 for s in STATUSES}
    for r in results:
        counts[r.status] = counts.get(r.status, 0) + 1
    return EvalReport(len(results), counts, results)


def write_report(report: EvalReport, path: str | Path) -> Path:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "total": report.total,
        "counts": report.counts,
        "solve_rate": round(report.solve_rate, 4),
        "formalize_rate": round(report.formalize_rate, 4),
        "results": [r.to_dict() for r in report.results],
    }
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return path
