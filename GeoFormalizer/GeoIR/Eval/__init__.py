"""
Lean evaluation: run generated proof files and classify outcomes.
"""

from .run import (
    STATUSES,
    CheckResult,
    EvalReport,
    check_file,
    classify,
    lake_build,
    project_root,
    run_files,
    summarize,
    write_report,
)
from .lean_reprove import build_lean_proof, run_lean_reprove
from .lean_vacuity import build_lean_probe, run_lean_vacuity
from .vacuity import (
    VAC_STATUSES,
    VacuityReport,
    VacuityResult,
    restrict_to_typechecked,
    run_vacuity,
)
from .audit import (
    AUDIT_VERDICTS,
    AuditReport,
    AuditResult,
    extract_geoir,
    run_audit,
    solved_entries_from_proofs,
)
from .faithfulness import (
    DEFAULT_WEIGHTS,
    FaithfulnessResult,
    calibrate,
    make_inloop_scorer,
    make_judge_fn,
    repair_feedback,
    run_faithfulness,
    score_one,
    struct_score,
    structural_issues,
)

__all__ = [
    "STATUSES", "CheckResult", "EvalReport", "check_file", "classify",
    "lake_build", "project_root", "run_files", "summarize", "write_report",
    "VAC_STATUSES", "VacuityReport", "VacuityResult", "restrict_to_typechecked",
    "run_vacuity", "build_lean_probe", "run_lean_vacuity",
    "build_lean_proof", "run_lean_reprove",
    "AUDIT_VERDICTS", "AuditReport", "AuditResult", "extract_geoir",
    "run_audit", "solved_entries_from_proofs",
    "DEFAULT_WEIGHTS", "FaithfulnessResult", "calibrate", "make_judge_fn",
    "make_inloop_scorer", "repair_feedback", "run_faithfulness", "score_one",
    "struct_score", "structural_issues",
]
