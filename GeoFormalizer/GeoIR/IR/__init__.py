"""GeoIR surface language: keyword tables, parser, and static linter.

The Lean half of the IR lives next to this package as `GeoIR.lean` — the
`external GeoIR` grammar used for the actual GeoIR -> Lean
translation (ir-mathlib: rules elaborate to raw Mathlib over
`EuclideanSpace ℝ (Fin 2)`). This Python half mirrors that grammar (one
`Form` per `==>` rule) so problems can be pre-validated and plain-rendered
without invoking Lean.
"""

from .lint import LintResult, format_errors, lint
from .mapping import BINOPS, FORMS, RESERVED, UNARYOPS, Form, lean_defs_for
from .parser import (
    App,
    Binop,
    Construct,
    Decl,
    GeoIRSyntaxError,
    Group,
    Ident,
    IncircleBind,
    Num,
    PointLit,
    Program,
    Unary,
    classify,
    iter_nodes,
    parse,
    program_exprs,
    used_keywords,
)

__all__ = [
    "App", "Binop", "Construct", "Decl", "Form", "GeoIRSyntaxError",
    "Group", "Ident", "IncircleBind", "LintResult", "Num", "PointLit",
    "Program", "Unary",
    "BINOPS", "FORMS", "RESERVED", "UNARYOPS",
    "classify", "format_errors", "iter_nodes", "lean_defs_for", "lint",
    "parse", "program_exprs", "used_keywords",
]
