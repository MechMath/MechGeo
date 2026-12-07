"""
Static validator for GeoIR (ir-mathlib grammar).

A *pre-check* in front of Lean elaboration: catches undeclared / reserved /
duplicate names, non-propositional hypotheses and goals, and `let` bindings
of propositions, with LLM-repairable messages. Lean's `fromExternal GeoIR`
elaboration remains the ground truth.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .mapping import FORMS, RESERVED
from .parser import (
    Construct,
    Decl,
    GeoIRSyntaxError,
    Ident,
    IncircleBind,
    Num,
    Program,
    classify,
    iter_nodes,
    parse,
)


@dataclass
class LintResult:
    ok: bool
    errors: list[str] = field(default_factory=list)
    program: Program | None = None

    def __bool__(self) -> bool:
        return self.ok


def _refs(expr) -> list[Ident]:
    return [n for n in iter_nodes(expr) if isinstance(n, Ident)]


def lint(src: str) -> LintResult:
    """Validate a GeoIR string; `LintResult.ok` is True when it is clean."""
    try:
        prog = parse(src)
    except GeoIRSyntaxError as e:
        return LintResult(False, [f"syntax error at {e.located(src)}"])

    errors: list[str] = []
    declared: dict[str, str] = {}   # name -> kind ('point'|'real'|'circle'|'let')

    def declare(name: str, kind: str):
        if name in RESERVED:
            errors.append(
                f"name {name!r} is a reserved GeoIR keyword; rename it")
        elif name in declared:
            errors.append(f"name {name!r} is declared more than once")
        else:
            declared[name] = kind

    def check_refs(expr, where: str):
        for ref in _refs(expr):
            if ref.name not in declared:
                errors.append(
                    f"{where} references undeclared name {ref.name!r} "
                    f"(declare it first: point/real/circle/let)")

    # -- statements, in order (a name must precede its uses) ----------------
    hyp_no = 0
    for s in prog.stmts:
        if isinstance(s, Decl):
            declare(s.name, s.kind)
        elif isinstance(s, Construct):
            check_refs(s.expr, f"`let {s.name}`")
            kind = classify(s.expr)
            if kind == "prop":
                errors.append(
                    f"`let {s.name} = …` must bind a point/real/circle "
                    f"value, but the right-hand side is a proposition")
            declared_kind = kind if kind in ("point", "real", "circle") \
                else "let"
            declare(s.name, declared_kind)
        elif isinstance(s, IncircleBind):
            for a in s.args:
                check_refs(a, f"`incircle {s.name} of …`")
            declare(s.name, "circle")
        else:                                   # ('assume', expr)
            hyp_no += 1
            where = f"hypothesis #{hyp_no} (`assume`)"
            check_refs(s[1], where)
            _check_prop(s[1], where, errors)

    # -- goal ---------------------------------------------------------------
    check_refs(prog.goal, "the goal")
    _check_prop(prog.goal, "the goal", errors)

    return LintResult(not errors, errors, prog)


def _check_prop(expr, where: str, errors: list[str]) -> None:
    if isinstance(expr, (Ident, Num)):
        errors.append(f"{where} must be a proposition, not a bare "
                      f"{'number' if isinstance(expr, Num) else 'name'}")
        return
    kind = classify(expr)
    if kind in ("real", "point", "circle"):
        errors.append(f"{where} must be a proposition, but it is a {kind} "
                      f"expression")


def format_errors(result: LintResult) -> str:
    """Render a `LintResult` as a single human / LLM readable block."""
    if result.ok:
        return "GeoIR OK"
    return "GeoIR has errors:\n" + "\n".join(
        f"  - {e}" for e in result.errors)
