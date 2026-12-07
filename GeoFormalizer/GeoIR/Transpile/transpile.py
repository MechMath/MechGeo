"""
GeoIR -> Lean theorem file (ir-mathlib grammar).
"""

from __future__ import annotations

from dataclasses import dataclass, field

from ..IR import (
    App,
    Binop,
    Construct,
    Decl,
    Group,
    Ident,
    IncircleBind,
    Num,
    PointLit,
    Program,
    Unary,
    lean_defs_for,
    parse,
    used_keywords,
)
from ..IR.mapping import FORMS
from . import template

_ES = "EuclideanSpace ℝ (Fin 2)"
_SPHERE = f"EuclideanGeometry.Sphere ({_ES})"

# GeoIR operator token -> Lean operator (for the plain-Lean rendering).
_LEAN_BINOP = {
    "+": "+", "-": "-", "*": "*", "/": "/",
    "=": "=", "!=": "≠", "<": "<", "<=": "≤",
    ">": ">", ">=": "≥",
    "and": "∧", "or": "∨", "iff": "↔", "->": "→",
}

_STRATEGY_BY_TAG = {
    "inequality": "nlinarith",
}


class TranspileError(Exception):
    pass


@dataclass
class TranspileResult:
    problem_id: str
    backend: str
    strategy: str
    lean_code: str
    program: Program
    dsimp_set: list[str]
    statement: str = ""             # the Lean Prop (plain rendering only)
    warnings: list[str] = field(default_factory=list)


# --------------------------------------------------------------------------
# Plain-Lean rendering: emit Lean expressions straight from the AST.
#
# The benchmark driver, CAS, and judge consume ordinary Lean statements.
# Keep these expressions aligned with the external GeoIR grammar.
# --------------------------------------------------------------------------


def _emit(node) -> str:
    """The Lean form of a GeoIR expression (no outer parentheses added)."""
    if isinstance(node, Ident):
        return node.name
    if isinstance(node, Num):
        return f"({node.value} : ℝ)"
    if isinstance(node, PointLit):
        return f"(!₂[({_emit(node.x)} : ℝ), ({_emit(node.y)} : ℝ)] : {_ES})"
    if isinstance(node, Group):
        return _emit(node.inner)
    if isinstance(node, Unary):
        if node.op == "-":
            return "-" + _arg(node.operand)
        if node.op == "not":
            return "¬ " + _arg(node.operand)
    if isinstance(node, Binop):
        return f"{_arg(node.left)} {_LEAN_BINOP[node.op]} {_arg(node.right)}"
    if isinstance(node, App):
        args = [_arg(a) for a in node.args]
        if node.head == "in_convex_hull":       # variadic
            pts = "{" + ", ".join(args[1:]) + "}"
            return f"{args[0]} ∈ convexHull ℝ ({pts} : Set ({_ES}))"
        return FORMS[node.head].emit.format(*args)
    raise TranspileError(f"cannot emit node: {node!r}")


def _arg(node) -> str:
    """The Lean form of a node placed in an argument / operand slot."""
    if isinstance(node, (Ident, Num, PointLit)):
        return _emit(node)
    if isinstance(node, Group):
        return _arg(node.inner)
    return "(" + _emit(node) + ")"


def _statement_type(prog: Program, *, goal: str | None = None) -> str:
    """The whole theorem type: quantifiers, `let`s and `→`-chained
    hypotheses in statement order, then the goal.

    `goal` overrides the program's own goal with a raw Lean term (used by the
    vacuity probe, which replaces the goal with `False`).
    """
    parts: list[str] = []
    for s in prog.stmts:
        if isinstance(s, Decl):
            ty = {"point": _ES, "real": "ℝ", "circle": _SPHERE}[s.kind]
            parts.append(f"∀ {s.name} : {ty},")
        elif isinstance(s, Construct):
            parts.append(f"let {s.name} := {_emit(s.expr)};")
        elif isinstance(s, IncircleBind):
            a, b, c = (_arg(x) for x in s.args)
            parts.append(
                f"∀ h_{s.name} : AffineIndependent (P := {_ES}) ℝ "
                f"![{a}, {b}, {c}],")
            parts.append(
                f"let {s.name} := Affine.Simplex.insphere (P := {_ES}) "
                f"⟨![{a}, {b}, {c}], h_{s.name}⟩;")
        else:                                   # ('assume', expr)
            # Parenthesize hypotheses whose top-level connective binds no
            # tighter than the chaining `→` (prec 25): a bare `X → Y →` in
            # the chain reassociates as `X → (Y → …)`, and `↔` (prec 20)
            # would swallow the rest of the chain into its right side.
            hyp = s[1]
            while isinstance(hyp, Group):
                hyp = hyp.inner
            term = _emit(hyp)
            if isinstance(hyp, Binop) and hyp.op in ("->", "iff"):
                term = f"({term})"
            parts.append(f"{term} →")
    # Parenthesize the goal: `→` (prec 25) binds *tighter* than `↔`/`∨`
    # (20/30), so an unparenthesized `H₁ → … → (X ↔ Y)` goal would
    # reassociate and swallow the hypothesis chain into the iff's left side.
    goal_term = goal if goal is not None else _emit(prog.goal)
    parts.append(f"({goal_term})" if parts else goal_term)
    return "\n    ".join(parts)


# --------------------------------------------------------------------------
# Entry point.
# --------------------------------------------------------------------------


def choose_strategy(tags: list[str] | None) -> str:
    for tag in tags or []:
        if tag in _STRATEGY_BY_TAG:
            return _STRATEGY_BY_TAG[tag]
    return "grind"


def transpile(problem_id: str, src: str, *,
              strategy: str | None = None, tags: list[str] | None = None,
              ring_steps: int = 100_000, prove: bool = False,
              simp_grind: bool = False, tolerant: bool = False) -> TranspileResult:
    """Translate a GeoIR string into a Lean proof file.

    The statement is the IR itself, `fromExternal GeoIR "..."`, so the
    generated theorem stays in IR form end-to-end (the only supported
    rendering; see :func:`render_plain` for the probe-facing plain form).

    `prove` selects what goes in the `by` block. The default (`False`) emits
    a `sorry` stub: GeoFormalizer's job is the *statement*, and tactic choice
    is a proving-stage concern (DESIGN.md §2). Set `prove=True` to attempt the
    proof with the tactic heuristic (`grind`/`nlinarith`/`positivity`), which
    is what makes `solve_rate` meaningful.
    """
    prog = parse(src)   # raises GeoIRSyntaxError on malformed input

    strat = (strategy or choose_strategy(tags)) if prove else "sorry"
    dsimp_set = lean_defs_for(used_keywords(prog))
    warnings: list[str] = []

    oneline = " ".join(src.split())
    lean_code = template.irlean_file(
        problem_id, oneline, prog.binder_names, dsimp_set,
        strat, ring_steps, simp_grind, tolerant)
    return TranspileResult(problem_id, "irlean", strat, lean_code, prog,
                           dsimp_set, warnings=warnings)


def render_plain(problem_id: str, src: str) -> TranspileResult:
    """Render a GeoIR program as a plain-Lean, statement-only theorem
    (`sorry` proof) in raw Mathlib vocabulary over
    ``EuclideanSpace ℝ (Fin 2)``.

    The benchmark formalizer, faithfulness judge, and CAS use this rendering.
    :func:`transpile` emits the corresponding external GeoIR form.
    """
    prog = parse(src)
    statement = _statement_type(prog)
    lean_code = template.plain_file(
        problem_id, statement, prog.binder_names, "sorry", 0)
    return TranspileResult(problem_id, "plain", "sorry", lean_code, prog,
                           [], statement=statement)


def transpile_vacuity(problem_id: str, src: str, *, strategy: str = "grind",
                      ring_steps: int = 100_000,
                      simp_grind: bool = True) -> TranspileResult | None:
    """Emit a Lean file that tries to prove the problem's hypotheses are
    contradictory, i.e. ``binders ; h₁ → … → hₘ → False``.

    If Lean *closes* this goal, the premises are unsatisfiable, so the
    original theorem is **vacuously true** — it type-checks but encodes no
    real geometric content and must not count as a faithful formalization.
    Returns ``None`` for a program with no hypotheses (nothing to falsify).

    Uses the plain-Lean (raw Mathlib) rendering, algebraized with the
    `geo_algebraize` macro (GeoTheorem/Euclidean.lean).
    """
    prog = parse(src)
    if not prog.hypotheses:
        return None
    statement = _statement_type(prog, goal="False")
    probe_id = f"{problem_id}_vac"
    lean_code = template.plain_file(
        probe_id, statement, prog.binder_names, strategy, ring_steps,
        simp_grind, tolerant=True)
    return TranspileResult(probe_id, "plain", strategy, lean_code, prog,
                           [], statement=statement)


def transpile_triviality(problem_id: str,
                         src: str) -> TranspileResult | None:
    """Emit a Lean file that tries to close the problem's *own* goal with a
    purely propositional tactic (``intro …; tauto``, no def unfolding).

    If Lean closes it, the conclusion follows from the premises by boolean
    reasoning + ``assumption`` alone — the classic false success where the
    formalizer writes the goal as ``realGoal ∨ degenerate`` (or as a bare
    conclusion) and one disjunct is *literally* one of the hypotheses. Such a
    "proof" carries no geometric content and must not count as genuine.

    The predicates stay folded so a disjunct that equals a hypothesis matches
    syntactically. Returns ``None`` when there are no hypotheses.
    """
    prog = parse(src)
    if not prog.hypotheses:
        return None
    statement = _statement_type(prog)            # original goal, unchanged
    probe_id = f"{problem_id}_triv"
    lean_code = template.plain_file(
        probe_id, statement, prog.binder_names, "tauto", 0,
        simp_grind=False, tolerant=False)
    return TranspileResult(probe_id, "plain", "tauto", lean_code, prog, [],
                           statement=statement)
