"""
Compute the *usable* non-degeneracy conditions of a GeoIR program.

Pipeline:

  1. `model.collect_degeneracies` walks the coordinate model and returns every
     `expr ≠ 0` the constructions / statement silently depend on.
  2. The CAS pass here turns each raw `expr` into its numerator, factors it,
     and classifies it:
       * **trivial**     — a non-zero constant after substituting the
         construction coordinates (the configuration can never make it zero);
         dropped.
       * **always-zero** — identically zero, i.e. the construction is *inherently*
         degenerate; surfaced as a warning, never emitted as a hypothesis.
       * **nontrivial**  — kept, deduplicated by its irreducible-factor set so
         that sign/constant-multiple or repeated occurrences collapse.
  3. Conditions already implied by an existing `assume` (same factor set) are
     dropped as redundant.

The survivors are returned as `Ndg` records and can be spliced back into the
program with `rebuild_program`, ready for the transpiler.
"""

from __future__ import annotations

from dataclasses import dataclass, field

import sympy

from GeoIR.IR.parser import (
    App,
    Binop,
    Construct,
    Decl,
    Group,
    IncircleBind,
    Program,
    parse,
)

from .model import PT, Degeneracy, _Evaluator, collect_degeneracies
from .render import render


@dataclass
class Ndg:
    """A surviving non-degeneracy condition."""

    geoir: str             # term to place after `assume`
    numer: sympy.Expr       # numerator that must be non-zero
    factored: sympy.Expr    # factored form (for the report)
    source: str
    geometric: bool


@dataclass
class ExtractResult:
    conditions: list[Ndg] = field(default_factory=list)
    dropped_trivial: list[Degeneracy] = field(default_factory=list)
    always_zero: list[Degeneracy] = field(default_factory=list)
    redundant: list[Degeneracy] = field(default_factory=list)


# ==========================================================================
# CAS helpers
# ==========================================================================


def _numerator(expr: sympy.Expr) -> sympy.Expr:
    """Numerator of `expr` after putting it over a common denominator.

    `expr ≠ 0` iff its numerator is non-zero (the denominator's own
    non-degeneracy is recorded separately, at its own source site)."""
    num, _den = sympy.fraction(sympy.together(expr))
    return sympy.expand(num)


def _norm_sign(base: sympy.Expr) -> sympy.Expr:
    """Canonical representative of `base` up to overall sign."""
    neg = sympy.expand(-base)
    # Deterministic, sign-stable choice independent of term ordering.
    return base if sympy.srepr(base) <= sympy.srepr(neg) else neg


def _factor_key(numer: sympy.Expr):
    """Dedup key: the set of irreducible factors, ignoring multiplicity,
    constant content, and overall sign."""
    _const, factors = sympy.factor_list(numer)
    return frozenset(sympy.srepr(_norm_sign(b)) for b, _e in factors)


def _classify(numer: sympy.Expr) -> str:
    if numer == 0:
        return "always_zero"
    if not numer.free_symbols:
        return "trivial"          # non-zero constant
    return "nontrivial"


# ==========================================================================
# Redundancy against existing hypotheses
# ==========================================================================


# Predicates that are conjunctions of ≠-conditions: FORMS key -> a function
# of the evaluated point tuples returning the expressions forced non-zero.
_NONCOLLINEAR_HEADS = {"noncollinear", "nondegenerate_of_triangle",
                       "nondegenerate_of_incircle"}
_PT_NEQ_HEADS = {"nondegenerate_of_line", "nondegenerate_of_dist_line"}


def _hyp_nonzero(node, ev: _Evaluator) -> list:
    """The expressions an inequational hypothesis forces to be non-zero
    (empty if `node` is not such a hypothesis)."""
    if isinstance(node, Group):
        return _hyp_nonzero(node.inner, ev)
    if isinstance(node, Binop):
        if node.op == "and":
            return _hyp_nonzero(node.left, ev) + _hyp_nonzero(node.right, ev)
        if node.op == "!=":
            lk, lv = ev._eval(node.left)
            rk, rv = ev._eval(node.right)
            if lk == PT and rk == PT:       # `A != B` (replaces old pt_neq)
                return [ev._sqdist(lv, rv)]
            if lk == PT or rk == PT:
                return []
            return [lv - rv]
        return []
    if isinstance(node, App):
        if node.head in _NONCOLLINEAR_HEADS:
            a, b, c = (ev._pt(x) for x in node.args)
            return [ev._cross(a, b, c)]
        if node.head in _PT_NEQ_HEADS:
            a, b = ev._pt(node.args[0]), ev._pt(node.args[1])
            return [ev._sqdist(a, b)]
        if node.head == "nondegenerate_of_angle":
            a, b, c = (ev._pt(x) for x in node.args)
            return [ev._sqdist(a, b), ev._sqdist(b, c)]
        if node.head == "nondegenerate_of_parallel":
            a, b, c, d = (ev._pt(x) for x in node.args)
            return [ev._sqdist(a, b), ev._sqdist(c, d)]
        if node.head == "nondegenerate_of_right_angle":
            a, b, c = (ev._pt(x) for x in node.args)
            return [ev._sqdist(a, b), ev._sqdist(c, b)]
        if node.head == "nondegenerate_of_parallelogram":
            a, b, c, d = (ev._pt(x) for x in node.args)
            return [ev._sqdist(a, c), ev._sqdist(b, d)]
        if node.head == "nondegenerate_circle":
            return [ev._real(node.args[0])]
    return []


def _existing_keys(prog: Program, ev: _Evaluator) -> set:
    keys: set = set()
    for h in prog.hypotheses:
        try:
            exprs = _hyp_nonzero(h, ev)
        except Exception:
            exprs = []
        for expr in exprs:
            num = _numerator(expr)
            if _classify(num) == "nontrivial":
                keys.add(_factor_key(num))
    return keys


# ==========================================================================
# Top level
# ==========================================================================


def extract(prog: Program) -> ExtractResult:
    """Compute the usable non-degeneracy conditions of `prog`."""
    ev = _Evaluator(prog)
    raw = ev.collect()
    existing = _existing_keys(prog, ev)

    result = ExtractResult()
    seen: set = set()
    for deg in raw:
        numer = _numerator(deg.expr)
        status = _classify(numer)
        if status == "always_zero":
            result.always_zero.append(deg)
            continue
        if status == "trivial":
            result.dropped_trivial.append(deg)
            continue
        key = _factor_key(numer)
        if key in existing:
            result.redundant.append(deg)
            continue
        if key in seen:
            continue
        seen.add(key)
        result.conditions.append(Ndg(
            geoir=deg.geoir,
            numer=numer,
            factored=sympy.factor(numer),
            source=deg.source,
            geometric=deg.geometric,
        ))
    return result


# ==========================================================================
# Program rewriting
# ==========================================================================


def rebuild_program(prog: Program, conditions: list[Ndg]) -> str:
    """Re-emit `prog` as GeoIR with the `conditions` added as trailing
    `assume` clauses (just before `prove`)."""
    lines: list[str] = []
    for s in prog.stmts:
        if isinstance(s, Decl):
            lines.append(f"{s.kind} {s.name} ;")
        elif isinstance(s, Construct):
            lines.append(f"let {s.name} = {render(s.expr)} ;")
        elif isinstance(s, IncircleBind):
            args = " ".join(render(a) for a in s.args)
            lines.append(f"incircle {s.name} of {args} ;")
        else:                              # ('assume', expr)
            lines.append(f"assume {render(s[1])} ;")
    for ndg in conditions:
        # GeoIR has no comment syntax, so the program stays pure; the rationale
        # for each condition lives in the `ExtractResult`, not the source.
        lines.append(f"assume {ndg.geoir} ;")
    lines.append(f"prove {render(prog.goal)}")
    return "\n".join(lines) + "\n"


def extract_from_source(src: str) -> tuple[Program, ExtractResult]:
    prog = parse(src)
    return prog, extract(prog)
