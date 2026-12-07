"""
Certificate proving for the polynomial-equality fragment of GeoIR.

The failure analysis of the prove runs is unambiguous: the dominant stuck goals
are *nonlinear polynomial* equalities — squared distances, dot products,
collinearity determinants — that `nlinarith` / `linarith` cannot close even when
invoked, because they are handed no product hints.  But an equality that follows
from polynomial hypotheses has a deterministic, search-free proof in Lean:

    linear_combination  c₁ * h₁ + c₂ * h₂ + …

where the cofactors `cᵢ` are exactly the multipliers expressing the goal as a
combination of the hypotheses.  Those cofactors are a CAS computation: build the
coordinate polynomials with `GeoCert.model`, then divide the goal by the
hypothesis polynomials (`sympy.reduced`) — a zero remainder *is* the certificate.

This module turns a GeoIR program into such a proof when one exists, with no
LLM in the loop.  It complements (does not replace) the GeoProver cascade: feed
it the residual that whole-theorem `grind` could not close.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

import sympy

from GeoIR.IR.parser import (
    App,
    Binop,
    Group,
    Program,
    Unary,
    iter_nodes,
    parse,
)

from .model import _Evaluator, zero_polys

# GeoIR forms that introduce `Real.sqrt`, `|·|`, or division — to Lean's `ring`
# these are opaque atoms, so a goal mentioning them is outside the polynomial
# fragment.  We must reject at the *AST* level: `sympy` silently collapses e.g.
# `dist A B * dist A B` (= √s·√s) to the polynomial `s`, hiding the radical from
# a check on the simplified expression.
_IRRATIONAL_HEADS = {
    "dist", "sqrt", "cos_angle", "sin_angle", "cos_sum", "sin_sum",
    "sqdist_line", "area",
}


def _has_irrational(node) -> bool:
    for n in iter_nodes(node):
        if isinstance(n, App) and n.head in _IRRATIONAL_HEADS:
            return True
        if isinstance(n, Binop) and n.op == "/":
            return True
        if isinstance(n, Unary) and n.op == "abs":   # |·| is opaque to `ring`
            return True
    return False

_BY_RE = re.compile(r":=[ \t]*by\b")


@dataclass
class Certificate:
    proved: bool
    tactic: str                 # the closing tactic (`ring` / `linear_combination …`)
    reason: str = ""            # why no certificate, when `proved` is False
    lean_file: str = ""         # full proof file, when `proved` is True


# ==========================================================================
# sympy → Lean rendering
# ==========================================================================


def _to_lean(expr: sympy.Expr) -> str:
    """Render a cofactor polynomial in Lean syntax: `A_x` → `A.x`, `**` → `^`."""
    s = sympy.printing.sstr(sympy.nsimplify(expr, rational=True)
                            if expr.free_symbols == set() else expr)
    s = s.replace("**", "^")
    s = s.replace("sqrt(", "Real.sqrt (")
    s = re.sub(r"([A-Za-z][A-Za-z0-9]*)_x\b", r"\1.x", s)
    s = re.sub(r"([A-Za-z][A-Za-z0-9]*)_y\b", r"\1.y", s)
    return s


# ==========================================================================
# The certificate search
# ==========================================================================


def _goal_target(ev: _Evaluator, goal):
    """`(pre_tactics, [goal_poly])`: unwrap groups, pick the left disjunct of a
    `realGoal ∨ degeneracy`, and read off the goal's single `= 0` polynomial."""
    pre: list[str] = []
    node = goal
    while isinstance(node, Group):
        node = node.inner
    if isinstance(node, Binop) and node.op == "or":
        pre.append("  left")
        node = node.left
        while isinstance(node, Group):
            node = node.inner
    if _has_irrational(node):
        return pre, []                   # outside the polynomial fragment
    return pre, zero_polys(ev, node)


def _hyp_terms(ev: _Evaluator, prog: Program):
    """Each usable hypothesis as `(poly, lean_ref)` — its `= 0` polynomial and
    the Lean term that proves it (`h3`, or `h3.1`/`h3.2` for a conjunction)."""
    terms: list[tuple[sympy.Expr, str]] = []
    for i, h in enumerate(prog.hypotheses, 1):
        polys = zero_polys(ev, h)
        if len(polys) == 1:
            terms.append((polys[0], f"h{i}"))
        elif len(polys) == 2:        # e.g. parallelogram = two parallels
            terms.append((polys[0], f"h{i}.1"))
            terms.append((polys[1], f"h{i}.2"))
        # hypotheses with no (or >2) equational content are simply unusable here
    return terms


def _poly_safe(expr: sympy.Expr) -> bool:
    """True iff `expr` is a genuine polynomial in the coordinates: no radicals
    (`Real.sqrt` is an opaque atom to Lean's `ring`, which would reject a
    certificate sympy happily builds in a field-with-radicals) and no
    variable in a denominator (those need `field_simp`, not `ring`)."""
    expr = sympy.sympify(expr)
    for p in expr.atoms(sympy.Pow):
        if p.exp.is_Number and not p.exp.is_Integer:
            return False
    _num, den = sympy.fraction(sympy.together(expr))
    return not den.free_symbols


# Largest total degree of cofactor polynomials searched by the undetermined-
# coefficient fallback.  Geometry hypotheses/goals are degree ≤ 2, so a
# combination almost always has low-degree cofactors; 2 covers every certificate
# seen in practice while keeping the linear system small.
_COFACTOR_MAX_DEG = 2


def _monomials_upto(gens: list[sympy.Symbol], deg: int) -> list[sympy.Expr]:
    """Every monomial in `gens` of total degree ≤ `deg` (including the constant
    `1`), the basis for a degree-bounded cofactor ansatz."""
    from itertools import combinations_with_replacement
    monos: list[sympy.Expr] = [sympy.Integer(1)]
    for d in range(1, deg + 1):
        for combo in combinations_with_replacement(gens, d):
            m = sympy.Integer(1)
            for g in combo:
                m *= g
            monos.append(m)
    return monos


def _combination_cofactors(q: sympy.Expr, p_list: list[sympy.Expr],
                           gens: list[sympy.Symbol]) -> list[sympy.Expr] | None:
    """Cofactors `[Q₁, …]` with `q = Σ Qⱼ·pⱼ`, or `None` if `q` is not in the
    ideal `⟨p₁, …⟩` (within the searched cofactor-degree bound).

    Two strategies, cheapest first:

    1. `sympy.reduced` divides `q` by the *list* `p_list`.  When a leading term
       of some `pⱼ` divides `q`'s, this finds the cofactors directly — but it
       reduces by the raw list, **not** a Gröbner basis, so it misses
       combinations whose leading terms cancel (e.g. `q = −h₁ + h₂` where both
       `hⱼ` share a leading monomial absent from `q`).
    2. Degree-bounded undetermined coefficients: posit each `Qⱼ` as a generic
       polynomial of total degree ≤ `_COFACTOR_MAX_DEG` and solve the linear
       system `q − Σ Qⱼ·pⱼ ≡ 0`.  This is a genuine ideal-membership test at
       that degree and recovers the (constant or low-degree) cofactors the
       direct division drops.

    Soundness does not rest on this being exact: the emitted `linear_combination`
    is `ring`-checked by Lean, so a spurious cofactor set simply fails the proof.
    """
    for order in ("grevlex", "lex"):
        try:
            quotients, remainder = sympy.reduced(q, p_list, *gens, order=order)
        except Exception:
            continue
        if sympy.expand(remainder) == 0:
            return [sympy.expand(c) for c in quotients]

    # Fast membership gate: reduce `q` modulo the Gröbner basis of the ideal.
    # A non-zero remainder means `q ∉ ⟨p₁, …⟩` at any cofactor degree, so we bail
    # before the (much costlier) undetermined-coefficient sweep wastes time on a
    # combination that cannot exist.
    try:
        gb = sympy.groebner(p_list, *gens, order="grevlex")
        if sympy.expand(gb.reduce(q)[1]) != 0:
            return None
    except Exception:
        pass

    for deg in range(0, _COFACTOR_MAX_DEG + 1):
        monos = _monomials_upto(gens, deg)
        a_syms: list[sympy.Symbol] = []
        cofactors: list[sympy.Expr] = []
        for j in range(len(p_list)):
            syms = [sympy.Dummy(f"a{j}_{i}") for i in range(len(monos))]
            a_syms.extend(syms)
            cofactors.append(sum((s * m for s, m in zip(syms, monos)),
                                 sympy.Integer(0)))
        eq = sympy.expand(q - sum((c * p for c, p in zip(cofactors, p_list)),
                                  sympy.Integer(0)))
        try:
            sol = sympy.solve_undetermined_coeffs(eq, a_syms, *gens, dict=True)
        except Exception:
            sol = None
        if not sol:
            continue
        s0 = sol[0]
        out: list[sympy.Expr] = []
        for cof in cofactors:
            val = cof.subs(s0)
            # Unconstrained ansatz coefficients are free — pin them to 0.
            val = val.subs({d: 0 for d in val.free_symbols & set(a_syms)})
            out.append(sympy.expand(val))
        return out
    return None


def find_certificate(prog: Program) -> tuple[list[str], str] | None:
    """`(pre_tactics, closing_tactic)` proving the goal, or `None` if the goal
    is outside the polynomial-equality fragment or no certificate is found."""
    ev = _Evaluator(prog)
    pre, goal_polys = _goal_target(ev, prog.goal)
    if len(goal_polys) != 1:
        return None                      # not a single equality goal
    q = sympy.expand(goal_polys[0])
    if not _poly_safe(q):
        return None                      # radical / symbolic denominator in goal

    if q == 0:
        return pre, "ring"               # a pure ring identity, no hypotheses

    terms = [t for t in _hyp_terms(ev, prog) if _poly_safe(t[0])]
    p_list = [t[0] for t in terms]
    refs = [t[1] for t in terms]
    if not p_list:
        return None                      # nothing to combine, and q ≠ 0

    gens = sorted(
        set().union(q.free_symbols, *[p.free_symbols for p in p_list]),
        key=str)

    cofactors = _combination_cofactors(q, p_list, gens)
    if cofactors is None:
        return None
    pieces = []
    for c, ref in zip(cofactors, refs):
        if c == 0:
            continue
        pieces.append(f"({_to_lean(c)}) * {ref}")
    if not pieces:
        return pre, "ring"
    return pre, "linear_combination " + " + ".join(pieces)


# ==========================================================================
# Whole-file assembly
# ==========================================================================


def _head_of(prog: Program, problem_id: str) -> str:
    """The theorem signature up to and including `:= by`, via the transpiler."""
    from GeoIR.Transpile import render_plain
    lean = render_plain(problem_id, prog.source).lean_code
    m = _BY_RE.search(lean)
    if m is None:
        raise ValueError("transpiled file has no `:= by`")
    return lean[:m.end()]


def certify(src: str, problem_id: str = "geo_cert") -> Certificate:
    """Compute a certificate proof for `src`, returning the full Lean file."""
    prog = parse(src)
    found = find_certificate(prog)
    if found is None:
        return Certificate(False, "", reason="no certificate in the polynomial-"
                           "equality fragment")
    pre, closing = found

    body: list[str] = []
    if prog.binder_names:
        body.append("  intro " + " ".join(prog.binder_names))
    body.extend(pre)
    # Cofactors are computed over coordinates; this is the raw Mathlib renderer.
    closing = re.sub(r"([A-Za-z][A-Za-z0-9_']*)\.([xy])\b",
                     lambda m: f"({m[1]} {0 if m[2] == 'x' else 1})", closing)
    body.append(f"  (try geo_algebraize) <;> {closing}")

    head = _head_of(prog, problem_id)
    lean_file = head.rstrip() + "\n" + "\n".join(body) + "\n"
    return Certificate(True, closing, lean_file=lean_file)
