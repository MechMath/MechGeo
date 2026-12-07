from __future__ import annotations

import argparse
import copy
import json
import re
import signal
import sys
from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
PYLIBS = ROOT / ".pylibs"
if PYLIBS.exists():
    sys.path.insert(0, str(PYLIBS))
sys.path.insert(0, str(ROOT / "GeoFormalizer"))
sys.path.insert(0, str(ROOT))

import sympy  # noqa: E402

try:  # Optional: used only for generated GeoIR entries.
    from GeoIR.IR import parse as parse_geoir  # noqa: E402
    from GeoCert.model import _Evaluator as GeoIREvaluator  # noqa: E402
except Exception:  # noqa: BLE001
    parse_geoir = None
    GeoIREvaluator = None


_FROM_EXTERNAL = re.compile(r'fromExternal\s+GeoIR\s*"([^"]*)"', re.DOTALL)
_BLOCK_COMMENT = re.compile(r"/-.*?-/", re.DOTALL)
_LINE_COMMENT = re.compile(r"--.*")


@dataclass
class Expr:
    head: str
    args: tuple[Any, ...] = ()
    value: str | int | None = None


@dataclass
class PolySystem:
    source_kind: str
    points: list[str] = field(default_factory=list)
    reals: list[str] = field(default_factory=list)
    assumptions: list[sympy.Expr] = field(default_factory=list)
    goals: list[sympy.Expr] = field(default_factory=list)
    side_conditions: list[sympy.Expr] = field(default_factory=list)
    inequalities: list[sympy.Expr] = field(default_factory=list)
    unsupported: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)
    goal_alternatives: int = 1
    # Set when a goal/assumption is a structured Prop (↔ / ∨ / ∃ / ¬) that was
    # NOT reduced to a plain polynomial (in)equality system, so the verdict must
    # abstain (undetermined) rather than silently compare an empty/partial goal.
    goal_structured: bool = False
    assumption_structured: bool = False

    def canonical(self, *, alignment: str = "name") -> dict[str, list[str]]:
        subs = _canonical_subs(self.points, self.reals, alignment)
        return {
            "assumptions": _canonical_set(self.assumptions, subs),
            "goals": _canonical_set(self.goals, subs),
            "side_conditions": _canonical_set(self.side_conditions, subs),
            "inequalities": _canonical_set(self.inequalities, subs),
        }


class ParseError(Exception):
    pass


class UnsupportedTerm(Exception):
    pass


class AlgebraTimeout(Exception):
    pass


# Three-valued equivalence status. `undetermined` keeps "the algebra engine
# could not decide" (Groebner/radical timeout or error) distinct from
# `not_equivalent` ("proved the systems differ"), so engine limits never
# masquerade as a real mismatch.
EQUIVALENT = "equivalent"
NOT_EQUIVALENT = "not_equivalent"
UNDETERMINED = "undetermined"


ALGEBRA_TIMEOUT_SECONDS = 15


def set_algebra_timeout(seconds: int) -> None:
    global ALGEBRA_TIMEOUT_SECONDS
    ALGEBRA_TIMEOUT_SECONDS = max(1, int(seconds))


@contextmanager
def _algebra_timeout(label: str):
    if not hasattr(signal, "SIGALRM"):
        yield
        return

    def handler(_signum, _frame):
        raise AlgebraTimeout(f"{label} timed out after {ALGEBRA_TIMEOUT_SECONDS}s")

    old_handler = signal.signal(signal.SIGALRM, handler)
    old_timer = signal.setitimer(signal.ITIMER_REAL, ALGEBRA_TIMEOUT_SECONDS)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
        if old_timer[0] > 0:
            signal.setitimer(signal.ITIMER_REAL, old_timer[0], old_timer[1])


def _strip_comments(src: str) -> str:
    src = _BLOCK_COMMENT.sub("", src)
    src = _LINE_COMMENT.sub("", src)
    return src


def lean_ident(problem_id: str) -> str:
    out = re.sub(r"[^A-Za-z0-9_]", "_", problem_id)
    if not out or out[0].isdigit():
        out = "p_" + out
    return out


def _sym(name: str) -> sympy.Symbol:
    return sympy.Symbol(name, real=True)


def _canonical_subs(points: list[str], reals: list[str], alignment: str) -> dict:
    if alignment == "name":
        return {}
    subs: dict[sympy.Symbol, sympy.Symbol] = {}
    for i, p in enumerate(points):
        subs[_sym(f"{p}_x")] = _sym(f"P{i}_x")
        subs[_sym(f"{p}_y")] = _sym(f"P{i}_y")
    for i, r in enumerate(reals):
        subs[_sym(r)] = _sym(f"R{i}")
    return subs


def _normalize_poly(expr: sympy.Expr, subs: dict | None = None) -> sympy.Expr:
    expr = sympy.sympify(expr)
    if subs:
        expr = expr.xreplace(subs)
    num, _den = sympy.fraction(sympy.together(expr))
    expr = sympy.expand(num)
    if expr == 0:
        return sympy.Integer(0)
    try:
        poly = sympy.Poly(expr, *sorted(expr.free_symbols, key=str), domain="QQ")
        _content, prim = poly.primitive()
        expr = prim.as_expr()
    except Exception:
        # Keep radical/transcendental constraints comparable instead of
        # crashing.  They will be visible through the unsupported counts.
        expr = sympy.expand(expr)
    neg = sympy.expand(-expr)
    return expr if sympy.srepr(expr) <= sympy.srepr(neg) else neg


def _canonical_set(polys: list[sympy.Expr], subs: dict | None = None) -> list[str]:
    vals = {_poly_key(_normalize_poly(p, subs)) for p in polys if sympy.expand(p) != 0}
    return sorted(vals)


def _poly_key(expr: sympy.Expr) -> str:
    return sympy.sstr(expr, order="lex")


def _poly_safe(expr: sympy.Expr) -> bool:
    expr = sympy.sympify(expr)
    if expr.atoms(sympy.Function):
        return False
    for p in expr.atoms(sympy.Pow):
        if p.exp.is_Number and not p.exp.is_Integer:
            return False
    num, den = sympy.fraction(sympy.together(expr))
    if den.free_symbols:
        return False
    try:
        sympy.Poly(num, *sorted(num.free_symbols, key=str))
        return True
    except Exception:
        return False


def _mark_non_polynomial(system: PolySystem) -> None:
    for label, polys in (
        ("assumption", system.assumptions),
        ("goal", system.goals),
        ("side_condition", system.side_conditions),
        ("inequality", system.inequalities),
    ):
        for p in polys:
            if not _poly_safe(p):
                system.unsupported.append(
                    f"{label} is outside strict polynomial fragment: "
                    f"{sympy.sstr(p)[:180]}")


def _safe_polys(polys: list[sympy.Expr]) -> list[sympy.Expr]:
    return [
        _normalize_poly(p)
        for p in polys
        if sympy.expand(p) != 0 and _poly_safe(p)
    ]


# ---------------------------------------------------------------------------
# Polynomialization: rewrite radicals / trig / rational denominators into a pure
# polynomial system by introducing shared auxiliary variables, so that
# equivalent-but-differently-written constraints go through the ideal/radical
# engine instead of the exact-string fallback in `_unsafe_poly_keys`.
# ---------------------------------------------------------------------------


def _aux_for_sqrt(base: sympy.Expr, table: dict) -> sympy.Symbol:
    """Auxiliary r with r**2 = base, shared per radicand across a comparison."""
    key = ("sqrt", sympy.srepr(base))
    if key not in table:
        r = sympy.Symbol(f"__aux{len(table)}", real=True)
        table[key] = (r, r ** 2 - base)
    return table[key][0]


def _aux_for_trig(arg: sympy.Expr, table: dict) -> tuple[sympy.Symbol, sympy.Symbol]:
    """Auxiliaries c, s with c**2 + s**2 = 1 for Real.cos/Real.sin of an angle."""
    key = ("trig", sympy.srepr(arg))
    if key not in table:
        i = len(table)
        c = sympy.Symbol(f"__auxc{i}", real=True)
        s = sympy.Symbol(f"__auxs{i}", real=True)
        table[key] = ((c, s), c ** 2 + s ** 2 - 1)
    return table[key][0]


def _polynomialize(expr: sympy.Expr, table: dict) -> sympy.Expr:
    """Rewrite one expression to a polynomial numerator over coords + aux vars.

    - ``base**(p/2)``  -> ``r**p``          with ``r**2 = base``
    - ``Real_cos(t)`` -> c, ``Real_sin(t)`` -> s   with ``c**2 + s**2 = 1``
    - polynomial / rational denominators are cleared (numerator kept; its
      non-vanishing is an implicit side condition).

    ``table`` is shared across every expression compared together, so identical
    radicands / angles unify to the same auxiliary symbol on both sides.
    """
    e = sympy.sympify(expr)
    for _ in range(16):  # fixpoint: nested radicals/trig
        reps: dict = {}
        for pw in e.atoms(sympy.Pow):
            ex = pw.exp
            if getattr(ex, "is_Rational", False) and ex.q == 2:
                r = _aux_for_sqrt(sympy.expand(pw.base), table)
                reps[pw] = r ** ex.p
        for fn in e.atoms(sympy.Function):
            nm = fn.func.__name__
            if nm in ("Real_cos", "Real_sin"):
                c, s = _aux_for_trig(sympy.expand(fn.args[0]), table)
                reps[fn] = c if nm == "Real_cos" else s
        if not reps:
            break
        e = e.xreplace(reps)
    num, _den = sympy.fraction(sympy.together(e))
    return sympy.expand(num)


def _canon_sqrt_linear(g: sympy.Expr, rbase: dict) -> list[sympy.Expr]:
    """Rewrite a generator LINEAR in sqrt-auxiliaries into its squared,
    sign-resolved form, using the REAL model's knowledge that every sqrt
    auxiliary is nonnegative (the complex variety is sign-blind and would
    otherwise call ``dist A B = 2 * dist E K`` different from
    ``dist_sq A B = 4 * dist_sq E K``).

    - ``c1*r1 + c2*r2`` with opposite-sign rationals  -> ``c1^2*B1 - c2^2*B2``
      (a*r1 = b*r2, both sides nonneg, iff a^2*B1 = b^2*B2)
    - ``c1*r1 + c2*r2`` with same-sign rationals      -> ``B1`` and ``B2``
      (a nonneg sum vanishes iff both terms vanish)
    - ``c1*r1 + c0``: solvable iff ``-c0/c1 >= 0``    -> ``B1 - (c0/c1)^2``
    Anything not of these shapes (irrational/variable coefficients, three or
    more sqrt terms, products of sqrt terms) passes through unchanged.
    """
    e = sympy.expand(g)
    rs = sorted((s for s in e.free_symbols if s in rbase), key=str)
    if not rs:
        return [g]
    others = e.free_symbols - set(rs)
    if others:
        return [g]
    try:
        poly = sympy.Poly(e, *rs)
    except Exception:  # noqa: BLE001
        return [g]
    if poly.total_degree() > 1:
        return [g]
    coeffs = [poly.diff(r).as_expr() for r in poly.gens]
    c0 = sympy.expand(e - sum(c * r for c, r in zip(coeffs, poly.gens)))
    if not all(getattr(c, "is_Rational", False) for c in coeffs) \
            or not getattr(c0, "is_Rational", False):
        return [g]
    live = [(c, r) for c, r in zip(coeffs, poly.gens) if c != 0]
    if len(live) == 1 and (c := live[0][0]):
        val = -c0 / c
        if val < 0:
            return [g]          # unsatisfiable over the reals; stay conservative
        return [sympy.expand(rbase[live[0][1]] - val ** 2)]
    if len(live) == 2 and c0 == 0:
        (c1, r1), (c2, r2) = live
        b1, b2 = rbase[r1], rbase[r2]
        if c1 * c2 < 0:
            return [sympy.expand(c1 ** 2 * b1 - c2 ** 2 * b2)]
        return [sympy.expand(b1), sympy.expand(b2)]
    return [g]


def _polynomialize_pair(a: list, b: list) -> tuple[list, list]:
    """Polynomialize two generator lists with a SHARED aux table and append the
    aux defining relations to both, turning radical/trig systems into a
    comparable polynomial system.  Pure-polynomial inputs pass through unchanged
    (empty table -> no auxiliaries added).  Generators that are linear in the
    sqrt auxiliaries are then squared into sign-resolved polynomial form (see
    :func:`_canon_sqrt_linear`), so proportional length relations compare equal
    regardless of squared/unsquared writing."""
    table: dict = {}
    pa = [_polynomialize(p, table) for p in a]
    pb = [_polynomialize(p, table) for p in b]
    rbase = {payload: sympy.expand(payload ** 2 - d)
             for (kind, _), (payload, d) in table.items() if kind == "sqrt"}
    pa = [q for p in pa for q in _canon_sqrt_linear(p, rbase)]
    pb = [q for p in pb for q in _canon_sqrt_linear(p, rbase)]
    defs = [d for (_payload, d) in table.values()]
    return pa + defs, pb + defs


def _slack_encode(side_conditions: list, slack_table: dict) -> list:
    """Encode each side condition ``p != 0`` as a polynomial equality generator
    via the Rabinowitsch trick: a fresh slack ``w`` with ``w*p - 1 = 0`` (``p``
    is invertible iff ``p != 0``).

    Slack symbols are shared per canonical ``p`` through ``slack_table``, so a
    non-degeneracy condition present on BOTH systems yields the same generator
    (does not affect equivalence), while one present on only ONE system yields a
    generator the other ideal (with ``w`` free) cannot contain -> the dropped
    hypothesis is detected as a real difference.

    Caveat: this makes an explicitly-stated side condition that is already
    IMPLIED by the equality assumptions look different from one that is dropped
    (a rare false ``not_equivalent``); non-degeneracy is essentially never
    implied by the equality hypotheses here, and over-flagging a dropped
    hypothesis is the safe direction for a faithfulness check.
    """
    gens = []
    for p in side_conditions:
        pn = _normalize_poly(p)
        key = ("side", _poly_key(pn))
        if key not in slack_table:
            slack_table[key] = sympy.Symbol(f"__w{len(slack_table)}", real=True)
        gens.append(slack_table[key] * pn - 1)
    return gens


def _ideal_is_whole(gens: list[sympy.Expr]) -> bool:
    return any(p.is_number and p != 0 for p in gens)


def _same_ideal(a: list[sympy.Expr], b: list[sympy.Expr]) -> tuple[bool, str]:
    a_unsafe = _unsafe_poly_keys(a)
    b_unsafe = _unsafe_poly_keys(b)
    if a_unsafe != b_unsafe:
        # Radical/transcendental constraints we could not polynomialize: an
        # exact-string difference is a give-up, not a decided difference.
        return UNDETERMINED, (
            "unsafe_exact_mismatch "
            f"gold={len(a_unsafe)} generated={len(b_unsafe)}"
        )
    a = _safe_polys(a)
    b = _safe_polys(b)
    if not a and not b:
        return EQUIVALENT, "ideal_groebner both_empty"
    if not a or not b:
        return NOT_EQUIVALENT, "ideal_groebner one_empty"
    if sorted(_poly_key(p) for p in a) == sorted(_poly_key(p) for p in b):
        return EQUIVALENT, "ideal_exact_set"
    if _ideal_is_whole(a) or _ideal_is_whole(b):
        both = _ideal_is_whole(a) and _ideal_is_whole(b)
        return (EQUIVALENT if both else NOT_EQUIVALENT), "ideal_groebner whole_ring"
    gens = sorted(set().union(*(p.free_symbols for p in a + b)), key=str)
    try:
        with _algebra_timeout("ideal equality"):
            gb_a = sympy.groebner(a, *gens, order="grevlex")
            gb_b = sympy.groebner(b, *gens, order="grevlex")
        a_in_b = all(sympy.expand(gb_b.reduce(p)[1]) == 0 for p in a)
        b_in_a = all(sympy.expand(gb_a.reduce(p)[1]) == 0 for p in b)
        return (EQUIVALENT if (a_in_b and b_in_a) else NOT_EQUIVALENT), "ideal_groebner"
    except Exception as exc:  # noqa: BLE001
        return UNDETERMINED, f"ideal_groebner_error: {exc}"


def _fresh_aux_symbol(polys: list[sympy.Expr]) -> sympy.Symbol:
    used = {str(s) for p in polys for s in p.free_symbols}
    name = "__rad_t"
    while name in used:
        name = "_" + name
    return sympy.Symbol(name)


def _in_radical(poly: sympy.Expr, gens: list[sympy.Expr]) -> tuple[bool | None, str]:
    """Check f in sqrt(<gens>) over an algebraically closed field.

    Uses Rabinowitsch: f is in sqrt(I) iff 1 is in I + <1 - t f>.
    This is not a real-radical test.

    Returns ``True`` (in radical), ``False`` (decided not in radical), or
    ``None`` (undetermined: Groebner timeout/error).
    """
    poly = _normalize_poly(poly)
    gens = _safe_polys(gens)
    if poly == 0:
        return True, "zero"
    if _ideal_is_whole(gens):
        return True, "whole_ring"
    if not gens:
        return False, "empty_ideal"
    t = _fresh_aux_symbol(gens + [poly])
    variables = [t] + sorted(set().union(*(p.free_symbols for p in gens + [poly])), key=str)
    try:
        with _algebra_timeout("radical membership"):
            gb = sympy.groebner(gens + [1 - t * poly], *variables, order="grevlex")
            one_remainder = sympy.expand(gb.reduce(sympy.Integer(1))[1])
        return (one_remainder == 0), "rabinowitsch"
    except Exception as exc:  # noqa: BLE001
        return None, f"rabinowitsch_error: {exc}"


def _same_radical(a: list[sympy.Expr], b: list[sympy.Expr]) -> tuple[str, str]:
    a_unsafe = _unsafe_poly_keys(a)
    b_unsafe = _unsafe_poly_keys(b)
    if a_unsafe != b_unsafe:
        return UNDETERMINED, (
            "unsafe_exact_mismatch "
            f"gold={len(a_unsafe)} generated={len(b_unsafe)}"
        )
    a_safe = _safe_polys(a)
    b_safe = _safe_polys(b)
    if sorted(_poly_key(p) for p in a_safe) == sorted(_poly_key(p) for p in b_safe):
        return EQUIVALENT, "radical_exact_set"
    # A single decided non-membership proves inequality; a membership we could
    # not decide only makes the whole comparison undetermined.
    undecided: str | None = None
    for label, xs, ys in (("gold", a_safe, b_safe), ("generated", b_safe, a_safe)):
        for i, p in enumerate(xs):
            ok, reason = _in_radical(p, ys)
            if ok is False:
                other = "generated" if label == "gold" else "gold"
                return NOT_EQUIVALENT, f"{label}[{i}] not in radical({other}): {reason}"
            if ok is None:
                undecided = f"{label}[{i}] radical membership undetermined: {reason}"
    if undecided is not None:
        return UNDETERMINED, undecided
    return EQUIVALENT, (
        "radical_rabinowitsch over algebraic closure; "
        "real radical not checked"
    )


def _same_variety(a: list[sympy.Expr], b: list[sympy.Expr]) -> tuple[str, str]:
    """One comparison pipeline: ideal equality, then radical equality.

    Inputs are first polynomialized (radicals / trig / rational denominators are
    rewritten to a pure polynomial system via shared auxiliary variables) so that
    equivalent-but-differently-written constraints reach the algebra engine
    instead of the exact-string fallback.

    Radical equality is checked over an algebraic closure using Rabinowitsch
    membership tests. This is not a real-radical test.

    Returns a three-valued status (`equivalent` / `not_equivalent` /
    `undetermined`).  `undetermined` means the algebra engine ran out of budget
    (Groebner/radical timeout) or hit constraints it could not polynomialize —
    it is deliberately NOT collapsed into `not_equivalent`.
    """
    a, b = _polynomialize_pair(a, b)
    ideal_status, ideal_reason = _same_ideal(a, b)
    if ideal_status == EQUIVALENT:
        return EQUIVALENT, f"ideal_equal ({ideal_reason})"
    # Ideals not proven equal (either decided-different or undetermined): the
    # weaker radical test can still certify equality, refute it, or run out.
    radical_status, radical_reason = _same_radical(a, b)
    detail = f"ideal_{ideal_status} ({ideal_reason}); radical_{radical_status} ({radical_reason})"
    if radical_status == EQUIVALENT:
        return EQUIVALENT, detail
    if radical_status == NOT_EQUIVALENT:
        return NOT_EQUIVALENT, detail
    return UNDETERMINED, detail


def _unsafe_poly_keys(polys: list[sympy.Expr]) -> list[str]:
    vals = {
        _poly_key(_normalize_poly(p))
        for p in polys
        if sympy.expand(p) != 0 and not _poly_safe(p)
    }
    return sorted(vals)


# ---------------------------------------------------------------------------
# Lean statement parser
# ---------------------------------------------------------------------------


TOKEN_RE = re.compile(
    r"""
    \s+
  | (?P<ARROW>->|→)
  | (?P<NE>!=|≠)
  | (?P<LE><=|≤)
  | (?P<GE>>=|≥)
  | (?P<AND>∧|/\\)
  | (?P<OR>∨|\\/)
  | (?P<IFF>↔|<->)
  | (?P<NOT>¬|!)
  | (?P<EXISTS>[∃∀])
  | (?P<REAL>ℝ)
  | (?P<NUM>\d+)
  | (?P<ID>[A-Za-z_][A-Za-z0-9_'.]*)
  | (?P<SYM>[:=()+\-*/^<>,])
    """,
    re.VERBOSE,
)


@dataclass
class Token:
    kind: str
    value: str
    pos: int


def tokenize(src: str) -> list[Token]:
    out: list[Token] = []
    i = 0
    while i < len(src):
        m = TOKEN_RE.match(src, i)
        if not m:
            raise ParseError(f"unexpected character {src[i]!r} at {i}")
        i = m.end()
        kind = m.lastgroup
        if kind is None:
            continue
        out.append(Token(kind, m.group(), m.start()))
    out.append(Token("EOF", "", len(src)))
    return out


KNOWN_ARITY = {
    # Point constructors
    "Point.mk": 2,
    "mid": 2,
    "centroid": 3,
    "lerp": 3,
    "section_pt": 4,
    # Scalar functions
    "dist_sq": 2,
    "dist": 2,
    "dist_sq_to_line": 3,
    "cross_area": 3,
    "dot_product": 3,
    "scalarproduct": 3,
    "cos_angle": 3,
    "sin_angle": 3,
    "cos_sum": 6,
    "sin_sum": 6,
    "Real.sqrt": 1,
    "Real.cos": 1,
    "sqrt": 1,
    "max": 2,
    # Propositions
    "collinear": 3,
    "not_collinear": 3,
    "isPerp": 4,
    "isParallel": 4,
    "isParallelogram": 4,
    "lengthEq": 4,
    "equidistFrom": 3,
    "on_circumcircle": 5,
    "pt_neq": 2,
    "is_between": 3,
    "is_incenter": 4,
    "is_incenter_poly": 4,
    "is_tangent_to_incircle": 6,
    "is_tangent_to_incircle_poly": 6,
    "cos_eq_neg_cos_poly": 6,
    "is_convex_quad": 4,
    "is_inside_triangle": 4,
    "is_inside_quad": 5,
    "is_convex_pentagon": 5,
    "is_inside_pentagon": 6,
    "is_convex_hexagon": 6,
}


class ExprParser:
    PRECEDENCE = {
        "implies": 5,
        "iff": 6,
        "or": 10,
        "and": 20,
        "=": 30,
        "!=": 30,
        "<": 30,
        "<=": 30,
        ">": 30,
        ">=": 30,
        "+": 40,
        "-": 40,
        "*": 50,
        "/": 50,
        "^": 60,
    }

    def __init__(self, src: str):
        self.tokens = tokenize(src)
        self.i = 0

    def peek(self) -> Token:
        return self.tokens[self.i]

    def pop(self) -> Token:
        t = self.peek()
        if t.kind != "EOF":
            self.i += 1
        return t

    def parse(self) -> Expr:
        expr = self.expr(0)
        if self.peek().kind != "EOF":
            raise ParseError(f"trailing token {self.peek().value!r}")
        return expr

    def expr(self, min_prec: int) -> Expr:
        left = self.prefix()
        while True:
            op = self._infix_op()
            if op is None:
                break
            prec = self.PRECEDENCE[op]
            if prec < min_prec:
                break
            self.pop()
            rhs_min = prec if op == "^" else prec + 1
            right = self.expr(rhs_min)
            left = Expr("binop", (left, right), op)
        return left

    def prefix(self) -> Expr:
        t = self.peek()
        if t.kind == "SYM" and t.value == "(":
            self.pop()
            inner = self.expr(0)
            if self.peek().value != ")":
                raise ParseError("expected ')'")
            self.pop()
            return inner
        if (t.kind == "SYM" and t.value == "-") or t.kind == "NOT":
            self.pop()
            op = "not" if t.kind == "NOT" else "neg"
            return Expr("unary", (self.expr(65),), op)
        if t.kind == "NUM":
            self.pop()
            return Expr("num", value=int(t.value))
        if t.kind == "EXISTS":
            raise UnsupportedTerm("quantifiers are outside the polynomial-system fragment")
        if t.kind in {"ID", "REAL"}:
            self.pop()
            name = t.value
            if name in KNOWN_ARITY:
                args = tuple(self.expr(70) for _ in range(KNOWN_ARITY[name]))
                return Expr("call", args, name)
            return Expr("var", value=name)
        raise ParseError(f"unexpected token {t.value!r}")

    def _infix_op(self) -> str | None:
        t = self.peek()
        if t.kind == "AND":
            return "and"
        if t.kind == "OR":
            return "or"
        if t.kind == "IFF":
            return "iff"
        if t.kind == "ARROW":
            return "implies"
        if t.kind == "NE":
            return "!="
        if t.kind == "LE":
            return "<="
        if t.kind == "GE":
            return ">="
        if t.kind == "IFF":
            return "iff"
        if t.kind == "ARROW":
            return "implies"
        if t.kind == "SYM" and t.value in {"=", "<", ">", "+", "-", "*", "/", "^"}:
            return t.value
        return None


def _matching_paren(src: str, start: int) -> int:
    depth = 0
    for i in range(start, len(src)):
        if src[i] == "(":
            depth += 1
        elif src[i] == ")":
            depth -= 1
            if depth == 0:
                return i
    raise ParseError("unclosed binder parenthesis")


def _last_top_level_colon(src: str) -> int:
    depth = 0
    last = -1
    for i, ch in enumerate(src):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == ":" and depth == 0:
            last = i
    if last >= 0:
        return last
    raise ParseError("could not find theorem goal ':'")


def _extract_binders(head: str) -> tuple[list[str], list[str], list[str]]:
    m = re.search(r"\b(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_']*", head)
    if not m:
        raise ParseError("expected theorem/lemma header")
    rest = head[m.end():]
    points: list[str] = []
    reals: list[str] = []
    hypotheses: list[str] = []
    i = 0
    while i < len(rest):
        if rest[i].isspace():
            i += 1
            continue
        if rest[i] != "(":
            i += 1
            continue
        j = _matching_paren(rest, i)
        content = rest[i + 1:j].strip()
        i = j + 1
        if ":" not in content:
            continue
        lhs, rhs = content.split(":", 1)
        lhs = lhs.strip()
        rhs = rhs.strip()
        names = [x for x in re.split(r"\s+", lhs) if x]
        if rhs == "Point":
            points.extend(names)
        elif rhs in {"ℝ", "Real"}:
            reals.extend(names)
        else:
            hypotheses.append(rhs)
    return points, reals, hypotheses


def parse_lean_statement(src: str) -> tuple[list[str], list[str], list[str], str]:
    src = _strip_comments(src)
    m = re.search(r"\b(?:theorem|lemma)\b", src)
    if not m:
        raise ParseError("no theorem/lemma found")
    src = src[m.start():]
    src = re.split(r":=\s*by\b", src, maxsplit=1)[0].strip()
    colon = _last_top_level_colon(src)
    head, goal = src[:colon], src[colon + 1:].strip()
    points, reals, hypotheses = _extract_binders(head)
    return points, reals, hypotheses, goal


# ---------------------------------------------------------------------------
# Coordinate model for parsed Lean expressions
# ---------------------------------------------------------------------------


class LeanModel:
    def __init__(self, points: list[str], reals: list[str]):
        self.points = points
        self.reals = reals
        self.env: dict[str, tuple[str, Any]] = {}
        for p in points:
            self.env[p] = ("pt", (_sym(f"{p}_x"), _sym(f"{p}_y")))
        for r in reals:
            self.env[r] = ("real", _sym(r))

    @staticmethod
    def sqdist(a, b):
        return (b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2

    @staticmethod
    def cross(p, a, b):
        return (b[0] - a[0]) * (a[1] - p[1]) - (b[1] - a[1]) * (a[0] - p[0])

    @staticmethod
    def dot(o, a, b):
        return (a[0] - o[0]) * (b[0] - o[0]) + (a[1] - o[1]) * (b[1] - o[1])

    def kind(self, expr: Expr) -> str:
        if expr.head == "var":
            name = str(expr.value)
            if name.endswith(".x") or name.endswith(".y"):
                return "real"
            return self.env.get(name, ("real", None))[0]
        if expr.head == "num":
            return "real"
        if expr.head == "unary":
            return "prop" if expr.value == "not" else "real"
        if expr.head == "binop":
            return "prop" if expr.value in {
                "=", "!=", "<", "<=", ">", ">=", "and", "or", "iff", "implies"
            } else "real"
        if expr.head == "call":
            name = str(expr.value)
            if name in {
                "Point.mk", "mid", "centroid", "lerp", "section_pt",
            }:
                return "pt"
            if name in {
                "collinear", "not_collinear", "isPerp", "isParallel",
                "isParallelogram", "lengthEq", "equidistFrom",
                "on_circumcircle", "pt_neq", "is_between", "is_incenter",
                "is_incenter_poly", "is_tangent_to_incircle",
                "is_tangent_to_incircle_poly", "cos_eq_neg_cos_poly",
                "is_convex_quad", "is_inside_triangle", "is_inside_quad",
                "is_convex_pentagon", "is_inside_pentagon", "is_convex_hexagon",
            }:
                return "prop"
            return "real"
        return "real"

    def real(self, expr: Expr) -> sympy.Expr:
        if expr.head == "num":
            return sympy.Integer(expr.value)
        if expr.head == "var":
            name = str(expr.value)
            if name.endswith(".x"):
                return _sym(f"{name[:-2]}_x")
            if name.endswith(".y"):
                return _sym(f"{name[:-2]}_y")
            kind, val = self.env.get(name, ("real", _sym(name)))
            if kind != "real":
                raise UnsupportedTerm(f"expected scalar, got point {name}")
            return sympy.sympify(val)
        if expr.head == "unary":
            val = self.real(expr.args[0])
            if expr.value == "neg":
                return -val
            raise UnsupportedTerm(f"unsupported unary scalar {expr.value}")
        if expr.head == "binop":
            left = self.real(expr.args[0])
            right = self.real(expr.args[1])
            return {
                "+": left + right,
                "-": left - right,
                "*": left * right,
                "/": left / right,
                "^": left ** right,
            }[str(expr.value)]
        if expr.head == "call":
            name = str(expr.value)
            args = expr.args
            if name == "dist_sq":
                return self.sqdist(self.pt(args[0]), self.pt(args[1]))
            if name == "dist":
                return sympy.sqrt(self.sqdist(self.pt(args[0]), self.pt(args[1])))
            if name == "dist_sq_to_line":
                p, a, b = (self.pt(x) for x in args)
                return self.cross(p, a, b) ** 2 / self.sqdist(a, b)
            if name == "cross_area":
                p, a, b = (self.pt(x) for x in args)
                return self.cross(p, a, b)
            if name in {"dot_product", "scalarproduct"}:
                o, a, b = (self.pt(x) for x in args)
                return self.dot(o, a, b)
            if name == "cos_angle":
                a, b, c = (self.pt(x) for x in args)
                a_sq = self.sqdist(b, c)
                c_sq = self.sqdist(a, b)
                b_sq = self.sqdist(a, c)
                return (a_sq + c_sq - b_sq) / (2 * sympy.sqrt(a_sq) * sympy.sqrt(c_sq))
            if name == "sin_angle":
                a, b, c = (self.pt(x) for x in args)
                a_sq = self.sqdist(b, c)
                c_sq = self.sqdist(a, b)
                cross = (a[0] - b[0]) * (c[1] - b[1]) - (a[1] - b[1]) * (c[0] - b[0])
                return cross / (sympy.sqrt(a_sq) * sympy.sqrt(c_sq))
            if name == "Real.sqrt" or name == "sqrt":
                return sympy.sqrt(self.real(args[0]))
            if name == "Real.cos":
                return sympy.Function("Real_cos")(self.real(args[0]))
            if name == "max":
                raise UnsupportedTerm("max is not a polynomial term")
            raise UnsupportedTerm(f"unsupported scalar function {name}")
        raise UnsupportedTerm(f"unsupported scalar expression {expr.head}")

    def pt(self, expr: Expr) -> tuple[sympy.Expr, sympy.Expr]:
        if expr.head == "var":
            name = str(expr.value)
            kind, val = self.env.get(name, ("unknown", None))
            if kind == "unknown" and re.match(r"^[A-Z][A-Za-z0-9_']*$", name):
                val = (_sym(f"{name}_x"), _sym(f"{name}_y"))
                self.env[name] = ("pt", val)
                if name not in self.points:
                    self.points.append(name)
                return val
            if kind != "pt":
                raise UnsupportedTerm(f"expected point, got {name}")
            return val
        if expr.head == "call":
            name = str(expr.value)
            args = expr.args
            if name == "Point.mk":
                return self.real(args[0]), self.real(args[1])
            if name == "mid":
                a, b = self.pt(args[0]), self.pt(args[1])
                return (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
            if name == "centroid":
                a, b, c = (self.pt(x) for x in args)
                return (a[0] + b[0] + c[0]) / 3, (a[1] + b[1] + c[1]) / 3
            if name == "lerp":
                t = self.real(args[0])
                a, b = self.pt(args[1]), self.pt(args[2])
                return a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])
            if name == "section_pt":
                m, n = self.real(args[0]), self.real(args[1])
                a, b = self.pt(args[2]), self.pt(args[3])
                return (n * a[0] + m * b[0]) / (m + n), (n * a[1] + m * b[1]) / (m + n)
        raise UnsupportedTerm(f"unsupported point expression {expr}")

    def constraints(self, expr: Expr, *, primary_goal: bool = False) -> tuple[list[sympy.Expr], list[sympy.Expr], list[sympy.Expr], list[str], int]:
        eqs: list[sympy.Expr] = []
        sides: list[sympy.Expr] = []
        ineqs: list[sympy.Expr] = []
        unsupported: list[str] = []
        alt_count = 1

        def rec(node: Expr, *, goal: bool = False) -> None:
            nonlocal alt_count
            try:
                if node.head == "binop":
                    op = str(node.value)
                    if op == "and":
                        rec(node.args[0], goal=goal)
                        rec(node.args[1], goal=goal)
                        return
                    if op in {"iff", "implies"}:
                        unsupported.append(f"unsupported logical connective: {op}")
                        return
                    if op == "or":
                        alts = _flatten_or(node)
                        alt_count = max(alt_count, len(alts))
                        unsupported.append("disjunction reduced to its first alternative")
                        # For theorem-goal comparison, use the first disjunct as
                        # the primary proof obligation, mirroring GeoCert's
                        # certificate target. Record the alternative count.
                        rec(alts[0] if goal or primary_goal else alts[0], goal=goal)
                        return
                    if op == "=":
                        self._eq(node.args[0], node.args[1], eqs)
                        return
                    if op == "!=":
                        self._eq(node.args[0], node.args[1], sides)
                        return
                    if op in {"<", "<=", ">", ">="}:
                        ineqs.append(self.real(node.args[0]) - self.real(node.args[1]))
                        return
                if node.head == "unary" and node.value == "not":
                    inner = node.args[0]
                    if inner.head == "call" and inner.value == "isParallel":
                        sides.extend(self._parallel(inner.args))
                        return
                    if inner.head == "call" and inner.value == "collinear":
                        sides.extend(self._collinear(inner.args))
                        return
                    unsupported.append(f"unsupported negation: {inner.value}")
                    return
                if node.head == "call":
                    self._call_constraints(node, eqs, sides, ineqs)
                    return
                unsupported.append(f"unsupported proposition: {node.head}:{node.value}")
            except UnsupportedTerm as exc:
                unsupported.append(str(exc))

        rec(expr, goal=primary_goal)
        return eqs, sides, ineqs, unsupported, alt_count

    def _eq(self, left: Expr, right: Expr, out: list[sympy.Expr]) -> None:
        lk, rk = self.kind(left), self.kind(right)
        if lk == "pt" and rk == "pt":
            a, b = self.pt(left), self.pt(right)
            out.extend([a[0] - b[0], a[1] - b[1]])
        else:
            out.append(self.real(left) - self.real(right))

    def _collinear(self, args: tuple[Expr, ...]) -> list[sympy.Expr]:
        a, b, c = (self.pt(x) for x in args)
        return [(b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])]

    def _parallel(self, args: tuple[Expr, ...]) -> list[sympy.Expr]:
        a, b, c, d = (self.pt(x) for x in args)
        return [(b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0])]

    def _perp(self, args: tuple[Expr, ...]) -> list[sympy.Expr]:
        a, b, c, d = (self.pt(x) for x in args)
        return [(b[0] - a[0]) * (d[0] - c[0]) + (b[1] - a[1]) * (d[1] - c[1])]

    def _length_eq(self, args: tuple[Expr, ...]) -> list[sympy.Expr]:
        a, b, c, d = (self.pt(x) for x in args)
        return [self.sqdist(a, b) - self.sqdist(c, d)]

    def _call_constraints(self, node: Expr, eqs: list[sympy.Expr], sides: list[sympy.Expr], ineqs: list[sympy.Expr]) -> None:
        name = str(node.value)
        args = node.args
        if name == "collinear":
            eqs.extend(self._collinear(args))
        elif name == "not_collinear":
            sides.extend(self._collinear(args))
        elif name == "isParallel":
            eqs.extend(self._parallel(args))
        elif name == "isPerp":
            eqs.extend(self._perp(args))
        elif name == "isParallelogram":
            a, b, c, d = args
            eqs.extend(self._parallel((a, b, c, d)))
            eqs.extend(self._parallel((a, d, b, c)))
        elif name == "lengthEq":
            eqs.extend(self._length_eq(args))
        elif name == "equidistFrom":
            o, a, b = args
            eqs.extend(self._length_eq((o, a, o, b)))
        elif name == "on_circumcircle":
            p, a, b, c, o = args
            eqs.extend(self._length_eq((o, p, o, a)))
            eqs.extend(self._length_eq((o, a, o, b)))
            eqs.extend(self._length_eq((o, b, o, c)))
        elif name == "pt_neq":
            a, b = (self.pt(x) for x in args)
            sides.append(self.sqdist(a, b))
        elif name == "is_between":
            b, a, c = args
            eqs.extend(self._collinear((a, b, c)))
            ineqs.append(self.dot(self.pt(b), self.pt(a), self.pt(c)))
        elif name in {"is_incenter", "is_incenter_poly"}:
            i, a, b, c = args
            if name == "is_incenter":
                self._eq(Expr("call", (i, a, b), "dist_sq_to_line"),
                         Expr("call", (i, b, c), "dist_sq_to_line"), eqs)
                self._eq(Expr("call", (i, b, c), "dist_sq_to_line"),
                         Expr("call", (i, c, a), "dist_sq_to_line"), eqs)
            else:
                eqs.append(self.cross(self.pt(i), self.pt(a), self.pt(b)) ** 2 * self.sqdist(self.pt(b), self.pt(c))
                           - self.cross(self.pt(i), self.pt(b), self.pt(c)) ** 2 * self.sqdist(self.pt(a), self.pt(b)))
                eqs.append(self.cross(self.pt(i), self.pt(b), self.pt(c)) ** 2 * self.sqdist(self.pt(c), self.pt(a))
                           - self.cross(self.pt(i), self.pt(c), self.pt(a)) ** 2 * self.sqdist(self.pt(b), self.pt(c)))
        elif name in {"is_tangent_to_incircle", "is_tangent_to_incircle_poly"}:
            x, xp, a, b, _c, i = args
            if name == "is_tangent_to_incircle":
                self._eq(Expr("call", (i, x, xp), "dist_sq_to_line"),
                         Expr("call", (i, a, b), "dist_sq_to_line"), eqs)
            else:
                eqs.append(self.cross(self.pt(i), self.pt(x), self.pt(xp)) ** 2 * self.sqdist(self.pt(a), self.pt(b))
                           - self.cross(self.pt(i), self.pt(a), self.pt(b)) ** 2 * self.sqdist(self.pt(x), self.pt(xp)))
        elif name == "cos_eq_neg_cos_poly":
            a, b, c, d, e, f = args
            num1 = self.sqdist(self.pt(b), self.pt(c)) + self.sqdist(self.pt(a), self.pt(b)) - self.sqdist(self.pt(a), self.pt(c))
            den1 = 4 * self.sqdist(self.pt(b), self.pt(c)) * self.sqdist(self.pt(a), self.pt(b))
            num2 = self.sqdist(self.pt(e), self.pt(f)) + self.sqdist(self.pt(d), self.pt(e)) - self.sqdist(self.pt(d), self.pt(f))
            den2 = 4 * self.sqdist(self.pt(e), self.pt(f)) * self.sqdist(self.pt(d), self.pt(e))
            eqs.append(num1 ** 2 * den2 - num2 ** 2 * den1)
        elif name in {
            "is_convex_quad", "is_inside_triangle", "is_inside_quad",
            "is_convex_pentagon", "is_inside_pentagon", "is_convex_hexagon",
        }:
            ineqs.append(sympy.Symbol(f"_{name}_ineq", real=True))
        else:
            raise UnsupportedTerm(f"unsupported predicate {name}")


def _flatten_or(expr: Expr) -> list[Expr]:
    if expr.head == "binop" and expr.value == "or":
        return _flatten_or(expr.args[0]) + _flatten_or(expr.args[1])
    return [expr]


def lean_to_system(src: str) -> PolySystem:
    points, reals, hyps, goal = parse_lean_statement(src)
    model = LeanModel(points, reals)
    system = PolySystem(source_kind="lean", points=points, reals=reals)
    for h in hyps:
        if "∃" in h or "∀" in h:
            system.unsupported.append(f"hypothesis `{h}`: quantifier outside polynomial fragment")
            continue
        try:
            expr = ExprParser(h).parse()
        except (ParseError, UnsupportedTerm) as exc:
            system.unsupported.append(f"hypothesis `{h}`: {exc}")
            continue
        eqs, sides, ineqs, unsupported, _alts = model.constraints(expr)
        system.assumptions.extend(eqs)
        system.side_conditions.extend(sides)
        system.inequalities.extend(ineqs)
        system.unsupported.extend([f"hypothesis `{h}`: {u}" for u in unsupported])
    if "∃" in goal or "∀" in goal:
        system.unsupported.append(f"goal `{goal}`: quantifier outside polynomial fragment")
        system.goal_alternatives = 0
    else:
        try:
            expr = ExprParser(goal).parse()
            eqs, sides, ineqs, unsupported, alts = model.constraints(expr, primary_goal=True)
            system.goals.extend(eqs)
            system.side_conditions.extend(sides)
            system.inequalities.extend(ineqs)
            system.unsupported.extend([f"goal `{goal}`: {u}" for u in unsupported])
            system.goal_alternatives = alts
        except (ParseError, UnsupportedTerm) as exc:
            system.unsupported.append(f"goal `{goal}`: {exc}")
            system.goal_alternatives = 0
    _mark_non_polynomial(system)
    return system


def _geoir_eq(ev, left, right, out: list[sympy.Expr]) -> None:
    lk, lv = ev._eval(left)
    rk, rv = ev._eval(right)
    if lk == "pt" and rk == "pt":
        out.extend([lv[0] - rv[0], lv[1] - rv[1]])
    elif "pt" in (lk, rk):
        raise UnsupportedTerm("cannot compare a point with a scalar")
    elif "circle" in (lk, rk):
        raise UnsupportedTerm("circle equality is outside the polynomial fragment")
    elif "prop" in (lk, rk):
        raise UnsupportedTerm("cannot compare propositions as values")
    else:
        out.append(lv - rv)


def _geoir_side_neq(ev, left, right, out: list[sympy.Expr]) -> None:
    lk, lv = ev._eval(left)
    rk, rv = ev._eval(right)
    if lk == "pt" and rk == "pt":
        out.append(ev._sqdist(lv, rv))
    elif "pt" in (lk, rk):
        raise UnsupportedTerm("cannot compare a point with a scalar")
    elif "circle" in (lk, rk):
        raise UnsupportedTerm("circle disequality is outside the polynomial fragment")
    elif "prop" in (lk, rk):
        raise UnsupportedTerm("cannot compare propositions as values")
    else:
        out.append(lv - rv)


def _geoir_collinear(ev, args) -> list[sympy.Expr]:
    a, b, c = (ev._pt(x) for x in args)
    return [(b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])]


def _geoir_parallel(ev, args) -> list[sympy.Expr]:
    a, b, c, d = (ev._pt(x) for x in args)
    return [(b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0])]


def _geoir_perp(ev, args) -> list[sympy.Expr]:
    a, b, c, d = (ev._pt(x) for x in args)
    return [(b[0] - a[0]) * (d[0] - c[0]) + (b[1] - a[1]) * (d[1] - c[1])]


def _geoir_length_eq(ev, args) -> list[sympy.Expr]:
    a, b, c, d = (ev._pt(x) for x in args)
    return [ev._sqdist(a, b) - ev._sqdist(c, d)]


def _geoir_dot(ev, o, a, b) -> sympy.Expr:
    po, pa, pb = ev._pt(o), ev._pt(a), ev._pt(b)
    return (pa[0] - po[0]) * (pb[0] - po[0]) + (pa[1] - po[1]) * (pb[1] - po[1])


def _geoir_pt_neq(ev, a, b, sides: list[sympy.Expr]) -> None:
    """Side condition for `A != B` (positive squared distance)."""
    sides.append(ev._sqdist(ev._pt(a), ev._pt(b)))


def _geoir_concyclic_det(ev, args) -> sympy.Expr:
    """4x4 cocircularity determinant of rows [x^2+y^2, x, y, 1] — the
    polynomial content of Mathlib's centre-free `concyclic A B C D`."""
    pts = [ev._pt(x) for x in args]
    return sympy.Matrix(
        [[p[0] ** 2 + p[1] ** 2, p[0], p[1], 1] for p in pts]).det()


def _geoir_call_constraints(ev, name: str, args, eqs, sides, ineqs) -> None:
    # ir-mathlib keyword set (GeoIR/IR/mapping.py FORMS).  Real-valued forms
    # (dist/sq/sqrt/abs/sin/cos/degree/pi/angle/dot/dist_line/triangle_area/
    # xof/yof) never reach this function: they only occur inside comparisons,
    # which evaluate through `ev._eval` / `ev._real`.
    if name == "collinear":
        eqs.extend(_geoir_collinear(ev, args))
    elif name in {"noncollinear", "nondegenerate_of_triangle",
                  "nondegenerate_of_incircle"}:
        sides.extend(_geoir_collinear(ev, args))
    elif name == "parallel":
        eqs.extend(_geoir_parallel(ev, args))
    elif name == "parallel!":
        a, b, c, d = args
        _geoir_pt_neq(ev, a, b, sides)
        _geoir_pt_neq(ev, c, d, sides)
        eqs.extend(_geoir_parallel(ev, args))
    elif name == "nondegenerate_of_parallel":
        a, b, c, d = args
        _geoir_pt_neq(ev, a, b, sides)
        _geoir_pt_neq(ev, c, d, sides)
    elif name == "perp":
        eqs.extend(_geoir_perp(ev, args))
    elif name == "perp!":
        a, b, c, d = args
        _geoir_pt_neq(ev, a, b, sides)
        _geoir_pt_neq(ev, c, d, sides)
        eqs.extend(_geoir_perp(ev, args))
    elif name == "right_angle":
        a, b, c = args
        eqs.extend(_geoir_perp(ev, (b, a, b, c)))
    elif name == "right_angle!":
        a, b, c = args
        _geoir_pt_neq(ev, a, b, sides)
        _geoir_pt_neq(ev, c, b, sides)
        eqs.extend(_geoir_perp(ev, (b, a, b, c)))
    elif name in {"nondegenerate_of_right_angle", "nondegenerate_of_angle"}:
        # right_angle: A != B and C != B; angle: A != B and B != C — the same
        # two squared distances.
        a, b, c = args
        _geoir_pt_neq(ev, a, b, sides)
        _geoir_pt_neq(ev, b, c, sides)
    elif name == "parallelogram":
        a, b, c, d = args
        eqs.extend(_geoir_parallel(ev, (a, b, c, d)))
        eqs.extend(_geoir_parallel(ev, (a, d, b, c)))
    elif name == "parallelogram!":
        a, b, c, d = args
        _geoir_pt_neq(ev, a, c, sides)
        _geoir_pt_neq(ev, b, d, sides)
        eqs.extend(_geoir_parallel(ev, (a, b, c, d)))
        eqs.extend(_geoir_parallel(ev, (a, d, b, c)))
    elif name == "nondegenerate_of_parallelogram":
        a, b, c, d = args
        _geoir_pt_neq(ev, a, c, sides)
        _geoir_pt_neq(ev, b, d, sides)
    elif name == "are_concyclic_with_center":
        # `are P A B C concyclic_with_center O`:
        # dist P O = dist A O ∧ dist P O = dist B O ∧ dist P O = dist C O.
        p, a, b, c, o = args
        eqs.extend(_geoir_length_eq(ev, (p, o, a, o)))
        eqs.extend(_geoir_length_eq(ev, (p, o, b, o)))
        eqs.extend(_geoir_length_eq(ev, (p, o, c, o)))
    elif name == "concyclic":
        # Centre-free Mathlib Concyclic {A, B, C, D}.
        eqs.append(_geoir_concyclic_det(ev, args))
    elif name in {"is_strictly_between", "is_weakly_between"}:
        # `is X (strictly|weakly)_between A B` (args = [X, A, B]): collinear
        # equality plus the ordering content (A-X)·(B-X) <= 0 as an inequality.
        x, a, b = args
        eqs.extend(_geoir_collinear(ev, (a, x, b)))
        ineqs.append(_geoir_dot(ev, x, a, b))
    elif name == "in_convex_hull":
        # `is X in_convex_hull P1 ... Pn` — order/convexity content is outside
        # the equality fragment; keep an inequality placeholder (validating the
        # point arguments so unknown names still surface).
        for x in args:
            ev._pt(x)
        ineqs.append(sympy.Symbol("_in_convex_hull_ineq", real=True))
    elif name == "convex_quad":
        for x in args:
            ev._pt(x)
        ineqs.append(sympy.Symbol("_convex_quad_ineq", real=True))
    elif name in {"nondegenerate_of_line", "nondegenerate_of_dist_line"}:
        a, b = args
        _geoir_pt_neq(ev, a, b, sides)
    elif name == "nondegenerate_circle":
        sides.append(ev._real(args[0]))
    elif name == "is_tangent":
        raise UnsupportedTerm("is_tangent is outside the polynomial fragment")
    else:
        raise UnsupportedTerm(f"unsupported predicate {name}")


def _geoir_constraints(ev, node, *, primary_goal: bool = False) -> tuple[list[sympy.Expr], list[sympy.Expr], list[sympy.Expr], list[str], int]:
    from GeoIR.IR.parser import App as GApp, Binop as GBinop, Group as GGroup, Unary as GUnary

    eqs: list[sympy.Expr] = []
    sides: list[sympy.Expr] = []
    ineqs: list[sympy.Expr] = []
    unsupported: list[str] = []
    alt_count = 1

    def strip(n):
        while isinstance(n, GGroup):
            n = n.inner
        return n

    def rec(n, *, goal: bool = False) -> None:
        nonlocal alt_count
        n = strip(n)
        try:
            if isinstance(n, GBinop):
                if n.op == "and":
                    rec(n.left, goal=goal)
                    rec(n.right, goal=goal)
                    return
                if n.op in {"iff", "implies"}:
                    unsupported.append(f"unsupported logical connective: {n.op}")
                    return
                if n.op == "or":
                    alts = _geoir_top_or(n)
                    alt_count = max(alt_count, len(alts))
                    unsupported.append("disjunction reduced to its first alternative")
                    rec(alts[0] if goal or primary_goal else alts[0], goal=goal)
                    return
                if n.op == "=":
                    _geoir_eq(ev, n.left, n.right, eqs)
                    return
                if n.op == "!=":
                    _geoir_side_neq(ev, n.left, n.right, sides)
                    return
                if n.op in {"<", "<=", ">", ">="}:
                    ineqs.append(ev._real(n.left) - ev._real(n.right))
                    return
            if isinstance(n, GUnary) and n.op == "not":
                inner = strip(n.operand)
                if isinstance(inner, GApp) and inner.head == "parallel":
                    sides.extend(_geoir_parallel(ev, inner.args))
                    return
                if isinstance(inner, GApp) and inner.head == "collinear":
                    sides.extend(_geoir_collinear(ev, inner.args))
                    return
                if isinstance(inner, GApp) and inner.head == "concyclic":
                    # not (concyclic A B C D): the cocircularity determinant
                    # is non-zero — a side condition.
                    sides.append(_geoir_concyclic_det(ev, inner.args))
                    return
                unsupported.append(f"unsupported negation: {getattr(inner, 'head', type(inner).__name__)}")
                return
            if isinstance(n, GApp):
                _geoir_call_constraints(ev, n.head, n.args, eqs, sides, ineqs)
                return
            unsupported.append(f"unsupported proposition: {type(n).__name__}")
        except (UnsupportedTerm, Exception) as exc:  # noqa: BLE001
            unsupported.append(str(exc))

    rec(node, goal=primary_goal)
    return eqs, sides, ineqs, unsupported, alt_count


def geoir_to_system(src: str) -> PolySystem:
    if parse_geoir is None or GeoIREvaluator is None:
        raise ParseError("GeoIR parser/model is unavailable")
    from GeoIR.IR.parser import IncircleBind as GIncircleBind, Program as GProgram

    prog = parse_geoir(src)
    incircles = [s for s in prog.stmts if isinstance(s, GIncircleBind)]
    try:
        ev = GeoIREvaluator(prog)
    except Exception as exc:  # noqa: BLE001
        if not incircles:
            raise ParseError(f"GeoIR model error: {exc}") from exc
        # The coordinate model may not interpret `incircle S of A B C;` —
        # retry without the binders; hypotheses mentioning S then surface as
        # per-hypothesis unsupported entries instead of a crash.
        stripped = GProgram(
            stmts=[s for s in prog.stmts if not isinstance(s, GIncircleBind)],
            goal=prog.goal, source=prog.source)
        try:
            ev = GeoIREvaluator(stripped)
        except Exception as exc2:  # noqa: BLE001
            raise ParseError(f"GeoIR model error: {exc2}") from exc2
    system = PolySystem(source_kind="geoir", points=list(prog.points), reals=list(prog.reals))
    for s in incircles:
        system.unsupported.append(
            f"incircle binder `{s.name}`: incircle construction is outside "
            f"the polynomial fragment")
    circle_decls = list(getattr(prog, "circles", []) or [])
    if circle_decls:
        # Circle-typed quantifiers carry no polynomial content here (is_tangent
        # and circle equality are unsupported); record them without crashing.
        system.warnings.append(
            "circle declarations not modelled: " + ", ".join(circle_decls))
    for h in prog.hypotheses:
        eqs, sides, ineqs, unsupported, _alts = _geoir_constraints(ev, h)
        system.assumptions.extend(eqs)
        system.side_conditions.extend(sides)
        system.inequalities.extend(ineqs)
        system.unsupported.extend([f"hypothesis: {u}" for u in unsupported])
    goal = prog.goal
    alts = _geoir_top_or(goal)
    system.goal_alternatives = len(alts)
    eqs, sides, ineqs, unsupported, _alts = _geoir_constraints(ev, alts[0] if alts else goal, primary_goal=True)
    system.goals.extend(eqs)
    system.side_conditions.extend(sides)
    system.inequalities.extend(ineqs)
    system.unsupported.extend([f"goal: {u}" for u in unsupported])
    _mark_non_polynomial(system)
    return system


def _geoir_top_or(node) -> list:
    from GeoIR.IR.parser import Binop, Group
    while isinstance(node, Group):
        node = node.inner
    if isinstance(node, Binop) and node.op == "or":
        return _geoir_top_or(node.left) + _geoir_top_or(node.right)
    return [node]


def source_to_system(src: str, kind: str = "auto") -> PolySystem:
    src = src.strip()
    m = _FROM_EXTERNAL.search(src)
    if m:
        return geoir_to_system(" ".join(m.group(1).split()))
    if kind == "geoir" or (kind == "auto" and re.search(r"\bpoint\b.*\bprove\b", src)):
        return geoir_to_system(src)
    return lean_to_system(src)


# ---------------------------------------------------------------------------
# Input loading and comparison
# ---------------------------------------------------------------------------


def load_bench(path: Path) -> list[dict]:
    data = json.loads(path.read_text(encoding="utf-8"))
    rows = data if isinstance(data, list) else data["problems"]
    id_counts = Counter(str(row["id"]) for row in rows)
    seen: Counter[str] = Counter()
    out: list[dict] = []
    for row in rows:
        pid = str(row["id"])
        seen[pid] += 1
        row_key = pid if id_counts[pid] == 1 else f"{pid}#{seen[pid]}"
        out.append({**row, "_row_key": row_key, "_duplicate_index": seen[pid]})
    return out


def load_generated(path: Path, *, key: str = "auto") -> dict[str, dict]:
    def put(out: dict[str, dict], keys: list[str], row: dict) -> None:
        for k in keys:
            if k and k not in out:
                out[k] = row

    if path.is_dir():
        out = {}
        for f in sorted(path.glob("*.lean")):
            text = f.read_text(encoding="utf-8")
            row = {"id": f.stem, "source": text, "source_file": str(f), "kind": "lean"}
            put(out, [f.stem], row)
        return out
    if path.suffix == ".lean":
        text = path.read_text(encoding="utf-8")
        return {path.stem: {"id": path.stem, "source": text, "source_file": str(path), "kind": "lean"}}
    data = json.loads(path.read_text(encoding="utf-8"))
    rows = data.get("results") if isinstance(data, dict) else data
    if isinstance(data, dict) and rows is None:
        rows = data.get("translations") or data.get("selected") or data.get("problems")
    if not isinstance(rows, list):
        raise ValueError(f"cannot find list entries in {path}")
    out = {}
    for row in rows:
        if not isinstance(row, dict):
            continue
        pid = str(row.get("id") or row.get("problem_id") or row.get("name") or "")
        if not pid:
            continue
        source = None
        kind = key
        if key in {"auto", "geoir"} and row.get("geoir"):
            source = row["geoir"]
            kind = "geoir"
        elif key in {"auto", "lean"} and row.get("lean"):
            source = row["lean"]
            kind = "lean"
        elif row.get("formal"):
            source = row["formal"]
            kind = "lean"
        elif row.get("lean_file"):
            lf = Path(row["lean_file"])
            if not lf.is_absolute():
                lf = ROOT / lf
            if lf.exists():
                source = lf.read_text(encoding="utf-8")
                kind = "lean"
        if source is not None:
            stored = {**row, "source": source, "kind": kind}
            source_file = str(row.get("source_file") or "")
            keys = [
                pid,
                lean_ident(pid),
                pid.split("/")[-1],
                source_file,
                Path(source_file).stem if source_file else "",
            ]
            put(out, keys, stored)
    return out


def _lookup_generated(generated: dict[str, dict], bench_id: str,
                      source_file: str | None = None,
                      row_key: str | None = None) -> dict | None:
    keys = [
        row_key or "",
        source_file or "",
        Path(source_file).stem if source_file else "",
        bench_id,
        lean_ident(bench_id),
        bench_id.split("/")[-1],
    ]
    for k in keys:
        if k in generated:
            return generated[k]
    return None


def _system_var_names(sysm: PolySystem) -> set[str]:
    names: set[str] = set()
    for group in (sysm.assumptions, sysm.goals, sysm.side_conditions,
                  sysm.inequalities):
        for p in group:
            try:
                names |= {str(s) for s in sympy.sympify(p).free_symbols}
            except Exception:  # noqa: BLE001
                pass
    return names


def _with_defined_vars_eliminated(sysm: PolySystem,
                                  other_vars: set[str]) -> PolySystem:
    """Canonicalize away explicitly-defined variables the OTHER side lacks.

    An assumption of the form ``c*v + rest = 0`` with ``c`` a nonzero rational
    CONSTANT and ``rest`` free of ``v`` is a pure definition ``v := -rest/c``
    (e.g. the coordinate equations of ``M = mid B C``, or a gauge fix
    ``O.x = 0``). When the other system never mentions ``v`` (it `let`-inlined
    the same construction, or fixed the gauge numerically), substituting the
    definition and dropping the generator makes the two styles extract to the
    SAME system. Only one-side-only variables are eliminated: solving a shared
    equation for a shared variable could pick opposite variables on the two
    sides and manufacture spurious differences (e.g. rewriting B in terms of
    the midpoint M instead of eliminating M).
    """
    out = copy.copy(sysm)
    out.assumptions = list(sysm.assumptions)
    out.goals = list(sysm.goals)
    out.side_conditions = list(sysm.side_conditions)
    out.inequalities = list(sysm.inequalities)
    changed = True
    while changed:
        changed = False
        for i, p in enumerate(out.assumptions):
            p = sympy.expand(sympy.sympify(p))
            for v in sorted(p.free_symbols, key=str):
                if str(v) in other_vars:
                    continue
                try:
                    c = sympy.diff(p, v)
                except Exception:  # noqa: BLE001
                    continue
                if not getattr(c, "is_Rational", False) or c == 0:
                    continue
                rest = sympy.expand(p - c * v)
                if v in rest.free_symbols:
                    continue
                sub = {v: -rest / c}
                out.assumptions = [sympy.expand(q.xreplace(sub))
                                   for j, q in enumerate(out.assumptions) if j != i]
                out.goals = [sympy.expand(q.xreplace(sub)) for q in out.goals]
                out.side_conditions = [sympy.expand(q.xreplace(sub))
                                       for q in out.side_conditions]
                out.inequalities = [sympy.expand(q.xreplace(sub))
                                    for q in out.inequalities]
                changed = True
                break
            if changed:
                break
    out.assumptions = [q for q in out.assumptions if sympy.expand(q) != 0]
    return out


def compare_systems(gold: PolySystem, gen: PolySystem, *, alignment: str) -> dict:
    gold_vars, gen_vars = _system_var_names(gold), _system_var_names(gen)
    gold = _with_defined_vars_eliminated(gold, other_vars=gen_vars)
    gen = _with_defined_vars_eliminated(gen, other_vars=gold_vars)
    g = gold.canonical(alignment=alignment)
    h = gen.canonical(alignment=alignment)
    assumption_match = g["assumptions"] == h["assumptions"]
    goal_match = g["goals"] == h["goals"]
    side_match = g["side_conditions"] == h["side_conditions"]
    # Hypothesis comparison folds non-degeneracy (`p != 0`) into the ideal via
    # shared Rabinowitsch slack variables, so a dropped/added side condition is a
    # real difference instead of being silently ignored by the verdict.
    slack: dict = {}
    gold_hyp = list(gold.assumptions) + _slack_encode(gold.side_conditions, slack)
    gen_hyp = list(gen.assumptions) + _slack_encode(gen.side_conditions, slack)
    assumption_status, assumption_reason = _same_variety(gold_hyp, gen_hyp)
    goal_status, goal_reason = _same_variety(gold.goals, gen.goals)
    # Abstain honestly when a side's goal/assumption is a structured Prop we did
    # not reduce (↔ / ∨ / ∃): never let an empty or partial system read as a
    # match/mismatch.  Radical (√) constraints do NOT trigger this — they are
    # handled by the polynomialization pass.
    if gold.goal_structured or gen.goal_structured:
        goal_status = UNDETERMINED
        goal_reason = "structured goal (↔/∨/∃) not reduced to a polynomial system"
    if gold.assumption_structured or gen.assumption_structured:
        assumption_status = UNDETERMINED
        assumption_reason = "structured assumption (↔/∨/∃) not reduced to a polynomial system"
    # Unparsed terms and signed inequalities are absent from the equality
    # ideals. Non-polynomial expressions retained for radical reduction can
    # still be decided by _same_variety.
    for system in (gold, gen):
        lost_terms = any(" is outside strict polynomial fragment: " not in issue
                         for issue in system.unsupported)
        if lost_terms or system.inequalities or system.goal_alternatives != 1:
            assumption_status = goal_status = UNDETERMINED
            assumption_reason = goal_reason = "comparison omits constraints outside the equality fragment"
            break
    # Overall label: a decided difference dominates; otherwise an undecided
    # component makes the whole verdict undetermined; only all-equivalent matches.
    statuses = (assumption_status, goal_status)
    if NOT_EQUIVALENT in statuses:
        verdict = "mismatch"
    elif UNDETERMINED in statuses:
        verdict = "undetermined"
    else:
        verdict = "match"
    return {
        "verdict": verdict,
        "match": verdict == "match",
        "assumption_status": assumption_status,
        "goal_status": goal_status,
        "assumption_match": bool(assumption_match),
        "goal_match": bool(goal_match),
        "side_condition_match": bool(side_match),
        "assumption_equiv": assumption_status == EQUIVALENT,
        "goal_equiv": goal_status == EQUIVALENT,
        "assumption_equiv_reason": assumption_reason,
        "goal_equiv_reason": goal_reason,
        "counts": {
            "gold_assumptions": len(g["assumptions"]),
            "generated_assumptions": len(h["assumptions"]),
            "gold_goals": len(g["goals"]),
            "generated_goals": len(h["goals"]),
            "gold_side_conditions": len(g["side_conditions"]),
            "generated_side_conditions": len(h["side_conditions"]),
            "gold_unsupported": len(gold.unsupported),
            "generated_unsupported": len(gen.unsupported),
        },
        "diff": {
            "missing_assumptions": sorted(set(g["assumptions"]) - set(h["assumptions"])),
            "extra_assumptions": sorted(set(h["assumptions"]) - set(g["assumptions"])),
            "missing_goals": sorted(set(g["goals"]) - set(h["goals"])),
            "extra_goals": sorted(set(h["goals"]) - set(g["goals"])),
            "missing_side_conditions": sorted(set(g["side_conditions"]) - set(h["side_conditions"])),
            "extra_side_conditions": sorted(set(h["side_conditions"]) - set(g["side_conditions"])),
        },
        "unsupported": {
            "gold": gold.unsupported[:20],
            "generated": gen.unsupported[:20],
        },
        "goal_alternatives": {
            "gold": gold.goal_alternatives,
            "generated": gen.goal_alternatives,
        },
    }


def parse_ids(raw: str | None) -> set[str] | None:
    if not raw:
        return None
    p = Path(raw)
    if p.exists():
        return {line.strip() for line in p.read_text(encoding="utf-8").splitlines()
                if line.strip() and not line.lstrip().startswith("#")}
    return {x.strip() for x in raw.split(",") if x.strip()}


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Compare generated formalizations with reference Lean statements by normalized polynomial systems.")
    parser.add_argument("--bench", type=Path, default=ROOT / "data/lean_proof_bench_v2_selected.json")
    parser.add_argument("--generated", type=Path, default=None,
                        help="translations.json, a .lean file, or a directory of generated .lean files. Omit for gold-vs-gold sanity check.")
    parser.add_argument("--generated-key", choices=["auto", "lean", "geoir"], default="auto")
    parser.add_argument("--ids", default=None,
                        help="comma-separated problem ids, or file with one id per line")
    parser.add_argument("--alignment", choices=["name", "order"], default="name",
                        help="name: compare using original point names; order: alpha-rename by binder order")
    parser.add_argument("--algebra-timeout", type=int, default=ALGEBRA_TIMEOUT_SECONDS,
                        help="seconds per Groebner/radical membership check")
    parser.add_argument("--out", type=Path, default=ROOT / "results/polybench_equiv.json")
    parser.add_argument("--show-diffs", action="store_true",
                        help="keep full polynomial diffs in the output JSON")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    set_algebra_timeout(args.algebra_timeout)
    bench = load_bench(args.bench)
    ids = parse_ids(args.ids)
    generated = None if args.generated is None else load_generated(args.generated, key=args.generated_key)

    results: list[dict] = []
    counts = Counter()
    for item in bench:
        pid = str(item["id"])
        row_key = str(item.get("_row_key") or pid)
        if ids is not None and pid not in ids:
            continue
        row = {
            "row_key": row_key,
            "id": pid,
            "tag": item.get("tag"),
            "source_file": item.get("source_file"),
            "duplicate_index": item.get("_duplicate_index", 1),
        }
        try:
            gold = item.get("formal") or item["lean"]
            gold_sys = source_to_system(gold, "lean")
            gen_entry = (
                {"source": gold, "kind": "lean"}
                if generated is None
                else _lookup_generated(
                    generated, pid, str(item.get("source_file") or ""), row_key)
            )
            if gen_entry is None:
                row.update({"status": "missing_generated", "match": False})
                counts["missing_generated"] += 1
                results.append(row)
                continue
            gen_sys = source_to_system(str(gen_entry["source"]), str(gen_entry.get("kind", args.generated_key)))
            cmp = compare_systems(gold_sys, gen_sys, alignment=args.alignment)
            if not args.show_diffs:
                cmp.pop("diff", None)
            row.update({
                "status": "ok",
                "generated_id": gen_entry.get("id") or gen_entry.get("problem_id") or pid,
                **cmp,
            })
            counts["ok"] += 1
            counts[cmp["verdict"]] += 1  # match / mismatch / undetermined
            if gold_sys.unsupported or gen_sys.unsupported:
                counts["has_unsupported"] += 1
        except Exception as exc:  # noqa: BLE001
            row.update({"status": "error", "match": False, "error": str(exc)})
            counts["error"] += 1
        results.append(row)

    total = len(results)
    summary = {
        "bench": str(args.bench),
        "generated": str(args.generated) if args.generated else "gold-vs-gold",
        "method": "ideal_then_radical",
        "alignment": args.alignment,
        "algebra_timeout": args.algebra_timeout,
        "total": total,
        "counts": dict(sorted(counts.items())),
        "match_rate": counts.get("match", 0) / total if total else 0.0,
        "undetermined_rate": counts.get("undetermined", 0) / total if total else 0.0,
    }
    payload = {"summary": summary, "results": results}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    print(f"[wrote] {args.out}")
    return 0 if counts.get("error", 0) == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
