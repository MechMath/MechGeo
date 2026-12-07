"""
Coordinate (CAS) model of a GeoIR program (dsl-mathlib grammar).

Every point becomes a pair of `sympy` coordinates, every circle a symbol
triple (centre x, centre y, radius), and every GeoIR scalar form is given its
closed-form expression — exactly the semantics the Lean side elaborates to
over `EuclideanSpace ℝ (Fin 2)`.  Walking the program in this model lets us
*see the denominators and radicands*: the places where the statement (or a
construction) is only well-defined away from a degenerate configuration.
Those are collected as `Degeneracy` records — each carries

  * `expr`     : a `sympy` expression that must be non-zero, and
  * `geoir`   : the GeoIR term rendering the same condition,

so the extractor can both reason about it (factor / dedupe / drop the trivial
ones) and splice it back as an `assume`.

No CAS *simplification* happens here — this module only builds the expressions.
The simplify / factor / dedupe pass lives in `extractor.py`.
"""

from __future__ import annotations

from dataclasses import dataclass

import sympy

from GeoIR.IR.parser import (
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
)

from .render import render

# A value flowing through the evaluator: a point (x, y) pair, a scalar, a
# circle ((cx, cy), r), or a proposition (whose value we never need, only its
# sub-denominators).
PT = "pt"
REAL = "real"
CIRCLE = "circle"
PROP = "prop"


@dataclass
class Degeneracy:
    """A `expr ≠ 0` condition the configuration silently depends on."""

    expr: sympy.Expr        # must be non-zero for the statement to be defined
    geoir: str             # GeoIR term to place after `assume`
    source: str             # human-readable origin (for the report)
    geometric: bool = False  # True for `!=` / noncollinear style renders


class ModelError(Exception):
    """A GeoIR construct the coordinate model cannot interpret."""


class _Evaluator:
    def __init__(self, prog: Program):
        self.prog = prog
        self.env: dict[str, tuple] = {}
        self.degens: list[Degeneracy] = []
        self._build_env()

    # -- environment -------------------------------------------------------
    def _build_env(self) -> None:
        """Walk `prog.stmts` in order (declarations, constructions and
        incircle binders may interleave with assumes)."""
        for s in self.prog.stmts:
            if isinstance(s, Decl):
                if s.kind == "point":
                    self.env[s.name] = (
                        PT,
                        (sympy.Symbol(f"{s.name}_x", real=True),
                         sympy.Symbol(f"{s.name}_y", real=True)),
                    )
                elif s.kind == "real":
                    self.env[s.name] = (REAL,
                                        sympy.Symbol(s.name, real=True))
                else:  # circle quantifier: opaque symbol triple
                    self.env[s.name] = (CIRCLE, self._circle_symbols(s.name))
            elif isinstance(s, Construct):
                self.env[s.name] = self._eval(s.expr)
            elif isinstance(s, IncircleBind):
                # `incircle S of A B C ;` — S is an opaque circle, defined
                # only when ABC is a genuine triangle.
                a, b, c = (self._pt(x) for x in s.args)
                self._add(self._cross(a, b, c),
                          "( noncollinear "
                          + " ".join(render(x) for x in s.args) + " )",
                          f"incircle `{s.name}` needs a genuine triangle",
                          geometric=True)
                self.env[s.name] = (CIRCLE, self._circle_symbols(s.name))
            # ('assume', expr) statements are walked later, in collect().

    @staticmethod
    def _circle_symbols(name: str):
        return ((sympy.Symbol(f"{name}_cx", real=True),
                 sympy.Symbol(f"{name}_cy", real=True)),
                sympy.Symbol(f"{name}_r", real=True))

    # -- public ------------------------------------------------------------
    def collect(self) -> list[Degeneracy]:
        """Walk every hypothesis and the goal, gathering degeneracies.

        Construction degeneracies were already gathered while building the
        environment (e.g. `divide`'s `m + n ≠ 0`).
        """
        for h in self.prog.hypotheses:
            self._eval(h)
        if self.prog.goal is not None:
            self._eval(self.prog.goal)
        return self.degens

    # -- helpers -----------------------------------------------------------
    def _add(self, expr, geoir, source, geometric=False) -> None:
        self.degens.append(Degeneracy(sympy.sympify(expr), geoir, source,
                                      geometric))

    def _pt(self, node) -> tuple:
        kind, val = self._eval(node)
        if kind != PT:
            raise ModelError(f"expected a point, got {kind}: {render(node)}")
        return val

    def _real(self, node):
        kind, val = self._eval(node)
        if kind != REAL:
            raise ModelError(
                f"expected a scalar, got {kind}: {render(node)}")
        return val

    def _circle(self, node) -> tuple:
        kind, val = self._eval(node)
        if kind != CIRCLE:
            raise ModelError(f"expected a circle, got {kind}: {render(node)}")
        return val

    @staticmethod
    def _sqdist(p, q):
        return (q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2

    @staticmethod
    def _cross(p, a, b):
        # cross of vectors (A - P) x (B - P), up to sign conventions used
        # throughout: (B.x-A.x)*(A.y-P.y)-(B.y-A.y)*(A.x-P.x)
        return (b[0] - a[0]) * (a[1] - p[1]) - (b[1] - a[1]) * (a[0] - p[0])

    def _pt_neq(self, na, nb, source):
        """Record the non-degeneracy `na ≠ nb` (positive squared distance)."""
        a, b = self._pt(na), self._pt(nb)
        self._add(self._sqdist(a, b),
                  f"( {render(na)} != {render(nb)} )",
                  source, geometric=True)

    # -- the evaluator -----------------------------------------------------
    def _eval(self, node):
        if isinstance(node, Ident):
            if node.name not in self.env:
                raise ModelError(f"unknown name {node.name!r}")
            return self.env[node.name]
        if isinstance(node, Num):
            return (REAL, sympy.Integer(int(node.value)))
        if isinstance(node, PointLit):
            return (PT, (self._real(node.x), self._real(node.y)))
        if isinstance(node, Group):
            return self._eval(node.inner)
        if isinstance(node, Unary):
            return self._eval_unary(node)
        if isinstance(node, Binop):
            return self._eval_binop(node)
        if isinstance(node, App):
            return self._eval_app(node)
        raise ModelError(f"cannot evaluate {type(node).__name__}")

    def _eval_unary(self, node: Unary):
        if node.op == "not":
            self._eval(node.operand)        # surface nested denominators
            return (PROP, None)
        if node.op == "-":
            return (REAL, -self._real(node.operand))
        raise ModelError(f"unknown unary {node.op!r}")

    _CMP_OPS = {"=", "!=", "<", "<=", ">", ">="}

    def _eval_binop(self, node: Binop):
        if node.op in ("and", "or", "iff"):
            self._eval(node.left)
            self._eval(node.right)
            return (PROP, None)
        lk, _lv = left = self._eval(node.left)
        rk, _rv = right = self._eval(node.right)
        if node.op in self._CMP_OPS:
            # points may be compared with = / != (`A != B` replaces pt_neq);
            # mixing a point with a scalar is a type error.
            if (lk == PT) != (rk == PT) or (lk == CIRCLE) != (rk == CIRCLE):
                raise ModelError(
                    f"comparison between different kinds: {render(node)}")
            return (PROP, None)
        # arithmetic: scalars only
        if lk != REAL or rk != REAL:
            raise ModelError(
                f"arithmetic on a non-scalar operand: {render(node)}")
        lv, rv = left[1], right[1]
        if node.op == "+":
            return (REAL, lv + rv)
        if node.op == "-":
            return (REAL, lv - rv)
        if node.op == "*":
            return (REAL, lv * rv)
        if node.op == "/":
            self._add(rv, f"( {render(node.right)} != 0 )",
                      f"denominator of `{render(node)}`")
            return (REAL, lv / rv)
        raise ModelError(f"unknown binop {node.op!r}")

    # -- keyword forms -----------------------------------------------------
    def _eval_app(self, node: App):
        head, args = node.head, node.args
        fn = _APP_DISPATCH.get(head)
        if fn is None:
            # An unmodelled predicate (collinear, noncollinear, parallel,
            # perp, right_angle, parallelogram, their `!` variants, concyclic,
            # are_concyclic_with_center, is_*_between, in_convex_hull,
            # convex_quad, nondegenerate_of_*, nondegenerate_circle,
            # is_tangent, ...): still walk every argument so a denominator
            # buried inside is not missed, then treat as a prop.
            for a in args:
                self._eval(a)
            return (PROP, None)
        return fn(self, node, args)

    # ---- constructors (return a point) -----------------------------------
    def _c_midpoint(self, node, args):
        a, b = self._pt(args[0]), self._pt(args[1])
        return (PT, ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2))

    def _c_centroid(self, node, args):
        a, b, c = (self._pt(x) for x in args)
        return (PT, ((a[0] + b[0] + c[0]) / 3, (a[1] + b[1] + c[1]) / 3))

    def _c_lerp(self, node, args):
        # lerp t A B = A + t * (B - A)
        t = self._real(args[0])
        a, b = self._pt(args[1]), self._pt(args[2])
        return (PT, (a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])))

    def _c_divide(self, node, args):
        # divide A B m n = the point P on AB with AP : PB = m : n
        a, b = self._pt(args[0]), self._pt(args[1])
        m, n = self._real(args[2]), self._real(args[3])
        self._add(m + n,
                  f"( ( {render(args[2])} + {render(args[3])} ) != 0 )",
                  f"divisor `m + n` of construction `{render(node)}`")
        return (PT, ((n * a[0] + m * b[0]) / (m + n),
                     (n * a[1] + m * b[1]) / (m + n)))

    # ---- circles -----------------------------------------------------------
    def _c_circle(self, node, args):
        # circle O r — the circle with centre O and radius r
        o = self._pt(args[0])
        r = self._real(args[1])
        return (CIRCLE, ((o[0], o[1]), r))

    def _c_center(self, node, args):
        return (PT, self._circle(args[0])[0])

    def _f_radius(self, node, args):
        return (REAL, self._circle(args[0])[1])

    def _p_is_tangent(self, node, args):
        # is_tangent S A B — tangency itself is not modelled; walk the args
        # so nested denominators still surface.
        self._circle(args[0])
        self._pt(args[1])
        self._pt(args[2])
        return (PROP, None)

    # ---- scalar functions (return a real) --------------------------------
    def _f_dist(self, node, args):
        return (REAL, sympy.sqrt(self._sqdist(self._pt(args[0]),
                                              self._pt(args[1]))))

    def _f_triangle_area(self, node, args):
        a, b, c = (self._pt(x) for x in args)
        return (REAL, sympy.Abs(self._cross(a, b, c)) / 2)

    def _f_dot(self, node, args):
        # dot A B C D = (A - B) . (C - D)
        a, b, c, d = (self._pt(x) for x in args)
        return (REAL, (a[0] - b[0]) * (c[0] - d[0])
                + (a[1] - b[1]) * (c[1] - d[1]))

    def _f_xof(self, node, args):
        return (REAL, self._pt(args[0])[0])

    def _f_yof(self, node, args):
        return (REAL, self._pt(args[0])[1])

    def _f_sqrt(self, node, args):
        return (REAL, sympy.sqrt(self._real(args[0])))

    def _f_sq(self, node, args):
        return (REAL, self._real(args[0]) ** 2)

    def _f_abs(self, node, args):
        return (REAL, sympy.Abs(self._real(args[0])))

    def _f_pi(self, node, args):
        return (REAL, sympy.pi)

    def _f_degree(self, node, args):
        return (REAL, sympy.pi * self._real(args[0]) / 180)

    # ---- angles ------------------------------------------------------------
    def _angle_ndg(self, na, nb, nc, source):
        """Both legs of the angle at `nb` (in `na nb nc`) must be non-zero."""
        self._pt_neq(nb, nc, source)        # |C-B|^2  (a_sq)
        self._pt_neq(na, nb, source)        # |A-B|^2  (c_sq)

    @staticmethod
    def _angle_operand(node):
        """The `angle A B C` App under `node` (unwrapping groups), or None."""
        while isinstance(node, Group):
            node = node.inner
        if isinstance(node, App) and node.head == "angle":
            return node
        return None

    def _f_angle(self, node, args):
        # `angle A B C` in radians is not algebraic; model it as an opaque
        # symbol (a fresh one per occurrence — two syntactically different
        # angles must never silently identify).  Its legs must be non-zero.
        self._angle_ndg(args[0], args[1], args[2], f"`{render(node)}`")
        return (REAL, sympy.Dummy("angle", real=True))

    def _f_cos(self, node, args):
        ang = self._angle_operand(args[0])
        if ang is None:
            return (REAL, sympy.cos(self._real(args[0])))
        a, b, c = (self._pt(x) for x in ang.args)
        self._angle_ndg(ang.args[0], ang.args[1], ang.args[2],
                        f"`{render(node)}`")
        a_sq = self._sqdist(b, c)
        c_sq = self._sqdist(a, b)
        b_sq = self._sqdist(a, c)
        return (REAL, (a_sq + c_sq - b_sq)
                / (2 * sympy.sqrt(a_sq) * sympy.sqrt(c_sq)))

    def _f_sin(self, node, args):
        ang = self._angle_operand(args[0])
        if ang is None:
            return (REAL, sympy.sin(self._real(args[0])))
        a, b, c = (self._pt(x) for x in ang.args)
        self._angle_ndg(ang.args[0], ang.args[1], ang.args[2],
                        f"`{render(node)}`")
        a_sq = self._sqdist(b, c)
        c_sq = self._sqdist(a, b)
        # the undirected angle lies in [0, pi], so sin >= 0: use |cross|.
        cross = (a[0] - b[0]) * (c[1] - b[1]) - (a[1] - b[1]) * (c[0] - b[0])
        return (REAL, sympy.Abs(cross)
                / (sympy.sqrt(a_sq) * sympy.sqrt(c_sq)))

    def _f_dist_line(self, node, args):
        # dist_line P A B = |cross(P, A, B)| / |AB|  (unsquared, nonneg)
        p, a, b = (self._pt(x) for x in args)
        self._pt_neq(args[1], args[2], f"line of `{render(node)}`")
        return (REAL, sympy.Abs(self._cross(p, a, b))
                / sympy.sqrt(self._sqdist(a, b)))


_APP_DISPATCH = {
    # constructors
    "midpoint": _Evaluator._c_midpoint,
    "centroid": _Evaluator._c_centroid,
    "lerp": _Evaluator._c_lerp,
    "divide": _Evaluator._c_divide,
    # circles
    "circle": _Evaluator._c_circle,
    "center": _Evaluator._c_center,
    "radius": _Evaluator._f_radius,
    "is_tangent": _Evaluator._p_is_tangent,
    # scalar functions
    "dist": _Evaluator._f_dist,
    "dist_line": _Evaluator._f_dist_line,
    "triangle_area": _Evaluator._f_triangle_area,
    "dot": _Evaluator._f_dot,
    "xof": _Evaluator._f_xof,
    "yof": _Evaluator._f_yof,
    "sqrt": _Evaluator._f_sqrt,
    "sq": _Evaluator._f_sq,
    "abs": _Evaluator._f_abs,
    "pi": _Evaluator._f_pi,
    "degree": _Evaluator._f_degree,
    "angle": _Evaluator._f_angle,
    "sin": _Evaluator._f_sin,
    "cos": _Evaluator._f_cos,
    # everything else (all the predicates) falls through to the default
    # walk-and-return-PROP handler in `_eval_app`.
}


def collect_degeneracies(prog: Program) -> list[Degeneracy]:
    """All `expr ≠ 0` conditions the program's constructions and statement
    silently depend on, in source order (constructions first)."""
    ev = _Evaluator(prog)
    return ev.collect()


# ==========================================================================
# Equality (`= 0`) extraction — for certificate-based proving
# ==========================================================================
#
# Many GeoIR predicates are polynomial *equations* in disguise: `collinear`
# is a vanishing determinant, `perp` a vanishing dot product, an equality of
# distances an equal squared distance.  For certificate proving we need each
# such fact as the polynomial it forces to zero, so a CAS can decide whether
# the goal lies in the ideal the hypotheses generate.


def _coords(ev: _Evaluator, node):
    return ev._pt(node)


def _unwrap(node):
    while isinstance(node, Group):
        node = node.inner
    return node


def zero_polys(ev: _Evaluator, node) -> list[sympy.Expr]:
    """The polynomials `node` forces to be zero (its `= 0` content), or `[]`
    if `node` is not an equational fact this model understands.

    A conjunction contributes all its conjuncts; a single equation contributes
    one polynomial `lhs - rhs` (or, for `dist … = dist …`, the difference of
    the radicands — squaring is sound because both sides are nonnegative).
    """
    if isinstance(node, Group):
        return zero_polys(ev, node.inner)
    if isinstance(node, Binop):
        if node.op == "and":
            return zero_polys(ev, node.left) + zero_polys(ev, node.right)
        if node.op == "=":
            l, r = _unwrap(node.left), _unwrap(node.right)
            if (isinstance(l, App) and l.head == "dist"
                    and isinstance(r, App) and r.head == "dist"):
                # (dist A B) = (dist C D): compare the radicands directly.
                a, b = ev._pt(l.args[0]), ev._pt(l.args[1])
                c, d = ev._pt(r.args[0]), ev._pt(r.args[1])
                return [sympy.expand(ev._sqdist(a, b) - ev._sqdist(c, d))]
            lk, lv = ev._eval(node.left)
            rk, rv = ev._eval(node.right)
            if lk == PT and rk == PT:
                return [sympy.expand(lv[0] - rv[0]),
                        sympy.expand(lv[1] - rv[1])]
            if lk == REAL and rk == REAL:
                return [sympy.expand(lv - rv)]
            return []
        return []
    if isinstance(node, App):
        polys = _PRED_ZERO.get(node.head)
        if polys is None:
            return []
        return [sympy.expand(p) for p in polys(ev, node.args)]
    return []


def _z_collinear(ev, args):
    a, b, c = (ev._pt(x) for x in args)
    return [(b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])]


def _z_parallel(ev, args):
    a, b, c, d = (ev._pt(x) for x in args)
    return [(b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0])]


def _z_perp(ev, args):
    a, b, c, d = (ev._pt(x) for x in args)
    return [(b[0] - a[0]) * (d[0] - c[0]) + (b[1] - a[1]) * (d[1] - c[1])]


def _z_right_angle(ev, args):
    a, b, c = (ev._pt(x) for x in args)        # right angle at b in (a b c)
    return [(a[0] - b[0]) * (c[0] - b[0]) + (a[1] - b[1]) * (c[1] - b[1])]


def _z_parallelogram(ev, args):
    a, b, c, d = args
    return _z_parallel(ev, [a, b, c, d]) + _z_parallel(ev, [a, d, b, c])


def _z_between(ev, args):
    # is X (strictly|weakly)_between A B — args are [X, A, B].  The equational
    # content is only the collinearity of A, X, B (the betweenness sign
    # conditions are inequalities, invisible to an ideal-membership check).
    return _z_collinear(ev, [args[1], args[0], args[2]])


def _z_concyclic_with_center(ev, args):
    # are P A B C concyclic_with_center O — args are [P, A, B, C, O].
    p, a, b, c, o = (ev._pt(x) for x in args)
    return [ev._sqdist(p, o) - ev._sqdist(a, o),
            ev._sqdist(p, o) - ev._sqdist(b, o),
            ev._sqdist(p, o) - ev._sqdist(c, o)]


def _z_concyclic(ev, args):
    # concyclic A B C D (centre-free): the 4x4 cocircularity determinant with
    # rows [x^2 + y^2, x, y, 1].
    pts = [ev._pt(x) for x in args]
    m = sympy.Matrix([[p[0] ** 2 + p[1] ** 2, p[0], p[1], 1] for p in pts])
    return [m.det()]


_PRED_ZERO = {
    "collinear": _z_collinear,
    "parallel": _z_parallel,
    "parallel!": _z_parallel,
    "perp": _z_perp,
    "perp!": _z_perp,
    "right_angle": _z_right_angle,
    "right_angle!": _z_right_angle,
    "parallelogram": _z_parallelogram,
    "parallelogram!": _z_parallelogram,
    "is_strictly_between": _z_between,
    "is_weakly_between": _z_between,
    "are_concyclic_with_center": _z_concyclic_with_center,
    "concyclic": _z_concyclic,
}
