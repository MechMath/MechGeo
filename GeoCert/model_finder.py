"""
Numerical model-finder / counterexample search for a GeoIR formalization.

A GeoIR statement is a set of hypotheses `H` and a goal `G`, and *every*
predicate is a polynomial equation or inequality in the point coordinates
(see `GeoTheorem/Basic.lean`).  This module decides, numerically:

  * Soundness  -- is there a point configuration satisfying all of `H` but
                  *violating* `G`?  A witness proves the formalization FALSE.
  * Vacuity    -- does `H` have *no* non-degenerate model at all?  Then the
                  theorem is "vacuously true": the hypotheses were written
                  self-contradictory, so a prover can close it with `exfalso`
                  without proving anything.

It does NOT prove a formalization TRUE (absence of a sampled counterexample is
not a proof) -- that still needs the symbolic certificate (geo_cert).  It is a
strong *refuter* and a deterministic faithfulness signal: every verdict comes
with concrete coordinates you can plug back in and check by hand.

Design: the equation/inequality *content* of each predicate is reused from
`model.py`'s `_Evaluator` (the same coordinate model geo_cert proves over).
We sample free-point coordinates, drive the equality residuals to zero with
`scipy.optimize.least_squares` from many random restarts (the equality variety
is positive-dimensional exactly when a formalization is under-constrained --
that is what we want to explore), keep the solutions that also satisfy the
inequalities and non-degeneracy conditions, and test the goal on each.
"""

from __future__ import annotations

from dataclasses import dataclass, field

import numpy as np
import sympy
from scipy.optimize import least_squares

from GeoIR.IR.parser import App, Binop, Group, Num, Program, Unary, parse

from .model import _Evaluator, collect_degeneracies

# Tolerances ---------------------------------------------------------------
EQ_FEAS = 1e-6      # |equality residual| below this counts as satisfied
INEQ_MARGIN = 1e-6  # strict inequalities must clear zero by this margin
NDG_FEAS = 1e-3     # non-degeneracy expr must exceed this in magnitude
GOAL_LOOSE = 1e-2   # a goal must be violated by *more* than this to count as
                    # a robust counterexample (filters numerical noise)


@dataclass
class FinderResult:
    verdict: str                       # 'false' | 'vacuous' | 'sound' | 'inconclusive'
    counterexample: dict | None = None  # name -> (x, y) or scalar, if 'false'
    n_models: int = 0                  # feasible non-degenerate models found
    n_restarts: int = 0
    best_eq_residual: float = float("inf")  # smallest achievable |H| residual
    notes: list = field(default_factory=list)

    def summary(self) -> str:
        head = {
            "false": "FALSE (counterexample found)",
            "vacuous": "VACUOUS (no non-degenerate model of the hypotheses)",
            "sound": "no counterexample (models exist, goal held on all)",
            "inconclusive": "inconclusive",
        }[self.verdict]
        lines = [head,
                 f"  models found: {self.n_models}/{self.n_restarts} restarts",
                 f"  best |H| residual: {self.best_eq_residual:.2e}"]
        if self.counterexample:
            lines.append("  witness:")
            for k, v in self.counterexample.items():
                if isinstance(v, tuple):
                    lines.append(f"    {k} = ({v[0]:+.4f}, {v[1]:+.4f})")
                else:
                    lines.append(f"    {k} = {v:+.4f}")
        for n in self.notes:
            lines.append(f"  note: {n}")
        return "\n".join(lines)


# --------------------------------------------------------------------------
# Predicate -> (equalities, inequalities) in the coordinate model.
# Each equality is a sympy expr that must be 0; each inequality is
# (expr, op) meaning `expr op 0` with op in {<, <=, >, >=, !=}.
# --------------------------------------------------------------------------
def _predicate_constraints(ev: _Evaluator, head: str, args):
    P = lambda n: ev._pt(n)            # noqa: E731  point coords
    cross = ev._cross                  # cross_area P A B  (Basic.lean)
    sq = ev._sqdist

    def dot(b, a, c):                  # dot_product B A C = (A-B).(C-B)
        return (a[0] - b[0]) * (c[0] - b[0]) + (a[1] - b[1]) * (c[1] - b[1])

    eqs: list = []
    ineqs: list = []

    if head == "collinear":
        a, b, c = (P(x) for x in args)
        eqs.append((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
    elif head == "noncollinear":
        a, b, c = (P(x) for x in args)
        ineqs.append(((b[0] - a[0]) * (c[1] - a[1])
                      - (b[1] - a[1]) * (c[0] - a[0]), "!="))
    elif head in ("parallel",):
        a, b, c, d = (P(x) for x in args)
        eqs.append((b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0]))
    elif head == "perp":
        a, b, c, d = (P(x) for x in args)
        eqs.append((b[0] - a[0]) * (d[0] - c[0]) + (b[1] - a[1]) * (d[1] - c[1]))
    elif head == "right_angle":
        a, b, c = (P(x) for x in args)   # right angle at b
        eqs.append((a[0] - b[0]) * (c[0] - b[0]) + (a[1] - b[1]) * (c[1] - b[1]))
    elif head == "are_concyclic_with_center":   # are P A B C concyclic_with_center O
        p, a, b, c, o = (P(x) for x in args)
        eqs += [sq(o, p) - sq(o, a), sq(o, a) - sq(o, b), sq(o, b) - sq(o, c)]
    elif head == "concyclic":         # centre-free: 4x4 cocircularity determinant
        a, b, c, d = (P(x) for x in args)
        rows = [[x[0] ** 2 + x[1] ** 2, x[0], x[1], 1] for x in (a, b, c, d)]
        eqs.append(sympy.Matrix(rows).det())
    elif head == "parallelogram":     # AB ∥ CD ∧ AD ∥ CB
        a, b, c, d = (P(x) for x in args)
        eqs.append((a[0] - b[0]) * (c[1] - d[1]) - (a[1] - b[1]) * (c[0] - d[0]))
        eqs.append((a[0] - d[0]) * (c[1] - b[1]) - (a[1] - d[1]) * (c[0] - b[0]))
    elif head == "parallelogram!":
        a, b, c, d = (P(x) for x in args)
        eqs.append((a[0] - b[0]) * (c[1] - d[1]) - (a[1] - b[1]) * (c[0] - d[0]))
        eqs.append((a[0] - d[0]) * (c[1] - b[1]) - (a[1] - d[1]) * (c[0] - b[0]))
        ineqs += [(sq(a, c), "!="), (sq(b, d), "!=")]
    elif head == "parallel!":
        a, b, c, d = (P(x) for x in args)
        eqs.append((b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0]))
        ineqs += [(sq(a, b), "!="), (sq(c, d), "!=")]
    elif head == "perp!":
        a, b, c, d = (P(x) for x in args)
        eqs.append((b[0] - a[0]) * (d[0] - c[0]) + (b[1] - a[1]) * (d[1] - c[1]))
        ineqs += [(sq(a, b), "!="), (sq(c, d), "!=")]
    elif head == "right_angle!":
        a, b, c = (P(x) for x in args)
        eqs.append((a[0] - b[0]) * (c[0] - b[0]) + (a[1] - b[1]) * (c[1] - b[1]))
        ineqs += [(sq(a, b), "!="), (sq(c, b), "!=")]
    elif head in ("is_strictly_between", "is_weakly_between"):
        # is X (strictly|weakly)_between A B: X on segment AB
        x, a, b = (P(n) for n in args)
        eqs.append((x[0] - a[0]) * (b[1] - a[1]) - (x[1] - a[1]) * (b[0] - a[0]))
        ineqs.append((dot(x, a, b), "<" if head == "is_strictly_between"
                      else "<="))
    elif head in ("nondegenerate_of_line", "nondegenerate_of_dist_line"):
        a, b = (P(x) for x in args)
        ineqs.append((sq(a, b), "!="))
    elif head == "nondegenerate_of_parallel":
        a, b, c, d = (P(x) for x in args)
        ineqs += [(sq(a, b), "!="), (sq(c, d), "!=")]
    elif head in ("nondegenerate_of_right_angle", "nondegenerate_of_angle"):
        a, b, c = (P(x) for x in args)
        ineqs += [(sq(a, b), "!="), (sq(c, b), "!=")]
    elif head == "nondegenerate_of_parallelogram":
        a, b, c, d = (P(x) for x in args)
        ineqs += [(sq(a, c), "!="), (sq(b, d), "!=")]
    elif head in ("nondegenerate_of_triangle", "nondegenerate_of_incircle"):
        a, b, c = (P(x) for x in args)
        ineqs.append(((b[0] - a[0]) * (c[1] - a[1])
                      - (b[1] - a[1]) * (c[0] - a[0]), "!="))
    elif head == "nondegenerate_circle":
        ineqs.append((ev._real(args[0]), "!="))
    elif head == "convex_quad":
        # driving heuristic: one orientation; the truth gate (`holds`) checks
        # both orientations of IsConvexQuad.
        a, b, c, d = (P(x) for x in args)
        ineqs += [(cross(b, a, c), "<"), (cross(c, b, d), "<"),
                  (cross(d, c, a), "<"), (cross(a, d, b), "<")]
    elif head == "in_convex_hull":    # is P in_convex_hull V1 ... Vn
        p, *verts = (P(x) for x in args)
        if len(verts) == 1:
            eqs += [p[0] - verts[0][0], p[1] - verts[0][1]]
        elif len(verts) == 2:
            a, b = verts
            eqs.append((p[0] - a[0]) * (b[1] - a[1])
                       - (p[1] - a[1]) * (b[0] - a[0]))
            ineqs.append((dot(p, a, b), "<="))
        else:
            # driving heuristic: P inside the polygon taken in given order,
            # one orientation (truth gate checks both).
            n = len(verts)
            for k in range(n):
                ineqs.append((cross(p, verts[k], verts[(k + 1) % n]), "<="))
    else:
        return None                   # not an understood predicate
    return eqs, ineqs


# Predicates whose truth is orientation-DISJUNCTIVE (either all-clockwise or
# all-counterclockwise). `_predicate_constraints` drives one orientation;
# `_Numeric.holds` must check both.
_ORIENTATION_DISJUNCTIVE = {"convex_quad", "in_convex_hull"}


def _holds_orientation(ev: _Evaluator, numeric: "_Numeric", vec,
                       head: str, args, tol: float) -> bool:
    P = lambda n: ev._pt(n)            # noqa: E731
    cross = ev._cross
    if head == "convex_quad":
        a, b, c, d = (P(x) for x in args)
        crosses = [cross(b, a, c), cross(c, b, d), cross(d, c, a),
                   cross(a, d, b)]
    else:                              # in_convex_hull, ≥3 vertices
        p, *verts = (P(x) for x in args)
        if len(verts) < 3:
            con = _predicate_constraints(ev, head, args)
            eqs, ineqs = con
            return (all(abs(float(numeric.fn(e)(*vec))) <= tol for e in eqs)
                    and all(_cmp(float(numeric.fn(x)(*vec)), o, tol)
                            for x, o in ineqs))
        n = len(verts)
        crosses = [cross(p, verts[k], verts[(k + 1) % n]) for k in range(n)]
    vals = [float(numeric.fn(c)(*vec)) for c in crosses]
    return all(v <= tol for v in vals) or all(v >= -tol for v in vals)


# --------------------------------------------------------------------------
# Truth evaluation of a Prop node at a numeric assignment (authoritative).
# --------------------------------------------------------------------------
class _Numeric:
    """Compiles scalar/Prop nodes to fast numeric callables over the free
    coordinate vector, with an lru-style expr cache."""

    def __init__(self, ev: _Evaluator, free_syms, pinned: dict | None = None):
        self.ev = ev
        self.free = list(free_syms)
        self.pinned = pinned or {}
        self._cache: dict[int, object] = {}

    def fn(self, expr):
        key = id(expr)
        f = self._cache.get(key)
        if f is None:
            if self.pinned:
                expr = expr.subs(self.pinned)
            f = sympy.lambdify(self.free, expr, modules="numpy")
            self._cache[key] = f
        return f

    def real(self, vec, node):
        return float(self.fn(self.ev._real(node))(*vec))

    def _cmp_diff(self, vec, node) -> float | None:
        """lhs - rhs of a comparison, as squared distance for point (or
        centre) operands; None when the sides cannot be numerically
        modelled (e.g. an opaque `angle` value)."""
        try:
            lk, lv = self.ev._eval(node.left)
            rk, rv = self.ev._eval(node.right)
            if lk == "pt" and rk == "pt":
                d = (lv[0] - rv[0]) ** 2 + (lv[1] - rv[1]) ** 2
                return float(self.fn(d)(*vec))
            if "pt" in (lk, rk) or "circle" in (lk, rk):
                return None
            return float(self.fn(lv - rv)(*vec))
        except Exception:              # noqa: BLE001 - opaque scalar (angle…)
            return None

    def holds(self, vec, node, tol=EQ_FEAS) -> bool:
        node = node.inner if isinstance(node, Group) else node
        if isinstance(node, Binop):
            op = node.op
            if op == "and":
                return self.holds(vec, node.left, tol) and self.holds(vec, node.right, tol)
            if op == "or":
                return self.holds(vec, node.left, tol) or self.holds(vec, node.right, tol)
            if op == "iff":
                return self.holds(vec, node.left, tol) == self.holds(vec, node.right, tol)
            if op in ("=", "!=", "<", "<=", ">", ">="):
                d = self._cmp_diff(vec, node)
                if d is None:
                    return True       # unmodelled comparison: don't veto
                return _cmp(d, op, tol)
        if isinstance(node, Unary) and node.op == "not":
            return not self.holds(vec, node.operand, tol)
        if isinstance(node, App):
            if node.head in _ORIENTATION_DISJUNCTIVE:
                return _holds_orientation(self.ev, self, vec,
                                          node.head, node.args, tol)
            con = _predicate_constraints(self.ev, node.head, node.args)
            if con is None:
                return True           # unmodelled predicate: don't veto
            eqs, ineqs = con
            for e in eqs:
                if abs(float(self.fn(e)(*vec))) > tol:
                    return False
            for expr, o in ineqs:
                if not _cmp(float(self.fn(expr)(*vec)), o, tol):
                    return False
            return True
        # a bare scalar/ident used as a prop: treat as satisfied
        return True


def _cmp(d, op, tol):
    if op == "=":
        return abs(d) <= tol
    if op == "!=":
        return abs(d) > max(tol, NDG_FEAS)
    if op == "<":
        return d < -INEQ_MARGIN
    if op == "<=":
        return d <= tol
    if op == ">":
        return d > INEQ_MARGIN
    if op == ">=":
        return d >= -tol
    return True


# --------------------------------------------------------------------------
# Driving residuals: best-effort guidance for the optimizer.
# --------------------------------------------------------------------------
def _drive_atoms(ev: _Evaluator, node, eqs: list, ineqs: list):
    """Collect conjunctive equality/inequality atoms to push the optimizer
    toward feasibility.  Disjunctions/iff are skipped here (still enforced by
    the authoritative truth gate)."""
    node = node.inner if isinstance(node, Group) else node
    if isinstance(node, Binop):
        if node.op == "and":
            _drive_atoms(ev, node.left, eqs, ineqs)
            _drive_atoms(ev, node.right, eqs, ineqs)
            return
        if node.op in ("=", "!=", "<", "<=", ">", ">="):
            try:
                lk, lv = ev._eval(node.left)
                rk, rv = ev._eval(node.right)
            except Exception:          # noqa: BLE001 - unmodellable operand
                return
            if lk == "pt" and rk == "pt":
                if node.op == "=":
                    eqs.extend([lv[0] - rv[0], lv[1] - rv[1]])
                elif node.op == "!=":
                    ineqs.append(((lv[0] - rv[0]) ** 2
                                  + (lv[1] - rv[1]) ** 2, "!="))
                return
            if "pt" in (lk, rk) or "circle" in (lk, rk):
                return                 # mixed/circle comparison: not driven
            if node.op == "=":
                eqs.append(lv - rv)
            else:
                ineqs.append((lv - rv, node.op))
            return
        return
    if isinstance(node, App):
        con = _predicate_constraints(ev, node.head, node.args)
        if con:
            eqs.extend(con[0])
            ineqs.extend(con[1])


# --------------------------------------------------------------------------
# Shared setup: parse, coordinate model, gauge fix, optimizer residual.
# --------------------------------------------------------------------------
@dataclass
class _Setup:
    prog: Program
    ev: _Evaluator
    num: "_Numeric"
    free_syms: list
    pinned: dict
    residual: object        # callable: vec -> np.ndarray
    ndg_funcs: list
    n: int
    scale: float


def _build_setup(src: str, scale: float = 2.0) -> "_Setup | None":
    return _setup_from_prog(parse(src), scale)


def _setup_from_prog(prog: Program, scale: float = 2.0) -> "_Setup | None":
    ev = _Evaluator(prog)

    # all coordinate / real variables, in declaration order.
    all_syms = []
    pts = []
    for d in prog.decls:
        if d.kind == "point":
            sx = sympy.Symbol(f"{d.name}_x", real=True)
            sy = sympy.Symbol(f"{d.name}_y", real=True)
            all_syms += [sx, sy]
            pts.append((d.name, sx, sy))
        else:
            all_syms.append(sympy.Symbol(d.name, real=True))
    if not all_syms:
        return None

    # Gauge fix: pin the first two declared points to a fixed similarity frame
    # P0=(0,0), P1=(1,0).  Every GeoIR predicate is similarity-invariant or
    # sign-invariant, so this removes the translation/rotation/scale freedom
    # (and the all-points-coincident collapse) without losing any real model.
    pinned: dict = {}
    if len(pts) >= 2:
        pinned = {pts[0][1]: sympy.Integer(0), pts[0][2]: sympy.Integer(0),
                  pts[1][1]: sympy.Integer(1), pts[1][2]: sympy.Integer(0)}
    free_syms = [s for s in all_syms if s not in pinned]
    n = len(free_syms)
    num = _Numeric(ev, free_syms, pinned)

    drive_eqs: list = []
    drive_ineqs: list = []
    for h in prog.hypotheses:
        _drive_atoms(ev, h, drive_eqs, drive_ineqs)
    ndg_exprs = [d.expr for d in collect_degeneracies(prog)]
    eq_funcs = [num.fn(e) for e in drive_eqs]
    ineq_funcs = [(num.fn(e), o) for e, o in drive_ineqs]
    ndg_funcs = [num.fn(e) for e in ndg_exprs]

    W_INEQ, W_NDG, NDG_PUSH = 1.0, 2.0, 0.5

    def residual(vec):
        out = []
        for f in eq_funcs:
            try:
                out.append(float(f(*vec)))
            except Exception:
                out.append(1e6)
        for f, o in ineq_funcs:
            v = _safe(f, vec)
            if o in ("<", "<="):
                out.append(W_INEQ * max(0.0, v + INEQ_MARGIN))
            else:                      # >, >=
                out.append(W_INEQ * max(0.0, INEQ_MARGIN - v))
        for f in ndg_funcs:
            # one-sided relu (no abs): keeps a non-zero outward gradient at the
            # all-points-coincident collapse (where every squared distance is 0),
            # which is the degenerate basin the equality residuals pull toward.
            out.append(W_NDG * max(0.0, NDG_PUSH - _safe(f, vec)))
        if not out:
            out = [0.0]
        return np.array(out, dtype=float)

    return _Setup(prog, ev, num, free_syms, pinned, residual, ndg_funcs, n, scale)


def sample_feasible(setup: "_Setup", n_restarts: int = 80, max_models: int = 12,
                    seed: int = 0) -> tuple:
    """Collect feasible non-degenerate model vectors (for the diagnosis layer).
    Returns (models, best_eq_residual)."""
    models: list = []
    best = float("inf")
    for r in range(n_restarts):
        rng = np.random.default_rng(seed * 100003 + r)
        x0 = rng.uniform(-setup.scale, setup.scale, size=setup.n)
        try:
            sol = least_squares(setup.residual, x0, method="trf", max_nfev=600)
        except Exception:
            continue
        vec = sol.x
        best = min(best, _max_eq_residual(setup.num, setup.prog, vec))
        if _feasible(setup.num, setup.prog, vec, setup.ndg_funcs):
            models.append(vec)
            if len(models) >= max_models:
                break
    return models, best


# --------------------------------------------------------------------------
# Main entry point.
# --------------------------------------------------------------------------
def analyze(src: str, n_restarts: int = 60, scale: float = 2.0,
            seed: int = 0, max_models: int = 8) -> FinderResult:
    setup = _build_setup(src, scale)
    if setup is None:
        return FinderResult("inconclusive", notes=["no free points/reals"])
    prog, num = setup.prog, setup.num
    free_syms, pinned = setup.free_syms, setup.pinned
    ndg_funcs, residual, n = setup.ndg_funcs, setup.residual, setup.n

    best_resid = float("inf")
    models: list = []
    for r in range(n_restarts):
        rng = np.random.default_rng(seed * 100003 + r)
        # spread, non-clustered seed (uniform beats origin-clustered normal at
        # avoiding the coincident-point collapse).
        x0 = rng.uniform(-scale, scale, size=n)
        try:
            # trf handles under-determined systems (m < n), which is exactly
            # the under-constrained case we want to explore.
            sol = least_squares(residual, x0, method="trf", max_nfev=600)
        except Exception:
            continue
        vec = sol.x
        # authoritative feasibility check
        eqres = _max_eq_residual(num, prog, vec)
        best_resid = min(best_resid, eqres)
        if not _feasible(num, prog, vec, ndg_funcs):
            continue
        models.append(vec)
        # soundness: does the goal fail on this feasible model -- and does the
        # violation *persist* on nearby non-degenerate models?  The robustness
        # test rejects spurious witnesses where the goal only degenerates at a
        # measure-zero coincidence (e.g. two named points colliding), which a
        # genuinely-true statement exhibits but is not a real counterexample.
        if prog.goal is not None and not num.holds(vec, prog.goal, tol=GOAL_LOOSE):
            if _robust_violation(residual, num, prog, vec, ndg_funcs, n, scale,
                                 seed + r):
                return FinderResult(
                    "false", counterexample=_witness(prog, vec, free_syms, pinned),
                    n_models=len(models), n_restarts=r + 1,
                    best_eq_residual=best_resid,
                    notes=["goal violated while all hypotheses hold; "
                           "violation persists under perturbation (robust)"])
            # else: degenerate artifact -- keep it as a model (not vacuous) but
            # do not report it as a counterexample; keep searching.
        if len(models) >= max_models:
            break

    if models:
        return FinderResult("sound", n_models=len(models), n_restarts=n_restarts,
                            best_eq_residual=best_resid,
                            notes=["no counterexample sampled (NOT a proof of TRUE)"])
    # No feasible non-degenerate model.  Distinguish confident vacuity (the
    # equality system itself is unsatisfiable) from a possible sampler failure
    # (equalities solve, but inequalities/non-degeneracy never co-satisfied --
    # could be a real inequality contradiction OR a hard high-dim config).
    if best_resid > 1e-3:
        note = ("equality system itself unsatisfiable -- hypotheses are "
                f"contradictory (best |H| residual {best_resid:.2e})")
    else:
        note = ("equalities ARE satisfiable but no non-degenerate model met the "
                "inequalities/distinctness -- either a real inequality "
                "contradiction (genuine vacuity) or a sampling failure on a hard "
                f"config; confirm symbolically (best |H| residual {best_resid:.2e})")
    return FinderResult("vacuous", n_models=0, n_restarts=n_restarts,
                        best_eq_residual=best_resid, notes=[note])


def _robust_violation(residual, num, prog, vec, ndg_funcs, n, scale, seed,
                      k: int = 12) -> bool:
    """Perturb a violating witness, re-project onto the hypothesis variety, and
    test whether the goal stays violated on nearby feasible non-degenerate
    models.  A genuine under-constrained counterexample persists; a degenerate
    artifact (goal degenerate only at a coincidence) does not."""
    rng = np.random.default_rng(seed * 7919 + 1)
    feasible = persist = 0
    for _ in range(k):
        x0 = vec + rng.normal(0.0, 0.06 * scale, size=n)
        try:
            sol = least_squares(residual, x0, method="trf", max_nfev=400)
        except Exception:
            continue
        v = sol.x
        if not _feasible(num, prog, v, ndg_funcs):
            continue
        feasible += 1
        if prog.goal is not None and not num.holds(v, prog.goal, tol=GOAL_LOOSE):
            persist += 1
    return feasible >= 3 and persist >= max(2, feasible // 2)


def _safe(f, vec):
    try:
        v = float(f(*vec))
        if not np.isfinite(v):
            return 1e6
        return v
    except Exception:
        return 1e6


def _max_eq_residual(num: _Numeric, prog: Program, vec) -> float:
    m = 0.0
    eqs: list = []
    inq: list = []
    for h in prog.hypotheses:
        _drive_atoms(num.ev, h, eqs, inq)
    for e in eqs:
        m = max(m, abs(_safe(num.fn(e), vec)))
    return m


def _feasible(num: _Numeric, prog: Program, vec, ndg_funcs) -> bool:
    for f in ndg_funcs:
        if abs(_safe(f, vec)) < NDG_FEAS:
            return False
    for h in prog.hypotheses:
        if not num.holds(vec, h, tol=EQ_FEAS):
            return False
    return True


def _witness(prog: Program, vec, free_syms, pinned) -> dict:
    # full assignment = pinned values + reduced free vector, keyed by symbol.
    vals = {s: float(v) for s, v in zip(free_syms, vec)}
    vals.update({s: float(v) for s, v in pinned.items()})
    out: dict = {}
    for d in prog.decls:
        if d.kind == "point":
            out[d.name] = (vals.get(sympy.Symbol(f"{d.name}_x", real=True), 0.0),
                           vals.get(sympy.Symbol(f"{d.name}_y", real=True), 0.0))
        else:
            out[d.name] = vals.get(sympy.Symbol(d.name, real=True), 0.0)
    return out
