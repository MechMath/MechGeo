"""
Central GeoIR <-> Lean mapping tables
"""

from __future__ import annotations

from dataclasses import dataclass

QUANTIFIERS = {"point", "real", "circle"}
STRUCT_KEYWORDS = QUANTIFIERS | {"let", "assume", "prove", "incircle", "of"}

BINOPS = {
    "+": "+",
    "-": "-",
    "*": "*",
    "/": "/",
    "=": "=",
    "!=": "≠",
    "<": "<",
    "<=": "≤",
    ">": ">",
    ">=": "≥",
    "and": "∧",
    "or": "∨",
    "iff": "↔",
    "->": "→",
}

BINOP_WORDS = {"and", "or", "iff"}

CONNECTIVE_OPS = {"->"}

PROP_BINOPS = {"=", "!=", "<", "<=", ">", ">=", "and", "or", "iff", "->"}
CMP_OPS = {"=", "!=", "<", "<=", ">", ">="}

UNARYOPS = {
    "-": "real",
    "not": "prop",
}

MIXFIX_HEADS = {"is", "are"}
MIXFIX_SEPS = {"weakly_between", "strictly_between", "in_convex_hull",
               "concyclic_with_center"}

_ES = "EuclideanSpace ℝ (Fin 2)"


@dataclass(frozen=True)
class Form:
    """A keyword-headed GeoIR form
    """
    keyword: str
    arity: int
    category: str
    emit: str
    desc: str
    result: str = ""
    sep: str = ""
    sep_pos: int = 0

    @property
    def result_kind(self) -> str:
        if self.result:
            return self.result
        return {"predicate": "prop", "function": "real",
                "constructor": "point", "circle": "circle"}[self.category]


def _f(keyword, arity, category, emit, desc, **kw):
    return Form(keyword, arity, category, emit, desc, **kw)


FORMS: dict[str, Form] = {
    "collinear": _f(
        "collinear", 3, "predicate",
        "Collinear ℝ {{{0}, {1}, {2}}}", "A, B, C lie on one line"),
    "noncollinear": _f(
        "noncollinear", 3, "predicate",
        f"AffineIndependent (P := {_ES}) ℝ ![{{0}}, {{1}}, {{2}}]",
        "A, B, C form a genuine triangle (not collinear)"),
    "parallel": _f(
        "parallel", 4, "predicate",
        f"¬ LinearIndependent (M := {_ES}) ℝ ![{{0}} -ᵥ {{1}}, {{2}} -ᵥ {{3}}]",
        "line AB is parallel to line CD (degenerate lines allowed)"),
    "nondegenerate_of_parallel": _f(
        "nondegenerate_of_parallel", 4, "predicate",
        "({0} ≠ {1} ∧ {2} ≠ {3})",
        "non-degeneracy of `parallel A B C D`: A != B and C != D"),
    "parallel!": _f(
        "parallel!", 4, "predicate",
        f"({{0}} ≠ {{1}} ∧ {{2}} ≠ {{3}} ∧ "
        f"¬ LinearIndependent (M := {_ES}) ℝ ![{{0}} -ᵥ {{1}}, {{2}} -ᵥ {{3}}])",
        "parallel with the non-degeneracy conditions built in"),
    "perp": _f(
        "perp", 4, "predicate",
        f"Inner.inner (E := {_ES}) ℝ ({{0}} -ᵥ {{1}}) ({{2}} -ᵥ {{3}}) = 0",
        "line AB is perpendicular to line CD"),
    "perp!": _f(
        "perp!", 4, "predicate",
        f"({{0}} ≠ {{1}} ∧ {{2}} ≠ {{3}} ∧ "
        f"Inner.inner (E := {_ES}) ℝ ({{0}} -ᵥ {{1}}) ({{2}} -ᵥ {{3}}) = 0)",
        "perpendicular with the non-degeneracy conditions built in"),
    "right_angle": _f(
        "right_angle", 3, "predicate",
        f"Inner.inner (E := {_ES}) ℝ ({{0}} -ᵥ {{1}}) ({{2}} -ᵥ {{1}}) = 0",
        "the angle at B (in A B C) is 90 degrees"),
    "nondegenerate_of_right_angle": _f(
        "nondegenerate_of_right_angle", 3, "predicate",
        "({0} ≠ {1} ∧ {2} ≠ {1})",
        "non-degeneracy of a right angle A B C: A != B and C != B"),
    "right_angle!": _f(
        "right_angle!", 3, "predicate",
        f"({{0}} ≠ {{1}} ∧ {{2}} ≠ {{1}} ∧ "
        f"Inner.inner (E := {_ES}) ℝ ({{0}} -ᵥ {{1}}) ({{2}} -ᵥ {{1}}) = 0)",
        "right angle with the non-degeneracy conditions built in"),
    "parallelogram": _f(
        "parallelogram", 4, "predicate",
        f"(¬ LinearIndependent (M := {_ES}) ℝ ![{{0}} -ᵥ {{1}}, {{2}} -ᵥ {{3}}] ∧ "
        f"¬ LinearIndependent (M := {_ES}) ℝ ![{{0}} -ᵥ {{3}}, {{2}} -ᵥ {{1}}])",
        "ABCD is a parallelogram (AB ∥ CD and AD ∥ CB)"),
    "nondegenerate_of_parallelogram": _f(
        "nondegenerate_of_parallelogram", 4, "predicate",
        "({0} ≠ {2} ∧ {1} ≠ {3})",
        "non-degeneracy of a parallelogram ABCD: A != C and B != D"),
    "parallelogram!": _f(
        "parallelogram!", 4, "predicate",
        f"({{0}} ≠ {{2}} ∧ {{1}} ≠ {{3}} ∧ "
        f"¬ LinearIndependent (M := {_ES}) ℝ ![{{0}} -ᵥ {{1}}, {{2}} -ᵥ {{3}}] ∧ "
        f"¬ LinearIndependent (M := {_ES}) ℝ ![{{0}} -ᵥ {{3}}, {{2}} -ᵥ {{1}}])",
        "parallelogram with the non-degeneracy conditions built in"),
    "concyclic": _f(
        "concyclic", 4, "predicate",
        f"EuclideanGeometry.Concyclic (P := {_ES}) {{{{{{0}}, {{1}}, {{2}}, {{3}}}}}}",
        "A, B, C, D lie on one circle (no auxiliary centre needed — PREFERRED "
        "when the problem does not name the centre)"),
    "are_concyclic_with_center": _f(
        "are", 5, "predicate",
        "(dist {0} {4} = dist {1} {4} ∧ dist {0} {4} = dist {2} {4} ∧ "
        "dist {0} {4} = dist {3} {4})",
        "`are P A B C concyclic_with_center O` — P, A, B, C on a circle "
        "centred at O", sep="concyclic_with_center", sep_pos=4),
    "is_weakly_between": _f(
        "is", 3, "predicate",
        "Wbtw ℝ {1} {0} {2}",
        "`is X weakly_between A B` — X on segment AB, endpoints allowed",
        sep="weakly_between", sep_pos=1),
    "is_strictly_between": _f(
        "is", 3, "predicate",
        "Sbtw ℝ {1} {0} {2}",
        "`is X strictly_between A B` — X strictly inside segment AB",
        sep="strictly_between", sep_pos=1),
    "in_convex_hull": _f(
        "is", -1, "predicate",
        "{0} ∈ convexHull ℝ {vars}",
        "`is X in_convex_hull P1 ... Pn` (n <= 6) — X inside the convex hull "
        "of P1..Pn (inside a triangle/quadrilateral when it is convex)",
        sep="in_convex_hull", sep_pos=1),
    "nondegenerate_of_line": _f(
        "nondegenerate_of_line", 2, "predicate",
        "{0} ≠ {1}", "non-degeneracy of line/segment AB: A != B"),
    "nondegenerate_of_triangle": _f(
        "nondegenerate_of_triangle", 3, "predicate",
        f"AffineIndependent (P := {_ES}) ℝ ![{{0}}, {{1}}, {{2}}]",
        "non-degeneracy of triangle ABC (same as noncollinear)"),
    "nondegenerate_of_dist_line": _f(
        "nondegenerate_of_dist_line", 2, "predicate",
        "{0} ≠ {1}", "non-degeneracy of `dist_line P A B`: A != B"),
    "nondegenerate_of_angle": _f(
        "nondegenerate_of_angle", 3, "predicate",
        "({0} ≠ {1} ∧ {1} ≠ {2})",
        "non-degeneracy of angle A B C: A != B and B != C"),
    "convex_quad": _f(
        "convex_quad", 4, "predicate",
        "IsConvexQuad {0} {1} {2} {3}",
        "ABCD is a convex quadrilateral (vertices in cyclic order)"),
    "nondegenerate_of_incircle": _f(
        "nondegenerate_of_incircle", 3, "predicate",
        f"AffineIndependent (P := {_ES}) ℝ ![{{0}}, {{1}}, {{2}}]",
        "non-degeneracy of the incircle of ABC: ABC is a genuine triangle"),
    "nondegenerate_circle": _f(
        "nondegenerate_circle", 1, "predicate",
        "({0} : ℝ) ≠ 0", "non-degeneracy of a circle of radius r: r != 0"),
    "is_tangent": _f(
        "is_tangent", 3, "predicate",
        f"EuclideanGeometry.Sphere.IsTangent "
        f"({{0}} : EuclideanGeometry.Sphere ({_ES})) (affineSpan ℝ {{{{{{1}}, {{2}}}}}})",
        "`is_tangent S A B` — line AB is tangent to circle S"),
    "dist": _f(
        "dist", 2, "function",
        f"Dist.dist (α := {_ES}) {{0}} {{1}}",
        "distance |AB|; for the polynomial-friendly squared form write "
        "`sq (dist A B)`"),
    "dot": _f(
        "dot", 4, "function",
        f"Inner.inner (E := {_ES}) ℝ ({{0}} -ᵥ {{1}}) ({{2}} -ᵥ {{3}})",
        "dot product of vectors AB and CD  (dot A B C D)"),
    "dist_line": _f(
        "dist_line", 3, "function",
        f"Dist.dist {{0}} ((EuclideanGeometry.orthogonalProjection (V := {_ES}) "
        f"(affineSpan ℝ {{{{{{1}}, {{2}}}}}})) {{0}})",
        "distance from point P to line AB  (dist_line P A B)"),
    "triangle_area": _f(
        "triangle_area", 3, "function",
        "(|(Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).areaForm "
        "({0} -ᵥ {1}) ({2} -ᵥ {1})| / 2)",
        "the (unsigned) area of triangle ABC"),
    "xof": _f(
        "xof", 1, "function",
        f"({{0}} : {_ES}).ofLp 0", "x-coordinate of a point"),
    "yof": _f(
        "yof", 1, "function",
        f"({{0}} : {_ES}).ofLp 1", "y-coordinate of a point"),
    "angle": _f(
        "angle", 3, "function",
        f"EuclideanGeometry.angle (P := {_ES}) {{0}} {{1}} {{2}}",
        "the undirected angle at B (in A B C), in radians, in [0, pi]"),
    "pi": _f(
        "pi", 0, "function",
        "Real.pi", "the constant pi (angles are in radians)"),
    "degree": _f(
        "degree", 1, "function",
        "(Real.pi * ({0} : ℝ) / 180)", "`degree a` — a degrees, as radians"),
    "sin": _f(
        "sin", 1, "function",
        "Real.sin {0}", "sine (of a radian value, e.g. `sin (angle A B C)`)"),
    "cos": _f(
        "cos", 1, "function",
        "Real.cos {0}", "cosine (of a radian value, e.g. `cos (angle A B C)`)"),
    "sqrt": _f(
        "sqrt", 1, "function",
        "Real.sqrt {0}", "real square root (for given constants)"),
    "sq": _f(
        "sq", 1, "function",
        "({0} : ℝ) ^ 2", "the square; `sq (dist A B)` is the squared distance"),
    "abs": _f(
        "abs", 1, "function",
        "|({0} : ℝ)|", "absolute value"),
    "radius": _f(
        "radius", 1, "function",
        f"EuclideanGeometry.Sphere.radius "
        f"({{0}} : EuclideanGeometry.Sphere ({_ES}))",
        "the radius of circle S"),
    "midpoint": _f(
        "midpoint", 2, "constructor",
        f"midpoint (P := {_ES}) ℝ {{0}} {{1}}", "midpoint of segment AB"),
    "centroid": _f(
        "centroid", 3, "constructor",
        f"Finset.centroid (P := {_ES}) ℝ (Finset.univ (α := Fin 3)) "
        "![{0}, {1}, {2}]",
        "centroid of triangle A B C"),
    "lerp": _f(
        "lerp", 3, "constructor",
        f"AffineMap.lineMap (P1 := {_ES}) {{1}} {{2}} ({{0}} : ℝ)",
        "`lerp t A B` — the point A + t*(B - A) on line AB"),
    "divide": _f(
        "divide", 4, "constructor",
        f"AffineMap.lineMap (k := ℝ) (P1 := {_ES}) {{0}} {{1}} "
        "(({2}) / (({2}) + ({3})))",
        "`divide A B m n` — the point P on AB with AP : PB = m : n"),
    "center": _f(
        "center", 1, "constructor",
        f"EuclideanGeometry.Sphere.center "
        f"({{0}} : EuclideanGeometry.Sphere ({_ES}))",
        "the centre of circle S"),
    "circle": _f(
        "circle", 2, "circle",
        f"(⟨{{0}}, {{1}}⟩ : EuclideanGeometry.Sphere ({_ES}))",
        "`circle O r` — the circle with centre O and radius r"),
}

HEAD_FORMS: dict[str, list[str]] = {}
for _key, _form in FORMS.items():
    HEAD_FORMS.setdefault(_form.keyword, []).append(_key)

RESERVED = (
    set(STRUCT_KEYWORDS)
    | {f.keyword for f in FORMS.values()}
    | set(FORMS)
    | MIXFIX_SEPS
    | {"not"}
    | set(BINOP_WORDS)
)

IN_CONVEX_HULL_MAX = 6


def lean_defs_for(keywords) -> list[str]:
    """Compatibility stub. The ir-mathlib grammar emits raw Mathlib, so
    there is no per-keyword `dsimp` unfolding set any more; algebraization is
    the single `geo_algebraize` macro (GeoTheorem/Euclidean.lean)."""
    return []
