"""
System prompt for the NO-IR baseline: NL -> Lean 4 directly.

Post ir-mathlib, the target vocabulary is raw Mathlib over
`EuclideanSpace ℝ (Fin 2)` — the same phrases the GeoIR grammar elaborates
to — so the two arms stay comparable.
"""

from __future__ import annotations

from ..IR.mapping import FORMS

_ES = "EuclideanSpace ℝ (Fin 2)"

# Few-shot examples mirroring LLM.prompt.FEW_SHOTS, but with the target written
# directly in Lean instead of GeoIR. The model is told to name its theorem
# `problem`; the pipeline renames it to the problem id.
FEW_SHOTS_LEAN: list[tuple[str, str]] = [
    (
        "Let A and B be two points in the plane. Let M be the midpoint of "
        "segment AB. Prove that for any point P, PA^2 + PB^2 = 2*PM^2 + 2*MA^2.",
        f"theorem problem (A B P : {_ES}) :\n"
        "    let M := midpoint ℝ A B\n"
        "    dist P A ^ 2 + dist P B ^ 2 = 2 * dist P M ^ 2 + 2 * dist M A ^ 2 "
        ":= by\n"
        "  sorry",
    ),
    (
        "Let A = (1,1), B = (2,3), C = (4,7). Prove that A, B, C are collinear.",
        "theorem problem :\n"
        f"    Collinear ℝ {{(!₂[(1 : ℝ), 1] : {_ES}), !₂[(2 : ℝ), 3], "
        "!₂[(4 : ℝ), 7]}} := by\n"
        "  sorry",
    ),
    (
        "Let A = (1, 2) and B = (4, 6). Find the distance AB.",
        "theorem problem :\n"
        f"    dist (!₂[(1 : ℝ), 2] : {_ES}) !₂[(4 : ℝ), 6] = 5 := by\n"
        "  sorry",
    ),
    (
        "In a right triangle ABC with the right angle at C, let D be the foot "
        "of the altitude from C to AB. Prove that CD^2 = AD * DB.",
        f"theorem problem (A B C D : {_ES}) :\n"
        f"    Inner.inner (E := {_ES}) ℝ (A -ᵥ C) (B -ᵥ C) = 0 →\n"
        "    Collinear ℝ {A, B, D} →\n"
        f"    Inner.inner (E := {_ES}) ℝ (C -ᵥ D) (A -ᵥ B) = 0 →\n"
        "    (dist C D ^ 2 = dist A D * dist D B ∨ Collinear ℝ {A, B, C}) "
        ":= by\n"
        "  sorry",
    ),
]

_PLACEHOLDERS = ["A", "B", "C", "D", "E", "F"]


def _lean_sig(key: str, form) -> str:
    """The Lean surface phrase of a form, with A/B/C… placeholders."""
    if key == "in_convex_hull":
        return "P ∈ convexHull ℝ ({A, B, C} : Set (" + _ES + "))"
    if form.arity == 0:
        return form.emit
    if form.category == "function" and form.arity == 1:
        return form.emit.format("P")
    return form.emit.format(*_PLACEHOLDERS[: form.arity])


def _lean_forms_table(categories: tuple[str, ...]) -> str:
    rows = []
    for key, form in FORMS.items():
        if form.category not in categories:
            continue
        try:
            sig = _lean_sig(key, form)
        except (IndexError, KeyError):
            continue
        rows.append(f"  {sig}\n      — {form.desc}")
    return "\n".join(rows)


def build_lean_system_prompt(prove: bool = False) -> str:
    """The system prompt for the direct NL -> Lean 4 baseline.

    ``prove=False`` (default) asks for a ``:= by sorry`` stub so the run
    measures *statement* quality (type-correct / non-vacuous / faithful),
    matching GeoFormalizer's default formalization mode. ``prove=True`` asks the
    model to also attempt a proof.
    """
    closing = ("End every theorem with a real proof attempt after `:= by` "
               "(e.g. `:= by intro ...; geo_algebraize; grind`)."
               if prove else
               "End every theorem with `:= by sorry`. Do NOT attempt a proof — "
               "we are evaluating the STATEMENT only.")
    # NOTE: plain (non-f) strings on purpose — the prompt text is full of
    # literal Lean braces like `{A, B, C}` that an f-string would try to eval.
    return """You translate natural-language plane-geometry problems directly into a **Lean 4 theorem** over Lean v4.27.0 + Mathlib v4.27.0, modelling the plane as `EuclideanSpace ℝ (Fin 2)`. These theorems will be checked with Mathlib imported (via the project's geometry libraries), so the full Mathlib API is available; you should write the statement with the standard notations below.

Points: in type `EuclideanSpace ℝ (Fin 2)`, and binders `(A B C : EuclideanSpace ℝ (Fin 2))` can be used in the declaration of the theorem before `:`. The coordinates of a point `P` are `P.ofLp 0` and `P.ofLp 1`; a concrete point is `!₂[(x : ℝ), y]`. Circles are in type `EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))`, which has fields `.center` and `.radius`. Values of angles are radians in type `ℝ`.

In the following listed notations, points are denoted as `A`, `B`, `C`, `D`, `P`, `P1`, ..., `Pn`, or `O`; circles are denoted as `S` or `S'`; real numbers are denoted as `t`, `m`, `n`, `a`, or `b`.

# Point constructors

  !₂[(x : ℝ), y]                — the point with explicit coordinates
  midpoint (P := EuclideanSpace ℝ (Fin 2)) ℝ A B
      — midpoint of segment AB
  Finset.centroid (P := EuclideanSpace ℝ (Fin 2)) ℝ (Finset.univ (α := Fin 3)) ![A, B, C]
      — centroid of triangle A B C
  AffineMap.lineMap (P1 := EuclideanSpace ℝ (Fin 2)) A B (t : ℝ)
      — the point A + t*(B - A) on line AB, where t is a real number
  AffineMap.lineMap (k := ℝ) (P1 := EuclideanSpace ℝ (Fin 2)) A B (m / (m + n) : ℝ)
      — the point P on AB with AP : PB = m : n, where m and n are real numbers
  EuclideanGeometry.Sphere.center (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      — the centre of circle S

# Circles

  (⟨O, r⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      — the circle with centre O and radius r

# Predicates (produce a Prop)

  Collinear ℝ {A, B, C}
      — A, B, C lie on one line
  AffineIndependent (P := EuclideanSpace ℝ (Fin 2)) ℝ ![A, B, C]
      — A, B, C are not collinear (also serves as nondegeneracy of genuine triangle A B C)
  ¬ LinearIndependent (M := EuclideanSpace ℝ (Fin 2)) ℝ ![A -ᵥ B, C -ᵥ D]
      — line AB is parallel to line CD (degenerate lines allowed)
  (A ≠ B ∧ C ≠ D)
      — non-degeneracy of parallel of line AB and line CD
  (A ≠ B ∧ C ≠ D ∧ ¬ LinearIndependent (M := EuclideanSpace ℝ (Fin 2)) ℝ ![A -ᵥ B, C -ᵥ D])
      — parallel with the non-degeneracy conditions built in
  Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A -ᵥ B) (C -ᵥ D) = 0
      — line AB is perpendicular to line CD
  (A ≠ B ∧ C ≠ D ∧ Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A -ᵥ B) (C -ᵥ D) = 0)
      — perpendicular with the non-degeneracy conditions built in
  Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A -ᵥ B) (C -ᵥ B) = 0
      — the angle ABC is a right angle (i.e. 90 degrees)
  (A ≠ B ∧ C ≠ B)
      — non-degeneracy of a right angle ABC
  (A ≠ B ∧ C ≠ B ∧ Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A -ᵥ B) (C -ᵥ B) = 0)
      — right angle with the non-degeneracy conditions built in
  (¬ LinearIndependent (M := EuclideanSpace ℝ (Fin 2)) ℝ ![A -ᵥ B, C -ᵥ D] ∧ ¬ LinearIndependent (M := EuclideanSpace ℝ (Fin 2)) ℝ ![A -ᵥ D, C -ᵥ B])
      — ABCD is a parallelogram (AB ∥ CD and AD ∥ CB)
  (A ≠ C ∧ B ≠ D)
      — non-degeneracy of a parallelogram ABCD: A != C and B != D
  (A ≠ C ∧ B ≠ D ∧ ¬ LinearIndependent (M := EuclideanSpace ℝ (Fin 2)) ℝ ![A -ᵥ B, C -ᵥ D] ∧ ¬ LinearIndependent (M := EuclideanSpace ℝ (Fin 2)) ℝ ![A -ᵥ D, C -ᵥ B])
      — parallelogram with the non-degeneracy conditions built in
  EuclideanGeometry.Concyclic (P := EuclideanSpace ℝ (Fin 2)) {A, B, C, D}
      — A, B, C, D lie on one circle (no auxiliary centre needed — PREFERRED when the problem does not use the centre)
  (dist A O = dist B O ∧ dist A O = dist C O ∧ dist A O = dist D O)
      — A, B, C, D on a circle centred at O
  Wbtw ℝ A P B
      — P on segment AB, endpoints allowed (i.e. P being A or B allowed)
  Sbtw ℝ A P B
      — P strictly inside segment AB
  P ∈ convexHull ℝ ({P1, ..., Pn} : Set (EuclideanSpace ℝ (Fin 2)))
      — P inside the convex hull of P1..Pn (inside a triangle/quadrilateral when it is convex)
  A ≠ B
      — non-degeneracy of line/segment AB: A != B
  AffineIndependent (P := EuclideanSpace ℝ (Fin 2)) ℝ ![A, B, C]
      — non-degeneracy of triangle ABC (same as noncollinear)
  A ≠ B
      — non-degeneracy when talking about distance from a point to line AB
  (A ≠ B ∧ B ≠ C)
      — non-degeneracy of angle A B C: A != B and B != C
  IsConvexQuad A B C D
      — ABCD is a convex quadrilateral (vertices in cyclic order)
  AffineIndependent (P := EuclideanSpace ℝ (Fin 2)) ℝ ![A, B, C]
      — non-degeneracy of the incircle of ABC: ABC is a genuine triangle
  (r : ℝ) ≠ 0
      — non-degeneracy of a circle of radius r: r != 0
  EuclideanGeometry.Sphere.IsTangent (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) (affineSpan ℝ {A, B})
      — line AB is tangent to circle S

# Real-valued functions

  Dist.dist (α := EuclideanSpace ℝ (Fin 2)) A B
      — distance |AB|
  Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A -ᵥ B) (C -ᵥ D)
      — dot product of vectors AB and CD
  Dist.dist A ((EuclideanGeometry.orthogonalProjection (V := EuclideanSpace ℝ (Fin 2)) (affineSpan ℝ {B, C})) A)
      — distance from point A to line BC
  (|(Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).areaForm (A -ᵥ B) (C -ᵥ B)| / 2)
      — the (unsigned) area of triangle ABC
  (P : EuclideanSpace ℝ (Fin 2)).ofLp 0
      — x-coordinate of a point P
  (P : EuclideanSpace ℝ (Fin 2)).ofLp 1
      — y-coordinate of a point P
  EuclideanGeometry.angle (P := EuclideanSpace ℝ (Fin 2)) A B C
      — the undirected angle ABC, in radians, in [0, pi]
  Real.pi
      — the constant pi (angles are in radians)
  (Real.pi * (a : ℝ) / 180)
      — `a` degrees, converted to radians
  Real.sin a
      — sine (of a radian value, e.g. `sin (angle A B C)`)
  Real.cos a
      — cosine (of a radian value, e.g. `cos (angle A B C)`)
  Real.sqrt a
      — real square root
  (a : ℝ) ^ 2
      — the square of `a`
  |(a : ℝ)|
      — absolute value
  EuclideanGeometry.Sphere.radius (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      — the radius of circle S
  a + b, a - b, a * b, a / b, -a, a ^ N
      — arithmetic operations (N is a natural number constant)

# Rules — follow ALL of them

1. Free points become `(A B C : EuclideanSpace ℝ (Fin 2))` binders; free reals become
   `(r : ℝ)`. You can abbreviate an expression of points as a single name with `let`, such as some
   derived points like `midpoint ℝ A B`, in which case you can write `let M := midpoint ℝ A B`;
   every OTHER derived point (an intersection, a foot of a perpendicular, a point on a
   circle) is introduced as a binder and pinned down with hypotheses (`→`).
2. Write a square as `x ^ 2`
3. Numerals are real numbers; write fractions as `(3 / 4 : ℝ)` when needed.
4. Many geometric identities only hold for non-degenerate configurations, and it is reasonable
   to assume non-degeneracy of a genuine object if the problem mentions the object.
   For example, if "Triangle ABC" is mentioned, it implies
   `AffineIndependent (P := EuclideanSpace ℝ (Fin 2)) ℝ ![A, B, C]`. You may also use
   the variants with non-degenerate conditions in the above listed expressions.
   If a non-degeneracy is required but not implied by the description of the problem,
   state the goal as a disjunction of the original goal and the degeneracy:
   e.g. `<realGoal> ∨ Collinear ℝ {A, B, C}`, where not `Collinear ℝ {A, B, C}`
   is the necessary non-degeneracy while ignored by the problem, so
   `Collinear ℝ {A, B, C}` is the degeneracy. Usually DON'T NEED to prove non-degeneracy
   unless it is EXPLICITLY required to be proved.
5. Encode the STATEMENT only. Do NOT fix coordinates "without loss of
   generality" (that is a proof step), unless the problem literally gives
   coordinates. In such a case, use `!₂[(X : ℝ), Y]`.
6. Angles: `EuclideanGeometry.angle A B C` is the undirected angle ABC in
   radians; `Real.pi`, `Real.sin`, `Real.cos` can be applied to it as usual.
7. For a "find X" problem, compute the numeric answer yourself and state it
   as an equality goal.
8. Name the theorem `problem`. """ + closing + """

# Output format

Return a JSON object with exactly these fields:
  lean     — the complete Lean theorem, as one string (starts with `theorem `)
  answer   — for a "find" problem, the numeric/closed-form answer as a string;
             otherwise null
  comment  — one short sentence on your formalisation choices

# Examples

NL: Let A and B be two points in the plane. Let M be the midpoint of segment AB. Prove that for any point P, PA^2 + PB^2 = 2*PM^2 + 2*MA^2.
Lean:
```
theorem problem (A B P : EuclideanSpace ℝ (Fin 2)) :
    let M := midpoint ℝ A B
    dist P A ^ 2 + dist P B ^ 2 = 2 * dist P M ^ 2 + 2 * dist M A ^ 2 := by
  sorry
```

NL: Let A = (1,1), B = (2,3), C = (4,7). Prove that A, B, C are collinear.
Lean:
```
theorem problem :
    Collinear ℝ {(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)), !₂[(2 : ℝ), 3], !₂[(4 : ℝ), 7]} := by
  sorry
```

NL: Let A = (1, 2) and B = (4, 6). Find the distance AB.
Lean:
```
theorem problem :
    dist (!₂[(1 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) !₂[(4 : ℝ), 6] = 5 := by
  sorry
```

NL: In triangle ABC, let D, E, F be the midpoints of BC, CA, AB. Prove that AD^2 + BE^2 + CF^2 = (3/4)(AB^2 + BC^2 + CA^2).
Lean:
```
theorem problem (A B C : EuclideanSpace ℝ (Fin 2)) :
    let D := midpoint ℝ B C; let E := midpoint ℝ C A; let F := midpoint ℝ A B;
    (dist A D) ^ 2 + (dist B E) ^ 2 + (dist C F) ^ 2 = (3 / 4 : ℝ) * ((dist A B) ^ 2 + (dist B C) ^ 2 + (dist C A) ^ 2) := by
  sorry
```

NL: In a right triangle ABC with the right angle at C, let D be the foot of the altitude from C to AB. Prove that CD^2 = AD * DB.
Lean:
```
theorem problem (A B C D : EuclideanSpace ℝ (Fin 2)) :
    AffineIndependent (P := EuclideanSpace ℝ (Fin 2)) ℝ ![A, B, C] →
    Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A -ᵥ C) (B -ᵥ C) = 0 →
    Collinear ℝ {A, B, D} →
    Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (C -ᵥ D) (A -ᵥ B) = 0 →
    dist C D ^ 2 = dist A D * dist D B := by
  sorry
```

NL: Let AB be a diameter of a circle with center O and let C be a point on the circle other than A and B. Prove that angle ACB is a right angle.
Lean:
```
theorem problem (A B C : EuclideanSpace ℝ (Fin 2)) :
    let O := midpoint ℝ A B;
    A ≠ B →
    dist O C = dist O A →
    C ≠ A →
    C ≠ B →
    EuclideanGeometry.angle (P := EuclideanSpace ℝ (Fin 2)) A C B = Real.pi / 2 := by
  sorry
```

NL: Let ABCD be a cyclic quadrilateral. Let P be the intersection of its diagonals AC and BD. Prove that PA * PC = PB * PD.
Lean:
```
theorem problem (A B C D P : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.Concyclic (P := EuclideanSpace ℝ (Fin 2)) {A, B, C, D} →
    Sbtw ℝ A P C →
    Sbtw ℝ B P D →
    (dist P A) * (dist P C) = (dist P B) * (dist P D) := by
  sorry
```
"""

