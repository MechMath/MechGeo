import DSLean
import Mathlib

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩

/-!
The `external GeoIR` translation table, targeting **raw Mathlib** over
`EuclideanSpace ℝ (Fin 2)`.

When use this syntax, use parentheses to wrap predicates and values, such as
`((sqrt (1 + 3)) + 1) = 3`. You should not assume the priorities of them.
`+`, `-`, `*`, `/` are exceptions, which follow the usual priorities.

Elaborated statements read like ordinary Mathlib: binders are
`EuclideanSpace ℝ (Fin 2)`, and every predicate with a Mathlib counterpart is
emitted in Mathlib vocabulary (`Collinear ℝ {A, B, C}`, `dist`, `midpoint ℝ`,
`(B -ᵥ A) ⬝ᵥ (D -ᵥ C) = 0`, `Sbtw ℝ`, `Real.cos (∠ A B C)`, `A ≠ B`, …), so the
whole Mathlib API applies to them directly. `euclidean_space_to_algebra`
(GeoTheorem/EuclideanSpaceMacros.lean) them into polynomial coordinate arithmetic.

External-syntax limitation: a grammar metavariable may occur only ONCE in a rule's
right-hand side (`toPattern` creates one fresh blank per occurrence and then
asserts a 1-1 pairing with the rule's variables). Expressions where a
metavariable occurs more than once is therefore wrapped with
`letI NAME' := NAME;` so that the metavariable `NAME` occurs only once.
-/

local macro "affIndep" s:term : term =>
  `(AffineIndependent (P := EuclideanSpace ℝ (Fin 2)) ℝ $s)

def IsConvexQuad (A B C D : EuclideanSpace ℝ (Fin 2)) :=
  (((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (A -ᵥ B) (C -ᵥ B)).sign = -1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (B -ᵥ C) (D -ᵥ C)).sign = -1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (C -ᵥ D) (A -ᵥ D)).sign = -1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (D -ᵥ A) (B -ᵥ A)).sign = -1) ∨
  (((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (A -ᵥ B) (C -ᵥ B)).sign = 1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (B -ᵥ C) (D -ᵥ C)).sign = 1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (C -ᵥ D) (A -ᵥ D)).sign = 1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (D -ᵥ A) (B -ᵥ A)).sign = 1)

external GeoIR (numberCast := @Nat.cast.{0} ℝ Real.instNatCast) where
  -- ── quantifiers and syntactic sugars (continuation-passing on `rest`) (predicates)
  /- `point P; REST`: for all points `P`, it holds `REST`.
    Example: `point A; point B; midpoint A B = midpoint B A` -/
  "point"  $P ";" rest            ==> ∀ P : EuclideanSpace ℝ (Fin 2), rest --
  /- `real R; rest`: for all real number `R`, it holds `REST`.
    Example: `real a; real b; sq (a + b) = sq a + 2 * a * b + sq b` -/
  "real"   $r ";" rest            ==> ∀ r : ℝ, rest --
  /- `let P = VAL; REST`: denote `VAL` as `P`, then it holds `REST`.
    Example: `let a = 2; a + 2 = 4` -/
  "let"    $P "=" pt ";" rest     ==> let P := pt; rest --
  /- `assume H; REST`: assume a hypothesis `H`, then it hold `REST`.
    Example: `point A; point B; assume midpoint A B = A; A = B ` -/
  "assume" h ";" rest             ==> h → rest --
  /- `circle S; REST`: for all circle `S`, it holds `REST` (a predicate about `S`).
    Example: `circle S; circle S'; (S = S') or (center S = center S') or (radius S = radius S')`  -/
  "circle" $S ";" rest            ==>
    ∀ S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)), rest --
  /- `prove G`: a syntactic sugar, denoting the conclusion `G` to be proved.
    Example: `point A; prove (A = A)`  -/
  "prove"  g                      ==> g --

  -- ── point constructors (values of point)
  /- `(X, Y)`: a point with coordinate (`X`, `Y`), where `X` and `Y` are real numbers.
    Example: `(0, 1) != (1, 0)` -/
  "(" x "," y ")"         ==> (!₂[(x : ℝ), (y : ℝ)] : EuclideanSpace ℝ (Fin 2)) --
  /- `midpoint A B`: the midpoint of point `A` and `B`.
    Example: `midpoint (0, 1) (0, 2) = (0, 3 / 2)` -/
  "midpoint" A B                  ==> midpoint (P := EuclideanSpace ℝ (Fin 2)) ℝ A B ; (precedence := 4) --
  /- `centroid A B C`: the centroid of point `A`, `B`, and `C`.
    Example: `point A; point B; point C; centroid A B C = centroid C A B` -/
  "centroid" A B C                ==> Finset.centroid (P := EuclideanSpace ℝ (Fin 2)) ℝ (Finset.univ (α := Fin 3)) ![A, B, C] ; (precedence := 4) --
  /- `lerp t A B`: the point P on line AB s.t. vector AP is t * vector AB.
    Example: `point A; point B; real t; assume t > 0; assume 1 > t; lerp t A B = lerp (1 - t) B A` -/
  "lerp" t A B                    ==> AffineMap.lineMap (P1 := EuclideanSpace ℝ (Fin 2)) A B t ; (precedence := 4) --
  /- `divide A B m n`: the point `P` on line AB s.t. vector AP : vector PB = m : n.
    Example: `point A; point B; real m; real n; assume m > 0; assume n > 0; divide A B m n = divide B A n m` -/
  "divide" A B m n                ==> let m' := m; AffineMap.lineMap (k := ℝ) (P1 := EuclideanSpace ℝ (Fin 2)) A B (m' / (m' + n)) ; (precedence := 4) --

  -- ── predicates about points
  /- `collinear A B C`: `A`, `B`, and `C` are collinear.
    Example: `point A; point B; point A; collinear A B A` -/
  "collinear" A B C               ==> Collinear (P := EuclideanSpace ℝ (Fin 2)) ℝ {A, B, C} --
  /- `collinear A B C`: `A`, `B`, and `C` are not collinear.
    Example: `point A; point B; point C; (not collinear A B C) iff (noncollinear A B C)` -/
  "noncollinear" A B C            ==> affIndep ![A, B, C] --
  /- `parallel A B C D`: line `AB` and `CD` are parallel.
    Example: `point A; point B; point C; point D; (parallel A B C D) iff (parallel C D A B)` -/
  "parallel" A B C D              ==> ¬ LinearIndependent (M := EuclideanSpace ℝ (Fin 2)) ℝ ![A -ᵥ B, C -ᵥ D] --
  /- `nondegenerate_of_parallel A B C D`: A ≠ B ∧ C ≠ D, non-degenerate condition of `parallel A B C D`.
    Example: `point A; point B; not (nondegenerate_of_parallel A B A B)`. -/
  "nondegenerate_of_parallel" A B C D ==> A ≠ B ∧ C ≠ D --
  /- `parallel! A B C D`: line AB and CD are parallel, with non-degenerate condition.
    Example: `point A; point B; point C; point D; (parallel! A B C D) iff ((nondegenerate_of_parallel A B C D) and (parallel A B C D))` -/
  "parallel!" A B C D             ==>
    letI A' := A; letI B' := B; letI C' := C; letI D' := D;
    A' ≠ B' ∧ C' ≠ D' ∧ ¬ LinearIndependent (M := EuclideanSpace ℝ (Fin 2)) ℝ ![A' -ᵥ B', C' -ᵥ D'] --
  /- `perp A B C D`: line AB and CD are perpendicular.
    Example: `perp (0,0) (0,1) (0,3) (1,3)` -/
  "perp" A B C D                  ==> Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A  -ᵥ B) (C -ᵥ D) = 0 --
  /- `perp! A B C D`: line AB and CD are perpendicular, with non-degenerate condition.
    Example: `perp! (0,0) (0,1) (0,3) (1,3)` -/
  "perp!" A B C D                 ==>
    letI A' := A; letI B' := B; letI C' := C; letI D' := D;
    A' ≠ B' ∧ C' ≠ D' ∧ Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A'  -ᵥ B') (C' -ᵥ D') = 0 --
  /- `nondegenerate_of_right_angle A B C`: non-degenerate condition of a right angle ABC, same as the condition of an angle ABC
    Example: `not (nondegenerate_of_right_angle (0,1) (0,1) (0,2))` -/
  "nondegenerate_of_right_angle" A B C ==> letI B' := B; A ≠ B' ∧ C ≠ B' --
  /- `right_angle A B C`: angle ABC is a right angle.
    Example: `right_angle (0,1) (0,0) (2,0)` -/
  "right_angle" A B C             ==> letI B' := B; Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A  -ᵥ B') (C -ᵥ B') = 0 --
  /- `right_angle! A B C`: angle ABC is a right angle, with non-degenerate condition.
    Example: `right_angle! (0,1) (0,0) (2,0)` -/
  "right_angle!" A B C            ==>
    let A' := A; letI B' := B; let C' := C;
    A' ≠ B' ∧ C' ≠ B' ∧ Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A' -ᵥ B') (C' -ᵥ B') = 0 --
  /- `parallelogram A B C D`: ABCD is a parallelogram.
    Example: `parallelogram (0,0) (1,0) (1/2,1) (3/2,1)` -/
  "parallelogram" A B C D         ==> letI A' := A; letI B' := B; letI C' := C; letI D' := D;
    (¬ LinearIndependent ℝ ![A' -ᵥ B', C' -ᵥ D'] ∧ ¬ LinearIndependent ℝ ![A' -ᵥ D', C' -ᵥ B']) --
  /- `nondegenerate_of_parallelogram`: non-degenerate condition of a parallelogram ABCD.
    Example: `nondegenerate_of_parallelogram (0,0) (1,0) (1/2,1) (3/2,1)` -/
  "nondegenerate_of_parallelogram" A B C D ==> A ≠ C ∧ B ≠ D --
  /- `parallelogram! A B C D`: ABCD is a parallelogram, with non-degenerate condition.
    Example: `parallelogram! (0,0) (1,0) (1/2,1) (3/2,1)` -/
  "parallelogram!" A B C D        ==> letI A' := A; letI B' := B; letI C' := C; letI D' := D;
    A' ≠ C' ∧ B' ≠ D' ∧
    ¬ LinearIndependent ℝ ![A' -ᵥ B', C' -ᵥ D'] ∧ ¬ LinearIndependent ℝ ![A' -ᵥ D', C' -ᵥ B'] --
  /- `are A B C D concyclic_with_center O`: `A` `B` `C` `D` are concyclic with center `O`.
    Example: `are (0,0) (1,0) (0,1) (1,1) concyclic_with_center (1/2, 1/2)` -/
  "are" P A B C "concyclic_with_center" O           ==> letI P' := P; letI O' := O;
      (Dist.dist P' O' = Dist.dist A O' ∧ Dist.dist P' O' = Dist.dist B O' ∧
      Dist.dist P' O' = Dist.dist C O') --
  /- `concyclic A B C D`: `A` `B` `C` `D` are concyclic.
    Example: `concyclic (0,0) (1,0) (0,1) (1,1)` -/
  "concyclic" A B C D             ==> EuclideanGeometry.Concyclic (P := EuclideanSpace ℝ (Fin 2)) {A, B, C, D} --
  /- `is A weakly_between B C`: `A` is weakly between B C.
    Example: `is (0,0) weakly_between (0,0) (1,0)` -/
  "is" A "weakly_between" B C                 ==> Wbtw (P := EuclideanSpace ℝ (Fin 2)) ℝ B A C --
  /- `is A strictly_between B C`: `A` is strictly between B C.
    Example: `is (1/2,0) strictly_between (0,0) (1,0)` -/
  "is" A "strictly_between" B C                 ==> Sbtw (P := EuclideanSpace ℝ (Fin 2)) ℝ B A C --
  -- "{" P1 "," P2 "," P3 "}" ==> {P1, P2, P3}
  -- "{" P1 "," P2 "," P3 "," P4 "}" ==> {P1, P2, P3, P4}
  -- "{" P1 "," P2 "," P3 "," P4 "}" ==> {P1, P2, P3, P4}
  /- `is A in_convex_hull P1 P2 ... Pn}`: point A is in the convex hull of {P1, P2, ..., Pn},
    which means A is inside polygon P1 P2 ... Pn if polygon P1 P2 ... Pn is a convex polygon.
    Example: `is (1,1) in_convex_hull (0,0) (2,2) (0,2) (2,0)` -/
  "is" A "in_convex_hull" P1        ==> A ∈ convexHull (E := EuclideanSpace ℝ (Fin 2)) ℝ {P1} --
  "is" A "in_convex_hull" P1 P2       ==> A ∈ convexHull (E := EuclideanSpace ℝ (Fin 2)) ℝ {P1, P2} --
  "is" A "in_convex_hull" P1 P2 P3       ==> A ∈ convexHull (E := EuclideanSpace ℝ (Fin 2)) ℝ {P1, P2, P3} --
  "is" A "in_convex_hull" P1 P2 P3 P4       ==> A ∈ convexHull (E := EuclideanSpace ℝ (Fin 2)) ℝ {P1, P2, P3, P4} --
  "is" A "in_convex_hull" P1 P2 P3 P4 P5      ==> A ∈ convexHull (E := EuclideanSpace ℝ (Fin 2)) ℝ {P1, P2, P3, P4, P5} --
  "is" A "in_convex_hull" P1 P2 P3 P4 P5 P6      ==> A ∈ convexHull (E := EuclideanSpace ℝ (Fin 2)) ℝ {P1, P2, P3, P4, P5, P6} --
  /- `nondegenerate_of_line A B`: non-degenerate condition of a ine or segment A B.
    Example: `point A; point B; (nondegenerate_of_line A B) iff (A != B)` -/
  "nondegenerate_of_line" A B  ==> A ≠ B --
  /- `nondegenerate_of_triangle A B C`: non-degenerate condition of a triangle A B.
    Example: `point A; point B; point C; assume nondegenerate_of_triangle A B C; (triangle_area A B C) != 0 ` -/
  "nondegenerate_of_triangle" A B C ==> affIndep ![A, B, C] --
  /- `triangle_area A B C`: the area of triangle ABC.
    Example: `point A; point B; point C; (triangle_area A B C) = (triangle_area B C A)` -/
  "triangle_area" A B C ==> letI B' := B;
    |(Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).areaForm (A -ᵥ B') (C -ᵥ B')| / 2 --
  /- `convex_quad A B C D`: ABCD is convex.
    Example: `convex_quad (0,0) (1,0) (1,1) (0,1)` -/
  "convex_quad" A B C D           ==> IsConvexQuad A B C D --

  -- ── Sphere
  /- `nondegenerate_of_incircle A B C`: the non-degenerate condition of incircle of ABC, i.e. ABC is a triangle.
    Example: `nondegenerate_of_incircle (0,0) (1,0) (0,1)` -/
  "nondegenerate_of_incircle" A B C ==> affIndep ![A, B, C] --
  /- `circle O r` : the circle with center `O` and radius `r` -/
  "circle" O r   ==>  (⟨O, r⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) ; (precedence := 4)
  /- `nondegenerate_circle r`: non-degenerate condition of a circle with radius `r`, i.e. `r > 0`.
    Example: `real r; (nondegenerate_circle r) iff (r > 0)` -/
  "nondegenerate_circle" r ==> (r : ℝ) ≠ 0
  /- `incircle S of A B C; REST`: denote the incircle of incircle ABC as `S`, and then it satisfies `REST`.
    Example: `incircle S of (0,0) (1,0) (0,1); (radius S) = ((1/2) * 1 * 1 / (1 + 1 + sqrt 2))` -/
  "incircle" $S "of" A B C ";" rest    ==>
    ∀ h : affIndep _, let S := Affine.Simplex.insphere (P := EuclideanSpace ℝ (Fin 2)) ⟨![A, B, C], h⟩; rest --
  /- `center S`: the center of circle S.
    Example: `point O; real r; center (circle O r) = O` -/
  "center" S  ==> EuclideanGeometry.Sphere.center (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) ; (precedence := 4) --
  /- `radius S`: the radius of circle S.
    Example: `point O; real r; radius (circle O r) = r` -/
  "radius" S  ==> EuclideanGeometry.Sphere.radius (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) ; (precedence := 4) --
  /- `is_tangent S A B`: line AB is a tangent line of circle S
    Example: `point A; point B; point C; incircle S of A B C; is_tangent S A B`-/
  "is_tangent" S A B ==>
    EuclideanGeometry.Sphere.IsTangent (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) (affineSpan ℝ {A, B}) --

  -- ── scalar-valued functions
  /- `dist A B`: the distance between point A and B.
    Example: `point A; point B; (dist A B) = (sqrt (sq ((xof A) - (xof B)) + sq ((yof A) - (yof B))))` -/
  "dist" A B                      ==> Dist.dist (α := EuclideanSpace ℝ (Fin 2)) A B --
  /- `dot A B C D`: the inner product of vector AB and CD.
    `point A; point B; point C; point D; (dot A B C D) = (- dot B A C D)`-/
  "dot" A B C D                     ==> Inner.inner (E := EuclideanSpace ℝ (Fin 2)) ℝ (A  -ᵥ B) (C -ᵥ D) --
  /- non-degenerate condition of `dist_line A B`, i.e. `A ≠ B`.
    Example: `point P; point A; point B; (nondegenerate_of_dist_line A B) iff (A != B)` -/
  "nondegenerate_of_dist_line" B C     ==> B ≠ C --
  /- Distance between a point `P` and a line `A` `B`.
    Example: `point P; point A; point B; assume (collinear P A B); (dist_line P A B) = 0` -/
  "dist_line" P A B             ==> letI P' : EuclideanSpace ℝ (Fin 2) := P;
    Dist.dist P' ((EuclideanGeometry.orthogonalProjection (V := EuclideanSpace ℝ (Fin 2)) (affineSpan ℝ {A, B})) P') ; (precedence := 4)--
  /- `xof P`: the x coordinate of point P.
    Example: `real a; real b; (xof (a, b)) = a` -/
  "xof" P                         ==> (P : EuclideanSpace ℝ (Fin 2)).ofLp 0 ; (precedence := 4) --
  /- `yof P`: the y coordinate of point P.
    Example: `real a; real b; (yof (a, b)) = b` -/
  "yof" P                         ==> (P : EuclideanSpace ℝ (Fin 2)).ofLp 1 ; (precedence := 4) --

  -- ── angle and trigonometric
  /- `nondegenerate_of_angle A B C`: an angle ABC is non-degenerate.
    Example: `point A; point B; point C; (nondegenerate_of_angle A B C) iff ((A != B) and (C != B))` -/
  "nondegenerate_of_angle" A B C     ==> letI B' := B; A ≠ B' ∧ B' ≠ C --
  /- `angle A B C`: undirected angle ABC.
    Example: `point A; point B; point C; assume nondegenerate_of_angle A B C; assume right_angle A B C; (angle A B C) = (pi / 2)` -/
  "angle" A B C                   ==> EuclideanGeometry.angle (P := EuclideanSpace ℝ (Fin 2)) A B C --
  /- `pi`: undirected angle ABC, used in radians.
    Example: `(pi / 2) = (degree (45 * 2))` -/
  "pi"                            ==> Real.pi
  /- `degree a`: denote degrees `a`.
    Example: `(sin (degree (45 * 2))) = 1` -/
  "degree" a                      ==> Real.pi * (a : ℝ)/ 180 ; (precedence := 4)
  /- `sin a`: sine of `a`.
    Example: `(sin pi) = 0`. -/
  "sin" a                         ==> Real.sin a ; (precedence := 4) --
  /- `sin a`: cosine of `a`.
    Example: `(cos pi) = (- 1)`. -/
  "cos" a                         ==> Real.cos a ; (precedence := 4)--

  "sqrt" e                ==> Real.sqrt e ; (precedence := 4) --
  a "+" b                 ==> (a : ℝ) + b ; (precedence := 1) --
  a "-" b                 ==> (a : ℝ) - b ; (precedence := 1) --
  a "*" b                 ==> (a : ℝ) * b ; (precedence := 2)--
  a "/" b                 ==> (a : ℝ) / (b : ℝ) ; (precedence := 2) --
  "-" a                 ==> (-a : ℝ) ; (precedence := 4) --
  /- `sq a`: the square of `a`.
    Example: `real a; (sq a) = (a * a)` -/
  "sq" a                  ==> (a : ℝ) ^ 2 ; (precedence := 4)--
  /- `abs a`: the absolute value of `a`.
    Example: `(abs (- 1)) = 1` -/
  "abs" a                 ==> |a| --
  a "=" b                 ==> a = b --
  a "!=" b                ==> a ≠ b --
  a "<" b                 ==> a < b --
  a "<=" b                ==> a ≤ b --
  a ">" b                 ==> a > b --
  a ">=" b                ==> a ≥ b --
  p "and" q               ==> p ∧ q --
  p "or" q                ==> p ∨ q --
  p "iff" q               ==> p ↔ q --
  p "->" q                ==> p → q --
  "not" p                 ==> ¬ p --
  "(" e ")"               ==> e --
