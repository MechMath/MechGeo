import GeoTheorem.EuclideanSpace

open Real RealInnerProductSpace EuclideanGeometry

namespace Geo

/-- A point of the DSL is literally a point of the Mathlib Euclidean plane. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-- Build a point from coordinates (`pt a b`; Mathlib's `!₂[a, b]` also works). -/
def pt (a b : ℝ) : Point := !₂[a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl

@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

/-! ## Coordinate lemmas for the ambient Mathlib notions -/

theorem dist_coord (A B : Point) :
    dist A B = Real.sqrt ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, EuclideanSpace.dist_sq_eq', Fin.sum_univ_two]

/-! ## The DSL vocabulary

Same names and argument conventions as `GeoTheorem.Basic`, now over Mathlib points. -/

/-- `AB ∥ CD` (degenerate segments count as parallel, as in `GeoTheorem.Basic`). -/
def isParallel (A B C D : Point) : Prop :=
  ¬ LinearIndependent ℝ ![B - A, D - C]

/-- `AB = CD` as an equality of Mathlib distances. -/
def lengthEq (A B C D : Point) : Prop :=
  dist A B = dist C D

/-- O is equidistant from A and B. -/
def equidistFrom (O A B : Point) : Prop :=
  lengthEq O A O B

/-- Midpoint of `AB` (Mathlib's `midpoint`). -/
noncomputable def mid (A B : Point) : Point :=
  midpoint ℝ A B

/-- Mathlib collinearity of the three points. -/
def collinear (A B C : Point) : Prop :=
  Collinear ℝ ({A, B, C} : Set Point)

def not_collinear (A B C : Point) : Prop :=
  ¬ collinear A B C

def isParallelogram (A B C D : Point) : Prop :=
  isParallel A B C D ∧ isParallel A D B C

/-- `AB ⟂ CD` as vanishing real inner product. -/
def isPerp (A B C D : Point) : Prop :=
  ⟪B - A, D - C⟫ = 0

/-- Right angle at vertex `B` (rays `BA` and `BC` are perpendicular). -/
def isRightAngle (A B C : Point) : Prop :=
  isPerp B A B C

/-- `A ≠ B`, stated Mathlib-natively. -/
def pt_neq (A B : Point) : Prop :=
  A ≠ B

/-- Squared distance. -/
noncomputable def dist_sq (A B : Point) : ℝ :=
  dist A B ^ 2

/-- Twice the signed area of the triangle `PAB` (kept as a polynomial primitive). -/
def cross_area (P A B : Point) : ℝ :=
  (B 0 - A 0) * (A 1 - P 1) - (B 1 - A 1) * (A 0 - P 0)

/-- Squared distance from `P` to the line `P1P2`. -/
noncomputable def dist_sq_to_line (P P1 P2 : Point) : ℝ :=
  cross_area P P1 P2 ^ 2 / dist_sq P1 P2

noncomputable def is_incenter (I A B C : Point) : Prop :=
  dist_sq_to_line I A B = dist_sq_to_line I B C ∧
  dist_sq_to_line I B C = dist_sq_to_line I C A

noncomputable def is_tangent_to_incircle (X X' A B _C I : Point) : Prop :=
  dist_sq_to_line I X X' = dist_sq_to_line I A B

/-- `cos ∠ABC` — the cosine of Mathlib's unoriented angle at `B`. -/
noncomputable def cos_angle (A B C : Point) : ℝ :=
  Real.cos (∠ A B C)

/-- Signed sine of the angle at `B` (positive iff `A`, `C` are counterclockwise
around `B`). NB: Mathlib's unoriented `Real.sin (∠ A B C)` is `|sin_angle A B C|`. -/
noncomputable def sin_angle (A B C : Point) : ℝ :=
  ((A 0 - B 0) * (C 1 - B 1) - (A 1 - B 1) * (C 0 - B 0)) / (dist A B * dist C B)

noncomputable def cos_sum (A B C D E F : Point) : ℝ :=
  cos_angle A B C * cos_angle D E F - sin_angle A B C * sin_angle D E F

noncomputable def sin_sum (A B C D E F : Point) : ℝ :=
  sin_angle A B C * cos_angle D E F + cos_angle A B C * sin_angle D E F

def on_circumcircle (P A B C O : Point) : Prop :=
  lengthEq O P O A ∧ lengthEq O A O B ∧ lengthEq O B O C

/-- Inner product of the rays `BA`, `BC` at vertex `B` (Mathlib inner product). -/
noncomputable def dot_product (B A C : Point) : ℝ :=
  ⟪A - B, C - B⟫

/-- Inner product at vertex `M` (alias kept for `GeoTheorem.Basic` compatibility). -/
noncomputable def scalarproduct (A M B : Point) : ℝ :=
  ⟪A - M, B - M⟫

/-- `B` lies strictly between `A` and `C` (Mathlib's `Sbtw`). -/
def is_between (B A C : Point) : Prop :=
  Sbtw ℝ A B C

def is_incenter_poly (I A B C : Point) : Prop :=
  cross_area I A B ^ 2 * dist_sq B C = cross_area I B C ^ 2 * dist_sq A B ∧
  cross_area I B C ^ 2 * dist_sq C A = cross_area I C A ^ 2 * dist_sq B C

def is_tangent_to_incircle_poly (X X' A B _C I : Point) : Prop :=
  cross_area I X X' ^ 2 * dist_sq A B = cross_area I A B ^ 2 * dist_sq X X'

def cos_eq_neg_cos_poly (A B C D E F : Point) : Prop :=
  let num1 := dist_sq B C + dist_sq A B - dist_sq A C
  let den1_sq := 4 * dist_sq B C * dist_sq A B
  let num2 := dist_sq E F + dist_sq D E - dist_sq D F
  let den2_sq := 4 * dist_sq E F * dist_sq D E
  num1 ^ 2 * den2_sq = num2 ^ 2 * den1_sq

def is_convex_quad (A B C D : Point) : Prop :=
  cross_area A B C < 0 ∧
  cross_area B C D < 0 ∧
  cross_area C D A < 0 ∧
  cross_area D A B < 0

def is_inside_triangle (P A B C : Point) : Prop :=
  cross_area C A B < 0 ∧
  cross_area P A B < 0 ∧
  cross_area P B C < 0 ∧
  cross_area P C A < 0

def is_inside_quad (P A B C D : Point) : Prop :=
  cross_area A B P < 0 ∧
  cross_area B C P < 0 ∧
  cross_area C D P < 0 ∧
  cross_area D A P < 0

/-- ABCDE is a (negatively oriented) convex pentagon. -/
def is_convex_pentagon (A B C D E : Point) : Prop :=
  cross_area A B C < 0 ∧
  cross_area B C D < 0 ∧
  cross_area C D E < 0 ∧
  cross_area D E A < 0 ∧
  cross_area E A B < 0

/-- P lies in the interior of the convex pentagon ABCDE. -/
def is_inside_pentagon (P A B C D E : Point) : Prop :=
  cross_area A B P < 0 ∧
  cross_area B C P < 0 ∧
  cross_area C D P < 0 ∧
  cross_area D E P < 0 ∧
  cross_area E A P < 0

/-- ABCDEF is a (negatively oriented) convex hexagon. -/
def is_convex_hexagon (A B C D E F : Point) : Prop :=
  cross_area A B C < 0 ∧
  cross_area B C D < 0 ∧
  cross_area C D E < 0 ∧
  cross_area D E F < 0 ∧
  cross_area E F A < 0 ∧
  cross_area F A B < 0

/-- Triangle ABC is acute: the dot product of the two edge vectors at each vertex is
strictly positive. Polynomial (no sqrt). -/
def is_acute (A B C : Point) : Prop :=
  dot_product A B C > 0 ∧ dot_product B C A > 0 ∧ dot_product C A B > 0

/-- P and Q lie on the SAME side of line AB (both strictly off it, same orientation). -/
def same_side (P Q A B : Point) : Prop :=
  cross_area P A B * cross_area Q A B > 0

def dist_sq_orig (P : Point) : ℝ := P 0 ^ 2 + P 1 ^ 2

def cross_area3 (P Q R : Point) : ℝ :=
  P 0 * (Q 1 - R 1) - P 1 * (Q 0 - R 0) + (Q 0 * R 1 - R 0 * Q 1)

/-- A, B, C, D are concyclic — the centre-free 4-point cocircularity determinant. -/
def concyclic4 (A B C D : Point) : Prop :=
  dist_sq_orig A * cross_area3 B C D
    - dist_sq_orig B * cross_area3 A C D
    + dist_sq_orig C * cross_area3 A B D
    - dist_sq_orig D * cross_area3 A B C = 0

/-- Oriented incenter: the equal-distance condition plus interiority (excludes the
three excentres). -/
def is_incenter_oriented (I A B C : Point) : Prop :=
  is_incenter_poly I A B C ∧ is_inside_triangle I A B C

/-! ### Constructors (GeoDSL extensions) -/

/-- Centroid of triangle `ABC`. -/
noncomputable def centroid (A B C : Point) : Point :=
  .toLp 2 fun i ↦ (A i + B i + C i) / 3

@[simp] theorem centroid_coord (A B C : Point) (i : Fin 2) :
    centroid A B C i = (A i + B i + C i) / (3 : ℝ) := rfl

/-- Affine interpolation `lerp t A B = A + t • (B - A)` (Mathlib's `lineMap`). -/
noncomputable def lerp (t : ℝ) (A B : Point) : Point :=
  AffineMap.lineMap A B t

theorem lerp_coord (t : ℝ) (A B : Point) (i : Fin 2) :
    lerp t A B i = t * (B i - A i) + A i := by
  unfold lerp
  rw [EuclideanSpace.lineMap_eq]

/-- Point dividing segment `AB` with ratio `AP : PB = m : n`. -/
noncomputable def section_pt (m n : ℝ) (A B : Point) : Point :=
  .toLp 2 fun i ↦ (n * A i + m * B i) / (m + n)

@[simp] theorem section_pt_coord (m n : ℝ) (A B : Point) (i : Fin 2) :
    section_pt m n A B i = (n * A i + m * B i) / (m + n) := rfl

/-! ## Coordinate unfolding lemmas -/

theorem collinear_coord (A B C : Point) :
    collinear A B C ↔ (A 0 - B 0) * (C 1 - B 1) = (A 1 - B 1) * (C 0 - B 0) := by
  unfold collinear
  exact EuclideanSpace.collinear_iff'

theorem not_collinear_coord (A B C : Point) :
    not_collinear A B C ↔ (A 0 - B 0) * (C 1 - B 1) ≠ (A 1 - B 1) * (C 0 - B 0) := by
  unfold not_collinear
  rw [collinear_coord]

theorem lengthEq_coord (A B C D : Point) :
    lengthEq A B C D ↔
      (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = (C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2 := by
  unfold lengthEq
  rw [EuclideanSpace.dist_eq_iff]
  simp only [Fin.sum_univ_two]

theorem dist_sq_coord (A B : Point) :
    dist_sq A B = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
  unfold dist_sq
  rw [EuclideanSpace.dist_sq_eq', Fin.sum_univ_two]

theorem pt_neq_coord (A B : Point) :
    pt_neq A B ↔ (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 ≠ (0 : ℝ) := by
  rw [show (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = dist A B ^ 2 by
    rw [EuclideanSpace.dist_sq_eq', Fin.sum_univ_two]]
  unfold pt_neq
  simp [pow_eq_zero_iff, dist_eq_zero]

theorem isPerp_coord (A B C D : Point) :
    isPerp A B C D ↔
      (B 0 - A 0) * (D 0 - C 0) + (B 1 - A 1) * (D 1 - C 1) = (0 : ℝ) := by
  unfold isPerp
  rw [EuclideanSpace.inner_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  constructor <;> intro h <;> linear_combination h

theorem dot_product_coord (B A C : Point) :
    dot_product B A C = (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) := by
  unfold dot_product
  rw [EuclideanSpace.inner_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  ring

theorem scalarproduct_coord (A M B : Point) :
    scalarproduct A M B = (A 0 - M 0) * (B 0 - M 0) + (A 1 - M 1) * (B 1 - M 1) := by
  unfold scalarproduct
  rw [EuclideanSpace.inner_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  ring

theorem isParallel_coord (A B C D : Point) :
    isParallel A B C D ↔ (B 0 - A 0) * (D 1 - C 1) = (B 1 - A 1) * (D 0 - C 0) := by
  unfold isParallel
  rw [EuclideanSpace.linearIndependent_iff']
  simp only [PiLp.sub_apply, not_ne_iff]

theorem mid_coord (A B : Point) (i : Fin 2) :
    mid A B i = (A i + B i) / (2 : ℝ) := by
  unfold mid
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- `cos_angle` through the inner product (Mathlib's `InnerProductGeometry.cos_angle`). -/
theorem cos_angle_eq (A B C : Point) :
    cos_angle A B C = ⟪A - B, C - B⟫ / (dist A B * dist C B) := by
  simp only [cos_angle, EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
    vsub_eq_sub, dist_eq_norm]

/-- `cos_angle` in coordinates — exactly the law-of-cosines formula of
`GeoTheorem.Basic.cos_angle`. -/
theorem cos_angle_coord (A B C : Point) :
    cos_angle A B C =
      ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 + ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2)
          - ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2)) /
        ((2 : ℝ) * Real.sqrt ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) *
          Real.sqrt ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2)) := by
  rw [cos_angle_eq, EuclideanSpace.inner_eq, Fin.sum_univ_two, dist_coord, dist_coord]
  simp only [PiLp.sub_apply]
  rw [show (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 + ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2)
      - ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2)
      = 2 * ((C 0 - B 0) * (A 0 - B 0) + (C 1 - B 1) * (A 1 - B 1)) by ring]
  rw [mul_assoc, mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]
  rw [mul_comm (Real.sqrt ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2))]

theorem sin_angle_coord (A B C : Point) :
    sin_angle A B C =
      ((A 0 - B 0) * (C 1 - B 1) - (A 1 - B 1) * (C 0 - B 0)) /
        (Real.sqrt ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) *
          Real.sqrt ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2)) := by
  unfold sin_angle
  rw [dist_coord, dist_coord]

/-! ## Bridges between the DSL and further Mathlib API -/

/-- Strict betweenness ⟺ collinear with obtuse (straight) vertex — links `Sbtw` to the
polynomial characterisation used by `GeoTheorem.Basic.is_between`. -/
theorem is_between_iff (B A C : Point) :
    is_between B A C ↔ collinear A B C ∧ ⟪A - B, C - B⟫ < 0 := by
  unfold is_between collinear
  constructor
  · intro h
    refine ⟨h.wbtw.collinear, ?_⟩
    have hA : A - B ≠ 0 := sub_ne_zero.mpr h.ne_left.symm
    have hC : C - B ≠ 0 := sub_ne_zero.mpr h.ne_right.symm
    have hpi : InnerProductGeometry.angle (A - B) (C - B) = π := by
      have := EuclideanGeometry.angle_eq_pi_iff_sbtw.mpr h
      simpa [EuclideanGeometry.angle, vsub_eq_sub] using this
    have hinner :=
      (InnerProductGeometry.inner_eq_neg_mul_norm_iff_angle_eq_pi hA hC).mpr hpi
    have hpos := mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hC)
    rw [hinner]
    linarith
  · rintro ⟨hcol, hinner⟩
    have hA : A - B ≠ 0 := by
      rintro h0
      rw [h0, inner_zero_left] at hinner
      exact lt_irrefl 0 hinner
    have hC : C - B ≠ 0 := by
      rintro h0
      rw [h0, inner_zero_right] at hinner
      exact lt_irrefl 0 hinner
    have habs := EuclideanGeometry.collinear_iff_abs_inner_eq_dist_mul_dist.mp hcol
    rw [vsub_eq_sub, vsub_eq_sub, dist_eq_norm, dist_eq_norm, abs_of_neg hinner] at habs
    have heq : ⟪A - B, C - B⟫ = -(‖A - B‖ * ‖C - B‖) := by linarith
    rw [← EuclideanGeometry.angle_eq_pi_iff_sbtw]
    have hpi := (InnerProductGeometry.inner_eq_neg_mul_norm_iff_angle_eq_pi hA hC).mp heq
    simpa [EuclideanGeometry.angle, vsub_eq_sub] using hpi

/-- `is_between` in coordinates — the polynomial form of `GeoTheorem.Basic.is_between`. -/
theorem is_between_coord (B A C : Point) :
    is_between B A C ↔
      (A 0 - B 0) * (C 1 - B 1) = (A 1 - B 1) * (C 0 - B 0) ∧
      (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) < (0 : ℝ) := by
  rw [is_between_iff, collinear_coord, EuclideanSpace.inner_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith [h2]⟩

end Geo

namespace Geo

/-! ## Raw-Mathlib restatements

The pipeline emits statements in bare Mathlib vocabulary (`Collinear ℝ {A, B, C}`,
`dist`, `midpoint ℝ`, `⬝ᵥ`, `Sbtw ℝ`, `Real.cos (∠ A B C)`, `A ≠ B`, …) over
`EuclideanSpace ℝ (Fin 2)` binders — no `Geo` wrapper in sight. These lemmas give
`geo_algebraize` coordinate unfoldings for those raw forms (each is the
corresponding `Geo` lemma transported along a `rfl`-definition). -/

/-- Point equality, coordinatewise (replaces `PiLp.ext_iff` + `Fin.forall_fin_two`
in the algebraization set, so that `≠` can get the sum-of-squares form below
without a rewrite-order race). -/
theorem point_eq_coord (A B : Point) : A = B ↔ A 0 = B 0 ∧ A 1 = B 1 := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]

/-- Point distinctness as a polynomial (sum-of-squares) disequality. -/
theorem point_ne_coord (A B : Point) :
    A ≠ B ↔ (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 ≠ (0 : ℝ) :=
  pt_neq_coord A B

theorem midpoint_coord (A B : Point) (i : Fin 2) :
    midpoint ℝ A B i = (A i + B i) / (2 : ℝ) :=
  mid_coord A B i

theorem sbtw_coord (A B C : Point) :
    Sbtw ℝ A B C ↔
      (A 0 - B 0) * (C 1 - B 1) = (A 1 - B 1) * (C 0 - B 0) ∧
      (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) < (0 : ℝ) :=
  is_between_coord B A C

theorem cos_angle_coord' (A B C : Point) :
    Real.cos (∠ A B C) =
      ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 + ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2)
          - ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2)) /
        ((2 : ℝ) * Real.sqrt ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) *
          Real.sqrt ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2)) :=
  cos_angle_coord A B C

theorem dist_sq_coord' (A B : Point) :
    dist A B ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 :=
  dist_sq_coord A B

/-- `noncollinear` in the dsl-mathlib grammar elaborates to
`AffineIndependent ℝ ![A, B, C]`; bridge it to `Collinear` so the
`EuclideanSpace.collinear_iff'` unfolding applies. -/
theorem affine_independent_not_collinear (A B C : Point) :
    AffineIndependent ℝ ![A, B, C] ↔ ¬ Collinear ℝ {A, B, C} :=
  affineIndependent_iff_not_collinear_set

/-- The dsl-mathlib `centroid A B C` elaborates to `Finset.centroid` over
`![A, B, C]`; identify it with the coordinatewise `Geo.centroid`. -/
theorem finset_centroid_eq (A B C : Point) :
    Finset.centroid ℝ (Finset.univ (α := Fin 3)) ![A, B, C] =
      Geo.centroid A B C := by
  apply PiLp.ext
  intro i
  rw [Finset.centroid_def,
      Finset.affineCombination_apply,
      Finset.weightedVSubOfPoint_apply]
  simp [Finset.centroidWeights, Fin.sum_univ_three, Geo.centroid]
  ring

/-! ## Opaque coordinate projections

`grind`'s algebraic module is unreliable on `WithLp.ofLp P i` atoms (it misses
trivially-in-ideal goals that `ring`/`linear_combination` — which compare atoms
up to defeq — close instantly). `geo_algebraize` therefore finishes by
normalising every coordinate to the plain constant applications `px P` / `py P`. -/

def px (P : Point) : ℝ := P 0

def py (P : Point) : ℝ := P 1

theorem px_eq (P : Point) : P 0 = px P := rfl

theorem py_eq (P : Point) : P 1 = py P := rfl

end Geo

/-! ## Tactics -/

/-- Unfold `Geo` DSL predicates to their Mathlib-level meaning (`Collinear ℝ`, `dist`,
`midpoint`, `Sbtw`, inner products, `EuclideanGeometry.angle`, …) so the Mathlib API can
be applied directly. -/
macro "geo_unfold" : tactic => `(tactic|
  simp only [Geo.not_collinear, Geo.collinear, Geo.mid, Geo.lengthEq, Geo.equidistFrom,
    Geo.isRightAngle, Geo.isPerp, Geo.isParallel, Geo.isParallelogram, Geo.pt_neq,
    Geo.is_between, Geo.on_circumcircle, Geo.dot_product, Geo.scalarproduct, Geo.dist_sq,
    Geo.cos_angle, Geo.lerp, Geo.centroid, Geo.section_pt, Geo.isRightAngle] at *)

/-- Turn a statement in raw Mathlib vocabulary over `EuclideanSpace ℝ (Fin 2)`
(`Collinear ℝ {A, B, C}`, `dist`, `midpoint ℝ`, `⬝ᵥ`, `Sbtw ℝ`,
`Real.cos (∠ A B C)`, `A = B` / `A ≠ B`, …) — or in the `Geo` helper vocabulary —
plus its context into pure polynomial arithmetic over the opaque coordinates
`Geo.px P`, `Geo.py P`, ready for `grind` / `nlinarith` / `polyrith`. -/
macro "geo_algebraize" : tactic => `(tactic|
  simp +zetaDelta only [
    -- raw Mathlib predicates → coordinates
    Geo.affine_independent_not_collinear, Geo.finset_centroid_eq,
    EuclideanSpace.collinear_iff', EuclideanSpace.linearIndependent_iff',
    EuclideanSpace.inner_eq,
    EuclideanSpace.dist_eq_iff, Geo.dist_sq_coord', Geo.point_ne_coord,
    Geo.point_eq_coord, Geo.midpoint_coord, Geo.sbtw_coord, Geo.cos_angle_coord',
    dotProduct, EuclideanSpace.lineMap_eq, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    -- Geo helper vocabulary → coordinates
    Geo.collinear_coord, Geo.not_collinear_coord, Geo.lengthEq_coord, Geo.equidistFrom,
    Geo.isRightAngle, Geo.isPerp_coord, Geo.isParallel_coord, Geo.isParallelogram,
    Geo.pt_neq_coord, Geo.is_between_coord, Geo.on_circumcircle, Geo.dot_product_coord,
    Geo.scalarproduct_coord, Geo.dist_sq_coord, Geo.mid_coord, Geo.centroid_coord,
    Geo.lerp_coord, Geo.section_pt_coord, Geo.cos_angle_coord, Geo.sin_angle_coord,
    Geo.cos_sum, Geo.sin_sum, Geo.cross_area, Geo.dist_sq_to_line, Geo.is_incenter,
    Geo.is_tangent_to_incircle, Geo.is_incenter_poly, Geo.is_tangent_to_incircle_poly,
    Geo.cos_eq_neg_cos_poly, Geo.is_convex_quad, Geo.is_inside_triangle,
    Geo.is_inside_quad, Geo.is_convex_pentagon, Geo.is_inside_pentagon,
    Geo.is_convex_hexagon, Geo.is_acute, Geo.same_side, Geo.concyclic4,
    Geo.dist_sq_orig, Geo.cross_area3, Geo.is_incenter_oriented,
    Geo.pt_zero, Geo.pt_one,
    -- structure plumbing
    Fin.forall_fin_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    Fin.sum_univ_two,
    -- housekeeping
    Fin.isValue, smul_eq_mul, vsub_eq_sub,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at *
  <;> try simp only [Geo.px_eq, Geo.py_eq] at *)
