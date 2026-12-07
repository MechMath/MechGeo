import Mathlib

@[ext]
structure Point where
  x : ℝ
  y : ℝ

variable (A B C : Point)

def isParallel (A B C D : Point) : Prop :=
  (B.x - A.x) * (D.y - C.y) = (B.y - A.y) * (D.x - C.x)

def lengthEq (A B C D : Point) : Prop :=
  (B.x - A.x)^2 + (B.y - A.y)^2 = (D.x - C.x)^2 + (D.y - C.y)^2

noncomputable
def mid (A B : Point) : Point :=
  { x := (A.x + B.x) / 2,
    y := (A.y + B.y) / 2 }

def not_collinear (A B D : Point) : Prop :=
  (B.x - A.x) * (D.y - A.y) ≠ (B.y - A.y) * (D.x - A.x)

def isParallelogram (A B C D : Point) : Prop :=
  isParallel A B C D ∧ isParallel A D B C

def isPerp (A B C D : Point) : Prop :=
  (B.x - A.x) * (D.x - C.x) + (B.y - A.y) * (D.y - C.y) = 0

def isRightAngle (A B C : Point) : Prop :=
  isPerp B A B C

def equidistFrom (O A B : Point) : Prop :=
  lengthEq O A O B

noncomputable def dist (A B : Point) : ℝ :=
  Real.sqrt ((B.x - A.x)^2 + (B.y - A.y)^2)

noncomputable def dist_sq_to_line (P P1 P2 : Point) : ℝ :=
  let cross_area := (P2.x - P1.x) * (P1.y - P.y) - (P2.y - P1.y) * (P1.x - P.x)
  let line_len_sq := (P2.x - P1.x)^2 + (P2.y - P1.y)^2
  (cross_area^2) / line_len_sq


noncomputable def is_incenter (I A B C : Point) : Prop :=
  dist_sq_to_line I A B = dist_sq_to_line I B C ∧ dist_sq_to_line I B C = dist_sq_to_line I C A

noncomputable def is_tangent_to_incircle (X X' A B _C I : Point) : Prop :=
  dist_sq_to_line I X X' = dist_sq_to_line I A B

noncomputable def cos_angle (A B C : Point) : ℝ :=
  let a_sq := (C.x - B.x)^2 + (C.y - B.y)^2
  let c_sq := (A.x - B.x)^2 + (A.y - B.y)^2
  let b_sq := (C.x - A.x)^2 + (C.y - A.y)^2
  (a_sq + c_sq - b_sq) / (2 * Real.sqrt a_sq * Real.sqrt c_sq)

noncomputable def sin_angle (A B C : Point) : ℝ :=
  let cross_prod := (A.x - B.x) * (C.y - B.y) - (A.y - B.y) * (C.x - B.x)
  let a_sq := (C.x - B.x)^2 + (C.y - B.y)^2
  let c_sq := (A.x - B.x)^2 + (A.y - B.y)^2
  cross_prod / (Real.sqrt a_sq * Real.sqrt c_sq)

noncomputable def cos_sum (A B C D E F : Point) : ℝ :=
  (cos_angle A B C) * (cos_angle D E F) - (sin_angle A B C) * (sin_angle D E F)

noncomputable def sin_sum (A B C D E F : Point) : ℝ :=
  (sin_angle A B C) * (cos_angle D E F) + (cos_angle A B C) * (sin_angle D E F)

def on_circumcircle (P A B C O : Point) : Prop :=
  lengthEq O P O A ∧ lengthEq O A O B ∧ lengthEq O B O C



def collinear (A B C : Point) : Prop :=
  (B.x - A.x) * (C.y - A.y) = (B.y - A.y) * (C.x - A.x)

def pt_neq (A B : Point) : Prop :=
  (A.x - B.x)^2 + (A.y - B.y)^2 ≠ 0

def dist_sq (A B : Point) : ℝ :=
  (B.x - A.x)^2 + (B.y - A.y)^2

def cross_area (P A B : Point) : ℝ :=
  (B.x - A.x) * (A.y - P.y) - (B.y - A.y) * (A.x - P.x)

def is_incenter_poly (I A B C : Point) : Prop :=
  (cross_area I A B)^2 * (dist_sq B C) = (cross_area I B C)^2 * (dist_sq A B) ∧
  (cross_area I B C)^2 * (dist_sq C A) = (cross_area I C A)^2 * (dist_sq B C)

def is_tangent_to_incircle_poly (X X' A B _C I : Point) : Prop :=
  (cross_area I X X')^2 * (dist_sq A B) = (cross_area I A B)^2 * (dist_sq X X')

def cos_eq_neg_cos_poly (A B C D E F : Point) : Prop :=
  let num1 := dist_sq B C + dist_sq A B - dist_sq A C
  let den1_sq := 4 * dist_sq B C * dist_sq A B
  let num2 := dist_sq E F + dist_sq D E - dist_sq D F
  let den2_sq := 4 * dist_sq E F * dist_sq D E
  num1^2 * den2_sq = num2^2 * den1_sq

def scalarproduct (A M B : Point) : ℝ :=
  (A.x - M.x) * (B.x - M.x) + (A.y - M.y) * (B.y - M.y)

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

noncomputable def dot_product (B A C : Point) : ℝ :=
  (A.x - B.x) * (C.x - B.x) + (A.y - B.y) * (C.y - B.y)

def is_between (B A C : Point) : Prop :=
  collinear A B C ∧
  dot_product B A C < 0

def is_inside_quad (P A B C D : Point) : Prop :=
  cross_area A B P < 0 ∧
  cross_area B C P < 0 ∧
  cross_area C D P < 0 ∧
  cross_area D A P < 0

def is_convex_pentagon (A B C D E : Point) : Prop :=
  cross_area A B C < 0 ∧
  cross_area B C D < 0 ∧
  cross_area C D E < 0 ∧
  cross_area D E A < 0 ∧
  cross_area E A B < 0

def is_inside_pentagon (P A B C D E : Point) : Prop :=
  cross_area A B P < 0 ∧
  cross_area B C P < 0 ∧
  cross_area C D P < 0 ∧
  cross_area D E P < 0 ∧
  cross_area E A P < 0

def is_convex_hexagon (A B C D E F : Point) : Prop :=
  cross_area A B C < 0 ∧
  cross_area B C D < 0 ∧
  cross_area C D E < 0 ∧
  cross_area D E F < 0 ∧
  cross_area E F A < 0 ∧
  cross_area F A B < 0


def is_acute (A B C : Point) : Prop :=
  dot_product A B C > 0 ∧ dot_product B C A > 0 ∧ dot_product C A B > 0


def same_side (P Q A B : Point) : Prop :=
  cross_area P A B * cross_area Q A B > 0


def concyclic4 (A B C D : Point) : Prop :=
  (dist_sq_orig A) * cross_area3 B C D
    - (dist_sq_orig B) * cross_area3 A C D
    + (dist_sq_orig C) * cross_area3 A B D
    - (dist_sq_orig D) * cross_area3 A B C = 0
where
  dist_sq_orig (P : Point) : ℝ := P.x^2 + P.y^2
  cross_area3 (P Q R : Point) : ℝ :=
    P.x * (Q.y - R.y) - P.y * (Q.x - R.x) + (Q.x * R.y - R.x * Q.y)

def is_incenter_oriented (I A B C : Point) : Prop :=
  is_incenter_poly I A B C ∧ is_inside_triangle I A B C

lemma point_neq (P Q : Point) (h : P ≠ Q) : P.x ≠ Q.x ∨ P.y ≠ Q.y := by
  by_contra h_contra
  push_neg at h_contra
  rcases h_contra with ⟨hx, hy⟩
  apply h
  ext
  · exact hx
  · exact hy

noncomputable def centroid (A B C : Point) : Point :=
  { x := (A.x + B.x + C.x) / 3,
    y := (A.y + B.y + C.y) / 3 }

/-- Affine interpolation: `lerp t A B = A + t • (B - A)`. -/
def lerp (t : ℝ) (A B : Point) : Point :=
  { x := A.x + t * (B.x - A.x),
    y := A.y + t * (B.y - A.y) }

/-- Point dividing segment `AB` with ratio `AP : PB = m : n`. -/
noncomputable def section_pt (m n : ℝ) (A B : Point) : Point :=
  { x := (n * A.x + m * B.x) / (m + n),
    y := (n * A.y + m * B.y) / (m + n) }
