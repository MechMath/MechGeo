import GeoTheorem.Basic

/-!
# WLOG gauge-fixing for coordinate geometry

A reusable "without loss of generality" kernel: every GeoIR predicate
(`dist_sq`, `collinear`, `isPerp`, `equidistFrom`, `cross_area`/`sarea`) is a
polynomial in the coordinate *differences*, hence invariant — up to a positive
scale factor `k = dist_sq P0 P1` — under the similarity `gmap P0 P1` that sends
the chosen anchor pair `P0 ↦ (0,0)`, `P1 ↦ (k, 0)`.

`gmap` is deliberately **sqrt-free** (an *unnormalised* rotation), so every
invariance lemma closes by `ring`. The scale factor cancels in every
*equality* / *sign* predicate, which is why an LLM may "set coordinates"
(`A = origin`, `B` on the x-axis) and a CAS certificate proved in those gauged
coordinates lifts back to the general statement.
-/

namespace GeoWlog

/-- Sqrt-free gauge map: translate by `-P0`, then apply the unnormalised
    rotation by `(P1 - P0)`. Sends `P0 ↦ (0,0)` and `P1 ↦ (dist_sq P0 P1, 0)`. -/
def gmap (P0 P1 P : Point) : Point :=
  { x := (P1.x - P0.x) * (P.x - P0.x) + (P1.y - P0.y) * (P.y - P0.y),
    y := -(P1.y - P0.y) * (P.x - P0.x) + (P1.x - P0.x) * (P.y - P0.y) }

@[simp] lemma gmap_fst (P0 P1 P : Point) :
    (gmap P0 P1 P).x = (P1.x - P0.x) * (P.x - P0.x) + (P1.y - P0.y) * (P.y - P0.y) := rfl

@[simp] lemma gmap_snd (P0 P1 P : Point) :
    (gmap P0 P1 P).y = -(P1.y - P0.y) * (P.x - P0.x) + (P1.x - P0.x) * (P.y - P0.y) := rfl

/-- The anchor lands at the origin. -/
@[simp] lemma gmap_anchor0 (P0 P1 : Point) : gmap P0 P1 P0 = ⟨0, 0⟩ := by
  apply Point.ext <;> simp

/-- The second anchor lands on the positive x-axis at `(k, 0)`, `k = dist_sq P0 P1`. -/
lemma gmap_anchor1 (P0 P1 : Point) : gmap P0 P1 P1 = ⟨dist_sq P0 P1, 0⟩ := by
  apply Point.ext <;> simp [dist_sq] <;> ring

/-- The conformal factor `k = dist_sq P0 P1` is nonneg, and positive iff `P0 ≠ P1`. -/
lemma dist_sq_anchor_pos (P0 P1 : Point) (h : ¬ (P0.x = P1.x ∧ P0.y = P1.y)) :
    dist_sq P0 P1 ≠ 0 := by
  simp only [dist_sq]
  intro hk
  apply h
  constructor <;> nlinarith [sq_nonneg (P1.x - P0.x), sq_nonneg (P1.y - P0.y)]

-- ## Scaling identities (each closes by `ring`)

/-- `dist_sq` scales by the factor `k`. -/
lemma dist_sq_gmap (P0 P1 X Y : Point) :
    dist_sq (gmap P0 P1 X) (gmap P0 P1 Y) = dist_sq P0 P1 * dist_sq X Y := by
  simp only [dist_sq, gmap_fst, gmap_snd]; ring

/-- `cross_area` (signed area / `sarea`) scales by the factor `k`. -/
lemma cross_area_gmap (P0 P1 X Y Z : Point) :
    cross_area (gmap P0 P1 X) (gmap P0 P1 Y) (gmap P0 P1 Z)
      = dist_sq P0 P1 * cross_area X Y Z := by
  simp only [dist_sq, cross_area, gmap_fst, gmap_snd]; ring

/-- The `collinear` poly scales by `k`. -/
lemma collinear_poly_gmap (P0 P1 A B C : Point) :
    ((gmap P0 P1 B).x - (gmap P0 P1 A).x) * ((gmap P0 P1 C).y - (gmap P0 P1 A).y)
      - ((gmap P0 P1 B).y - (gmap P0 P1 A).y) * ((gmap P0 P1 C).x - (gmap P0 P1 A).x)
      = dist_sq P0 P1 *
        ((B.x - A.x) * (C.y - A.y) - (B.y - A.y) * (C.x - A.x)) := by
  simp only [dist_sq, gmap_fst, gmap_snd]; ring

/-- The `isPerp` poly scales by `k`. -/
lemma isPerp_poly_gmap (P0 P1 A B C D : Point) :
    ((gmap P0 P1 B).x - (gmap P0 P1 A).x) * ((gmap P0 P1 D).x - (gmap P0 P1 C).x)
      + ((gmap P0 P1 B).y - (gmap P0 P1 A).y) * ((gmap P0 P1 D).y - (gmap P0 P1 C).y)
      = dist_sq P0 P1 *
        ((B.x - A.x) * (D.x - C.x) + (B.y - A.y) * (D.y - C.y)) := by
  simp only [dist_sq, gmap_fst, gmap_snd]; ring

-- ## Predicate equivalences (scale factor cancels; need `k ≠ 0`)

lemma dist_sq_eq_gmap_iff (P0 P1 O X Y : Point) (hk : dist_sq P0 P1 ≠ 0) :
    dist_sq (gmap P0 P1 O) (gmap P0 P1 X) = dist_sq (gmap P0 P1 O) (gmap P0 P1 Y)
      ↔ dist_sq O X = dist_sq O Y := by
  rw [dist_sq_gmap, dist_sq_gmap]
  constructor
  · exact fun h => mul_left_cancel₀ hk h
  · intro h; rw [h]

lemma collinear_gmap_iff (P0 P1 A B C : Point) (hk : dist_sq P0 P1 ≠ 0) :
    collinear (gmap P0 P1 A) (gmap P0 P1 B) (gmap P0 P1 C) ↔ collinear A B C := by
  simp only [collinear]
  have e := collinear_poly_gmap P0 P1 A B C
  constructor
  · intro h
    have h0 : dist_sq P0 P1 *
        ((B.x - A.x) * (C.y - A.y) - (B.y - A.y) * (C.x - A.x)) = 0 := by
      rw [← e]; linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact absurd h1 hk
    · linarith
  · intro h
    have h0 : (B.x - A.x) * (C.y - A.y) - (B.y - A.y) * (C.x - A.x) = 0 := by linarith
    have hg : ((gmap P0 P1 B).x - (gmap P0 P1 A).x) * ((gmap P0 P1 C).y - (gmap P0 P1 A).y)
        - ((gmap P0 P1 B).y - (gmap P0 P1 A).y) * ((gmap P0 P1 C).x - (gmap P0 P1 A).x) = 0 := by
      rw [e, h0]; ring
    linarith

lemma isPerp_gmap_iff (P0 P1 A B C D : Point) (hk : dist_sq P0 P1 ≠ 0) :
    isPerp (gmap P0 P1 A) (gmap P0 P1 B) (gmap P0 P1 C) (gmap P0 P1 D)
      ↔ isPerp A B C D := by
  simp only [isPerp]
  have e := isPerp_poly_gmap P0 P1 A B C D
  constructor
  · intro h
    have h0 : dist_sq P0 P1 *
        ((B.x - A.x) * (D.x - C.x) + (B.y - A.y) * (D.y - C.y)) = 0 := by
      rw [← e]; linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact absurd h1 hk
    · linarith
  · intro h
    have h0 : (B.x - A.x) * (D.x - C.x) + (B.y - A.y) * (D.y - C.y) = 0 := by linarith
    have hg : ((gmap P0 P1 B).x - (gmap P0 P1 A).x) * ((gmap P0 P1 D).x - (gmap P0 P1 C).x)
        + ((gmap P0 P1 B).y - (gmap P0 P1 A).y) * ((gmap P0 P1 D).y - (gmap P0 P1 C).y) = 0 := by
      rw [e, h0]; ring
    linarith

lemma equidistFrom_gmap_iff (P0 P1 O A B : Point) (hk : dist_sq P0 P1 ≠ 0) :
    equidistFrom (gmap P0 P1 O) (gmap P0 P1 A) (gmap P0 P1 B) ↔ equidistFrom O A B := by
  simp only [equidistFrom, lengthEq]
  have e1 : ((gmap P0 P1 A).x - (gmap P0 P1 O).x) ^ 2 + ((gmap P0 P1 A).y - (gmap P0 P1 O).y) ^ 2
      = dist_sq P0 P1 * ((A.x - O.x) ^ 2 + (A.y - O.y) ^ 2) := by
    simp only [dist_sq, gmap_fst, gmap_snd]; ring
  have e2 : ((gmap P0 P1 B).x - (gmap P0 P1 O).x) ^ 2 + ((gmap P0 P1 B).y - (gmap P0 P1 O).y) ^ 2
      = dist_sq P0 P1 * ((B.x - O.x) ^ 2 + (B.y - O.y) ^ 2) := by
    simp only [dist_sq, gmap_fst, gmap_snd]; ring
  rw [e1, e2]
  constructor
  · exact fun h => mul_left_cancel₀ hk h
  · intro h; rw [h]

/-!
## Demonstration

The emit layer uses these equivalences to legally "set coordinates": pick the
two anchor points `A B` (e.g. two triangle vertices, `A ≠ B` from a
`noncollinear` hypothesis), then `gmap A B` puts `A` at the origin and `B` on
the x-axis, transports every hypothesis (the `*_gmap_iff` lemmas) and the goal,
and the gauged statement — where a CAS certificate is cheap — implies the
original. The `dist_sq`-equality goal shape of e.g. IMO 2009 P2:
-/

example (A B O P Q : Point) (hAB : ¬ (A.x = B.x ∧ A.y = B.y)) :
    (dist_sq O P = dist_sq O Q)
      ↔ dist_sq (gmap A B O) (gmap A B P) = dist_sq (gmap A B O) (gmap A B Q) :=
  (dist_sq_eq_gmap_iff A B O P Q (dist_sq_anchor_pos A B hAB)).symm

end GeoWlog
