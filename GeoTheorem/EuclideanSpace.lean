import Mathlib

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩

def IsConvexQuad (A B C D : EuclideanSpace ℝ (Fin 2)) :=
  (((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (A -ᵥ B) (C -ᵥ B)).sign = -1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (B -ᵥ C) (D -ᵥ C)).sign = -1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (C -ᵥ D) (A -ᵥ D)).sign = -1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (D -ᵥ A) (B -ᵥ A)).sign = -1) ∨
  (((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (A -ᵥ B) (C -ᵥ B)).sign = 1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (B -ᵥ C) (D -ᵥ C)).sign = 1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (C -ᵥ D) (A -ᵥ D)).sign = 1 ∧
  ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (D -ᵥ A) (B -ᵥ A)).sign = 1)

-- variable {N : Type*} [Fintype N]

open Affine RealInnerProductSpace

-- (v4.29 option `backward.isDefEq.respectTransparency` not present on v4.27)

lemma EuclideanSpace.lineMap_eq {N : Type*} [Field K] {p₁ p₂ : EuclideanSpace K N} {c : K} :
    AffineMap.lineMap p₁ p₂ c = .toLp 2 fun i ↦ c * (p₂ i - p₁ i) + p₁ i := rfl

lemma EuclideanGeometry.collinear_iff_abs_inner_eq_dist_mul_dist {V : Type*} {P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {p₁ p₂ p₃ : P} : Collinear ℝ {p₁, p₂, p₃} ↔
      |⟪p₁ -ᵥ p₂, p₃ -ᵥ p₂⟫| = dist p₁ p₂ * dist p₃ p₂ := by
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi,
    NormedAddTorsor.dist_eq_norm', NormedAddTorsor.dist_eq_norm']
  unfold EuclideanGeometry.angle
  by_cases! hp : p₁ = p₂ ∨ p₃ = p₂
  · rcases hp with (rfl | rfl) <;> simp
  have hp' := by rwa [← vsub_ne_zero, ← vsub_ne_zero (p := p₃)] at hp
  rw [← InnerProductGeometry.inner_eq_neg_mul_norm_iff_angle_eq_pi hp'.1 hp'.2,
    ← InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero hp'.1 hp'.2,
    ← (abs_eq_self (a := ‖p₁ -ᵥ p₂‖ * ‖p₃ -ᵥ p₂‖)).mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    abs_eq_abs]
  · simp [hp]

lemma EuclideanSpace.dist_sq_eq' {N : Type*} [Fintype N] {p₁ p₂ : EuclideanSpace ℝ N} :
    dist p₁ p₂ ^ 2 = ∑ i, (p₁ i - p₂ i) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]

lemma EuclideanSpace.dist_eq_iff {N : Type*} [Fintype N] {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ N} :
    dist p₁ p₂ = dist p₃ p₄ ↔ ∑ i, (p₁ i - p₂ i) ^ 2  = ∑ i, (p₃ i - p₄ i) ^ 2 := by
  simp [← EuclideanSpace.dist_sq_eq']

lemma EuclideanSpace.norm_sq_eq' {N : Type*} [Fintype N] {p : EuclideanSpace ℝ N} :
    norm p ^ 2 = ∑ i, p i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

lemma EuclideanSpace.norm_eq_iff' {N : Type*} [Fintype N] {p₁ p₂ : EuclideanSpace ℝ N} :
    norm p₁ = norm p₂ ↔ ∑ i, p₁ i ^ 2  = ∑ i, p₂ i ^ 2 := by
  simp [← EuclideanSpace.norm_sq_eq']


lemma EuclideanSpace.inner_eq {N : Type*} [Fintype N] {l₁ l₂ : EuclideanSpace ℝ N} :
    ⟪l₁, l₂⟫ = ∑ i, l₂ i * l₁ i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rfl

lemma EuclideanGeometry.collinear_iff_sq_inner_eq_sq_dist_mul_sq_dist {V : Type*} {P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {p₁ p₂ p₃ : P} : Collinear ℝ {p₁, p₂, p₃} ↔
      (⟪p₁ -ᵥ p₂, p₃ -ᵥ p₂⟫) ^ 2 = dist p₁ p₂ ^ 2 * dist p₃ p₂ ^ 2 := by
  simp [EuclideanGeometry.collinear_iff_abs_inner_eq_dist_mul_dist,
    ← mul_pow, sq_eq_sq_iff_abs_eq_abs]

lemma EuclideanSpace.collinear_iff {N : Type*} [Fintype N]
    {p₁ p₂ p₃ : EuclideanSpace ℝ N} :
    Collinear ℝ {p₁, p₂, p₃} ↔
      (∑ i, (p₃ i - p₂ i) * (p₁ i - p₂ i)) ^ 2 =
        (∑ i, (p₁ i - p₂ i) ^ 2) * ∑ i, (p₃ i - p₂ i) ^ 2 := by
  simp [EuclideanGeometry.collinear_iff_sq_inner_eq_sq_dist_mul_sq_dist, EuclideanSpace.dist_sq_eq',
    EuclideanSpace.inner_eq]

lemma EuclideanSpace.collinear_iff'
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} :
    Collinear ℝ {p₁, p₂, p₃} ↔
      (p₁ 0 - p₂ 0) * (p₃ 1 - p₂ 1) = (p₁ 1 - p₂ 1) * (p₃ 0 - p₂ 0) := by
  simp [EuclideanSpace.collinear_iff]
  grind

lemma EuclideanSpace.linearIndependent_iff {N : Type*} [Fintype N]
    {p₁ p₂ : EuclideanSpace ℝ N} :
    LinearIndependent ℝ ![p₁, p₂] ↔
      (∑ i, p₂ i * p₁ i) ^ 2 ≠ (∑ i, p₁ i ^ 2) * (∑ i, p₂ i ^ 2) := by
  convert_to
    LinearIndependent ℝ (fun (i : {i : Fin 3 // i ≠ 2}) ↦ ![p₁, p₂, 0] i -ᵥ ![p₁, p₂, 0] 2) ↔ _
  · rw [linearIndependent_equiv' (ι := Fin 2)]
    · apply Equiv.ofBijective
        fun i ↦ ⟨⟨i.val, Nat.lt_add_left _ i.prop⟩, by simp [Fin.ext_iff, Nat.ne_of_lt i.prop]⟩
      constructor
      · intro x y h
        simpa [Fin.ext_iff] using h
      · intro x
        refine ⟨⟨x.val, ?_⟩, rfl⟩
        apply Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.val.prop)
        simpa [Fin.ext_iff] using x.prop
    ext i
    fin_cases i <;> simp
  rw [← affineIndependent_iff_linearIndependent_vsub, affineIndependent_iff_not_collinear_set,
    Set.pair_comm, EuclideanSpace.collinear_iff]
  simp

lemma EuclideanSpace.linearIndependent_iff' {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} :
    LinearIndependent ℝ ![p₁, p₂] ↔ p₁ 0 * p₂ 1 ≠ p₁ 1 * p₂ 0 := by
  simp [EuclideanSpace.linearIndependent_iff]
  grind

lemma AffineSubspace.affineSpan_pair_parallel_iff_eq_or_ne_and_not_linearIndependent {V P R : Type*}
    [DivisionRing R] [AddCommGroup V] [AffineSpace V P] [Module R V] {p₁ p₂ p₃ p₄ : P} :
      (affineSpan R {p₁, p₂}).Parallel (affineSpan R {p₃, p₄}) ↔
      (p₁ = p₂ ∧ p₃ = p₄) ∨
      (p₁ ≠ p₂ ∧ p₃ ≠ p₄ ∧ ¬ LinearIndependent R ![p₂ -ᵥ p₁, p₄ -ᵥ p₃])
      := by
  rw [AffineSubspace.parallel_comm,
    AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul]
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz]
    by_cases h : p₁ = p₂
    · subst h
      simp_all [eq_comm (a := (0 : V)), vsub_eq_zero_iff_eq]
    have h' := by rwa [← vsub_eq_zero_iff_eq] at h
    rw [LinearIndependent.pair_iff' (by simp [ne_comm.mp <| vsub_ne_zero.mp h']), not_forall_not]
    simp [hz, h]
    constructor
    · intro rfl
      simp [Units.smul_def, ne_comm.mp h] at hz
    · exact ⟨z, hz⟩
  rintro (⟨rfl, rfl⟩ | ⟨hx12, hx34, h⟩)
  · simp
  rw [LinearIndependent.pair_iff' (by simp [ne_comm.mp hx12]), not_forall_not] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨Units.mk0 z ?_, hz⟩
  by_contra! rfl
  rw [eq_comm, zero_smul, vsub_eq_zero_iff_eq] at hz
  simp [hz] at hx34

theorem AffineEquiv.collinear_iff {k : Type*} {V : Type*} {P : Type*} [DivisionRing k]
    [AddCommGroup V] [Module k V] [AffineSpace V P] {V₂ : Type*} {P₂ : Type*} [AddCommGroup V₂]
    [Module k V₂] [AffineSpace V₂ P₂] {p₁ p₂ p₃ : P} (e : P ≃ᵃ[k] P₂) :
    Collinear k {e p₁, e p₂, e p₃} ↔ Collinear k {p₁, p₂, p₃} := by
  rw [collinear_iff_not_affineIndependent_set, collinear_iff_not_affineIndependent_set, not_iff_not]
  convert e.affineIndependent_iff
  ext n; fin_cases n <;> rfl
