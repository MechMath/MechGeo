import GeoTheorem.EuclideanSpace
import GeoIR.IR.GeoIR

variable {p p₁ p₂ p₃ p₄ A B : EuclideanSpace ℝ (Fin 2)} {a b a' b' t : ℝ} {n : ℕ} {z : ℤ} {i : Fin 2}
variable {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩

/-- The n-gon `f 0` `f 1` ... `f (n - 1)` is strictly convex. -/
def IsConvex {n} (f : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i j : Fin n,
    j ≠ i → j ≠ finRotate n i →
      ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (f (finRotate n i) -ᵥ f i) (f j -ᵥ f i)).sign = 1) ∨
  (∀ i j : Fin n,
    j ≠ i → j ≠ finRotate n i →
      ((PiLp.basisFun 2 ℝ (Fin 2)).orientation.oangle (f (finRotate n i) -ᵥ f i) (f j -ᵥ f i)).sign = -1)

open Inner

-- useful little lemma
lemma sq_add_sq_nonneg : a ^ 2 + b ^ 2 ≥ 0 := add_nonneg (sq_nonneg _) (sq_nonneg _)

-- useful little lemma
lemma sq_add_sq_eq_zero : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, by simp_intro ..⟩
  contrapose! +distrib h
  simp_rw [← sq_pos_iff] at h
  apply ne_of_gt
  rcases h with (h | h)
  · exact add_pos_of_pos_of_nonneg h (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) h

-- useful little lemma
lemma abs_sqrt : |√a| = √a := by simp

lemma norm_eq_sqrt_inner_self : Norm.norm A = √(Inner.inner ℝ A A) := by
  simp

lemma ToPoly.sqrt_sq_add_sq :
    √(a ^ 2 + b ^ 2) = √(a' ^ 2 + b' ^ 2) ↔ a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2 := by
  rw [Real.sqrt_inj sq_add_sq_nonneg sq_add_sq_nonneg]

lemma ToPoly.zero_apply : (0 : EuclideanSpace ℝ (Fin 2)) i = 0:= by simp

lemma ToPoly.apply_zero : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := by simp

lemma ToPoly.apply_one : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := by simp

lemma ToPoly.apply_zero' : ![a, b] 0 = a := by simp

lemma ToPoly.apply_one' : ![a, b] 1 = b := by simp

lemma ToPoly.add_apply : (A + B) i = A i + B i := by simp

lemma ToPoly.sub_apply : (A - B) i = A i - B i := by simp

lemma ToPoly.vsub_apply : (A -ᵥ B) i = A i - B i := by simp

lemma ToPoly.real_smul_apply : (a • A) i = a * A i := by simp

lemma ToPoly.nat_smul_apply : (n • A) i = n * A i := by simp

lemma ToPoly.int_smul_apply : (z • A) i = z * A i := by simp

lemma ToPoly.eq : p₁ = p₂ ↔ p₁ 0 = p₂ 0 ∧ p₁ 1 = p₂ 1 := by simp [PiLp.ext_iff]

-- useful little lemma
lemma ToPoly.eq' : p₁ = p₂ ↔ (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 = 0 := by
  simp [PiLp.ext_iff, sq_add_sq_eq_zero, sub_eq_zero]

lemma ToPoly.eq_zero' : A = 0 ↔ A 0 ^ 2 + A 1 ^ 2 = 0 := by
  simp [PiLp.ext_iff, sq_add_sq_eq_zero]

lemma ToPoly.inner : Inner.inner ℝ A B = B 0 * A 0 + B 1 * A 1 := by
  simp [EuclideanSpace.inner_eq]

lemma ToPoly.norm_sq : Norm.norm A ^ 2 = A 0 ^ 2 + A 1 ^ 2 := by
  simp [EuclideanSpace.norm_eq, Real.sq_sqrt sq_add_sq_nonneg]

lemma ToPoly.norm_eq_norm : Norm.norm A = Norm.norm B ↔ A 0 ^ 2 + A 1 ^ 2 = B 0 ^ 2 + B 1 ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq]

lemma ToPoly.norm_eq_abs : Norm.norm A = |a| ↔ A 0 ^ 2 + A 1 ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.norm_eq, ← abs_sqrt, ← sq_eq_sq_iff_abs_eq_abs]
  simp [Real.sq_sqrt sq_add_sq_nonneg]

-- other lemma
lemma ToPoly.norm_eq_nonneg (ha : a ≥ 0) : Norm.norm A = a ↔ A 0 ^ 2 + A 1 ^ 2 = a ^ 2 := by
  rw [← abs_eq_self.mpr ha]
  simp [ToPoly.norm_eq_abs]

-- other lemma
lemma ToPoly.norm_eq_zero : Norm.norm A = 0 ↔ A = 0 := by simp

lemma ToPoly.norm : Norm.norm A = √(A 0 ^ 2 + A 1 ^ 2) := by
  simp [EuclideanSpace.norm_eq]

lemma ToPoly.lineMap : AffineMap.lineMap p₁ p₂ t = !₂[(1 - t) * p₁ 0 + t * p₂ 0, (1 - t) * p₁ 1 + t * p₂ 1] := by
  simp [AffineMap.lineMap, PiLp.ext_iff]
  grind

lemma ToPoly.not_linearIndependent : ¬ LinearIndependent ℝ ![A, B] ↔ A 0 * B 1 - A 1 * B 0 = 0 := by
  simp [EuclideanSpace.linearIndependent_iff', sub_eq_zero]

lemma ToPoly.linearIndependent : LinearIndependent ℝ ![A, B] ↔ A 0 * B 1 - A 1 * B 0 ≠ 0 := by
  grind [not_linearIndependent]

lemma ToPoly.midpoint : midpoint ℝ p₁ p₂ = (2⁻¹ : ℝ) • (p₁ + p₂) := by
  simp [_root_.midpoint, lineMap, eq]
  grind

lemma ToPoly.centroid : Finset.centroid ℝ Finset.univ ![p₁, p₂, p₃] = (3⁻¹ : ℝ) • (p₁ + p₂ + p₃) := by
  rw [Finset.centroid_def]
  simp [Fin.sum_univ_three]

lemma ToPoly.centroidMass :
    Finset.univ.centerMass (Finset.centroidWeights ℝ Finset.univ) ![p₁, p₂, p₃] = (3⁻¹ : ℝ) • (p₁ + p₂ + p₃) := by
  simpa using ToPoly.centroid

lemma ToPoly.collinear : Collinear ℝ {p₁, p₂, p₃} ↔ ¬ LinearIndependent ℝ ![p₁ - p₂, p₃ - p₂] := by
  simp_rw [EuclideanSpace.collinear_iff', not_linearIndependent, WithLp.ofLp_sub 2, Pi.sub_apply]
  grind

lemma ToPoly.affineIndependent :
    AffineIndependent ℝ ![p₁, p₂, p₃] ↔ LinearIndependent ℝ ![p₁ - p₂, p₃ - p₂] := by
  simpa [affineIndependent_iff_not_collinear, collinear] using LinearIndependent.pair_symm_iff

lemma ToPoly.dist : dist p₁ p₂ = Norm.norm (p₁ -ᵥ p₂) := by simp [dist_eq_norm_vsub]

-- todo: generalize
lemma concyclic_iff_cospherical (s : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.Concyclic s ↔ EuclideanGeometry.Cospherical s := by
  refine ⟨(·.Cospherical), (⟨·, ?_⟩)⟩
  unfold Coplanar
  convert Submodule.rank_le _
  simp [← Module.finrank_eq_rank]

lemma ToPoly.concyclic : EuclideanGeometry.Concyclic {p₁, p₂, p₃, p₄} ↔
    ∃ O : EuclideanSpace ℝ (Fin 2),
      Dist.dist p₁ O = Dist.dist p₂ O ∧ Dist.dist p₂ O = Dist.dist p₃ O ∧ Dist.dist p₃ O = Dist.dist p₄ O ∧
      Dist.dist p₄ O = Dist.dist p₁ O := by
  rw [concyclic_iff_cospherical, EuclideanGeometry.cospherical_def]
  constructor
  · intro ⟨c, r, h⟩
    use c
    grind
  · intro ⟨O, h⟩
    use O, Dist.dist p₁ O
    grind

private lemma mem_affineSpan_pair_direction :
    p₁ -ᵥ p₂ ∈ (affineSpan ℝ {p₁, p₂}).direction := by
  rw [AffineSubspace.vsub_left_mem_direction_iff_mem]
  · exact right_mem_affineSpan_pair ..
  · exact left_mem_affineSpan_pair ..

lemma ToPoly.orthogonalProjection (h : p₁ ≠ p₂) :
    EuclideanGeometry.orthogonalProjection (affineSpan ℝ {p₁, p₂}) p =
      p -ᵥ
        (((p₁ 1 - p₂ 1) * p 0 + (p₂ 0 - p₁ 0) * p 1 + (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0)) / (Dist.dist p₁ p₂ ^ 2)) •
        !₂[(p₁ 1 - p₂ 1), p₂ 0 - p₁ 0] := by
  have perp := EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal (affineSpan ℝ {p₁, p₂}) p
  simp [Submodule.mem_orthogonal, inner] at perp
  specialize perp (p₁ -ᵥ p₂) mem_affineSpan_pair_direction
  simp at perp
  have inline := EuclideanGeometry.orthogonalProjection_mem (s := affineSpan ℝ {p₁, p₂}) p
  apply collinear_insert_of_mem_affineSpan_pair at inline
  simp [EuclideanSpace.collinear_iff'] at inline
  generalize (EuclideanGeometry.orthogonalProjection (affineSpan ℝ {p₁, p₂})) p = o at *
  simp [eq, dist, norm_sq]
  have ne_zero : ((p₁.ofLp 0 - p₂.ofLp 0) ^ 2 + (p₁.ofLp 1 - p₂.ofLp 1) ^ 2) ≠ 0 := eq'.not.mp h
  grind

-- lemma abs_sqrt_eq_sqrt : |√a| = √a := sorry
lemma sq_div_self (h : a ≠ 0) : a ^ 2 / a = a := by grind

lemma ToPoly.dist_orthogonalProjection (h : p₁ ≠ p₂) :
    Dist.dist p (EuclideanGeometry.orthogonalProjection (affineSpan ℝ {p₁, p₂}) p) =
      |((p₁ 1 - p₂ 1) * p 0 + (p₂ 0 - p₁ 0) * p 1 + (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0)) / Dist.dist p₁ p₂| := by
  simp [orthogonalProjection h, dist, norm_sq, norm_eq_abs, mul_pow, ← mul_add,
    sub_sq_comm (p₂ 0) (p₁ 0), div_pow, add_comm ((p₁ 1 - p₂ 1) ^ 2)]
  rw [div_mul, sq_div_self (eq'.not.mp h)]

lemma ToPoly.isTangent (h : p₁ ≠ p₂) :
    EuclideanGeometry.Sphere.IsTangent S (affineSpan ℝ {p₁, p₂}) ↔
      |((p₁.ofLp 1 - p₂.ofLp 1) * S.center.ofLp 0 + (p₂.ofLp 0 - p₁.ofLp 0) * S.center.ofLp 1 +
          (p₁.ofLp 0 * p₂.ofLp 1 - p₁.ofLp 1 * p₂.ofLp 0)) /
        Dist.dist p₁ p₂| = |S.radius| ∧ S.radius ≥ 0 := by
  rw [← EuclideanGeometry.Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent,
    ToPoly.dist_orthogonalProjection h]
  grind

lemma ToPoly.insphere :
    letI T : Affine.Simplex _ _ _ := ⟨![p₁, p₂, p₃], h⟩;
    T.insphere.IsTangent (affineSpan ℝ {p₁, p₂}) ∧
    T.insphere.IsTangent (affineSpan ℝ {p₂, p₃}) ∧
    T.insphere.IsTangent (affineSpan ℝ {p₃, p₁}) := by
  have h0 := Affine.Simplex.isTangentAt_insphere_touchpoint ⟨![p₁, p₂, p₃], h⟩ 0 |>.isTangent
  have h1 := Affine.Simplex.isTangentAt_insphere_touchpoint ⟨![p₁, p₂, p₃], h⟩ 1 |>.isTangent
  have h2 := Affine.Simplex.isTangentAt_insphere_touchpoint ⟨![p₁, p₂, p₃], h⟩ 2 |>.isTangent
  simp [Set.image] at h0 h1 h2
  have h0' : {x | ∃ (a : Fin 3), ¬a = 0 ∧ ![p₁, p₂, p₃] a = x} = {p₂, p₃} := by
    ext
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
    focus
      obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by grind
      all_goals
        simp at ha
        try simp [ha]
    simp
    rintro (rfl | rfl)
    exact ⟨1, by simp⟩
    exact ⟨2, by simp⟩
  have h1' : {x | ∃ (a : Fin 3), ¬a = 1 ∧ ![p₁, p₂, p₃] a = x} = {p₃, p₁} := by
    ext
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
    focus
      obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by grind
      all_goals
        simp at ha
        try simp [ha]
    simp
    rintro (rfl | rfl)
    exact ⟨2, by simp⟩
    exact ⟨0, by simp⟩
  have h2' : {x | ∃ (a : Fin 3), ¬a = 2 ∧ ![p₁, p₂, p₃] a = x} = {p₁, p₂} := by
    ext
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
    focus
      obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by grind
      all_goals
        simp at ha
        try simp [ha]
    simp
    rintro (rfl | rfl)
    exact ⟨0, by simp⟩
    exact ⟨1, by simp⟩
  simp [h0', h1', h2'] at h0 h1 h2
  tauto

lemma ToPoly.angle_eq_pi_div_two : InnerProductGeometry.angle A B = Real.pi / 2 ↔ Inner.inner ℝ A B = 0 :=
  (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two ..).symm

lemma ToPoly.angle_eq_pi_div_two' :
    EuclideanGeometry.angle p₁ p₂ p₃ = Real.pi / 2 ↔ Inner.inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) = 0 :=
  ToPoly.angle_eq_pi_div_two

lemma ToPoly.cos_angle :
    Real.cos (InnerProductGeometry.angle A B) = Inner.inner ℝ A B / (Norm.norm A * Norm.norm B) := by
  rw [InnerProductGeometry.cos_angle]

lemma ToPoly.sin_angle (hA : A ≠ 0) (hB : B ≠ 0) :
    Real.sin (InnerProductGeometry.angle A B) = |A 0 * B 1 - A 1 * B 0| / (Norm.norm A * Norm.norm B) := by
  rw [InnerProductGeometry.sin_angle hA hB, div_left_inj' (by simp [hA, hB])]
  simp_rw [ToPoly.inner]
  convert Real.sqrt_sq_eq_abs _
  ring

lemma ToPoly.cos_angle' :
    Real.cos (EuclideanGeometry.angle p₁ p₂ p₃) =
      Inner.inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) / (Norm.norm (p₁ -ᵥ p₂) * Norm.norm (p₃ -ᵥ p₂)) :=
  ToPoly.cos_angle

lemma ToPoly.sin_angle' (h₁ : p₁ ≠ p₂) (h₃ : p₃ ≠ p₂) :
    Real.sin (EuclideanGeometry.angle p₁ p₂ p₃) =
      |(p₁ -ᵥ p₂) 0 * (p₃ -ᵥ p₂) 1 - (p₁ -ᵥ p₂) 1 * (p₃ -ᵥ p₂) 0| /
      (Norm.norm (p₁ -ᵥ p₂) * Norm.norm (p₃ -ᵥ p₂)) :=
  ToPoly.sin_angle (vsub_eq_zero_iff_eq.not.mpr h₁) (vsub_eq_zero_iff_eq.not.mpr h₃)

private lemma comp_fin2 {f : α → β} (a₁ a₂ : α) : f ∘ ![a₁, a₂] = ![f a₁, f a₂] :=
  (FinVec.map_eq _ _).symm

-- todo: new?
lemma ToPoly.areaForm :
    (Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).areaForm A B = A 0 * B 1 - A 1 * B 0 := by
  -- todo: something can be extracted into some lemmas
  rw [← EuclideanSpace.basisFun_toBasis, Orientation.areaForm_to_volumeForm,
    Orientation.volumeForm_robust _ (EuclideanSpace.basisFun ..) (by simp),
    EuclideanSpace.basisFun_toBasis, PiLp.basisFun_eq_pi_basisFun]
  simp [comp_fin2, ← Matrix.det.eq_1, Matrix.det_fin_two]

lemma ToPoly.areaForm_eq_zero :
    (Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).areaForm A B = 0 ↔
      ¬ LinearIndependent ℝ ![A, B] := by
  simp [areaForm, not_linearIndependent]

lemma ToPoly.sameRay :
    SameRay ℝ A B ↔ ¬ LinearIndependent ℝ ![A, B] ∧ Inner.inner ℝ A B ≥ 0 := by
  simp [← (Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).nonneg_inner_and_areaForm_eq_zero_iff_sameRay,
    areaForm_eq_zero, and_comm]

lemma ToPoly.wbtw : Wbtw ℝ p₁ p p₂ ↔
    ¬ LinearIndependent ℝ ![p₁ - p, p₂ - p] ∧ Inner.inner ℝ (p₁ - p) (p₂ - p) ≤ 0 := by
  simp_rw [wbtw_iff_sameRay_vsub, ToPoly.sameRay, vsub_eq_sub]
  rw [← LinearIndependent.pair_neg_left_iff, ← neg_nonneg, ← inner_neg_left]
  simp

lemma ToPoly.sbtw : Sbtw ℝ p₁ p p₂ ↔
    ¬ LinearIndependent ℝ ![p₁ - p, p₂ - p] ∧ Inner.inner ℝ (p₁ - p) (p₂ - p) < 0 := by
  rw [Sbtw, wbtw, and_assoc]
  apply and_congr_right
  intro h
  constructor
  · intro ⟨h', h1, h2⟩
    apply lt_of_le_of_ne h'
    contrapose! h
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · simp [sub_eq_zero, h1.symm, h2.symm]
    simp [Pairwise, h, real_inner_comm]
  intro h'
  refine ⟨h'.le, ?_, ?_⟩
  all_goals
    contrapose! h' with rfl
    simp

-- todo: new?
lemma ToPoly.sin_oangle :
    ((Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).oangle A B).sin =
    (A 0 * B 1 - A 1 * B 0) / (Norm.norm A * Norm.norm B) := by
  simp [Orientation.oangle, Orientation.kahler, innerₛₗ_apply_apply ℝ A B,
    Complex.sin_arg, ToPoly.areaForm, -Complex.ofReal_mul, -Complex.ofReal_sub,
    Complex.norm_add_mul_I]
  congr
  rw [ToPoly.inner, ToPoly.norm, ToPoly.norm,
    ← Real.sqrt_mul (add_nonneg (sq_nonneg (A 0)) (sq_nonneg (A 1)))]
  ring

lemma ToPoly.oangle_sign_eq_one :
    ((Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).oangle A B).sign = 1 ↔
    (A 0 * B 1 - A 1 * B 0 > 0 ∧ ¬ A = 0 ∧ ¬ B = 0) := by
  simp [Real.Angle.sign, ToPoly.sin_oangle, sign_eq_one_iff, div_pos_iff, mul_pos_iff,
    not_lt_of_ge (norm_nonneg _), not_lt_of_ge (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

lemma ToPoly.oangle_sign_eq_neg_one :
    ((Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).oangle A B).sign = -1 ↔
    (A 0 * B 1 - A 1 * B 0 < 0 ∧ ¬ A = 0 ∧ ¬ B = 0) := by
  simp [Real.Angle.sign, ToPoly.sin_oangle, sign_eq_neg_one_iff, div_neg_iff, mul_pos_iff,
    not_lt_of_ge (norm_nonneg _), not_lt_of_ge (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

lemma ToPoly.oangle_sign_eq_zero :
    ((Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).oangle A B).sign = 0 ↔
    (A 0 * B 1 - A 1 * B 0 = 0 ∨ A = 0 ∨ B = 0) := by
  simp [Real.Angle.sign, ToPoly.sin_oangle, sign_eq_zero_iff]

lemma ToPoly.IsConvexQuad :
    IsConvexQuad p₁ p₂ p₃ p₄ ↔
      (((p₁ -ᵥ p₂) 0 * (p₃ -ᵥ p₂) 1 - (p₁ -ᵥ p₂) 1 * (p₃ -ᵥ p₂) 0 < 0 ∧
      (p₂ -ᵥ p₃) 0 * (p₄ -ᵥ p₃) 1 - (p₂ -ᵥ p₃) 1 * (p₄ -ᵥ p₃) 0 < 0 ∧
      (p₃ -ᵥ p₄) 0 * (p₁ -ᵥ p₄) 1 - (p₃ -ᵥ p₄) 1 * (p₁ -ᵥ p₄) 0 < 0 ∧
      (p₄ -ᵥ p₁) 0 * (p₂ -ᵥ p₁) 1 - (p₄ -ᵥ p₁) 1 * (p₂ -ᵥ p₁) 0 < 0) ∨
      ((p₁ -ᵥ p₂) 0 * (p₃ -ᵥ p₂) 1 - (p₁ -ᵥ p₂) 1 * (p₃ -ᵥ p₂) 0 > 0 ∧
      (p₂ -ᵥ p₃) 0 * (p₄ -ᵥ p₃) 1 - (p₂ -ᵥ p₃) 1 * (p₄ -ᵥ p₃) 0 > 0 ∧
      (p₃ -ᵥ p₄) 0 * (p₁ -ᵥ p₄) 1 - (p₃ -ᵥ p₄) 1 * (p₁ -ᵥ p₄) 0 > 0 ∧
      (p₄ -ᵥ p₁) 0 * (p₂ -ᵥ p₁) 1 - (p₄ -ᵥ p₁) 1 * (p₂ -ᵥ p₁) 0 > 0)) ∧
      p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₃ ≠ p₄ ∧ p₄ ≠ p₁ := by
  simp_rw [_root_.IsConvexQuad, ToPoly.oangle_sign_eq_one,
    ToPoly.oangle_sign_eq_neg_one, vsub_eq_zero_iff_eq]
  grind
