import GeoTheorem.EuclideanSpace

lemma comp_fin2 {f : α → β} (a₁ a₂ : α) : f ∘ ![a₁, a₂] = ![f a₁, f a₂] :=
  (FinVec.map_eq _ _).symm

lemma comp_fin3 {f : α → β} (a₁ a₂ a₃ : α) : f ∘ ![a₁, a₂, a₃] = ![f a₁, f a₂, f a₃] :=
  (FinVec.map_eq _ _).symm

lemma comp_fin4 {f : α → β} (a₁ a₂ a₃ a₄ : α) : f ∘ ![a₁, a₂, a₃, a₄] = ![f a₁, f a₂, f a₃, f a₄] :=
  (FinVec.map_eq _ _).symm

macro "to_euclidean_space" repr:term : tactic => `(tactic|
  focus
    simp only [← ($repr).toAffineEquiv.collinear_iff, ← ($repr).inner_map_map, ← ($repr).map_eq_iff,
      ← ($repr).toAffineEquiv.affineIndependent_iff,
      ← ($repr).linearIndependent_iff (hf_inj := ($repr).toLinearEquiv.ker),
      comp_fin2, comp_fin3, comp_fin4,
      show $repr (midpoint ℝ _ _) = _ from ($repr).toAffineEquiv.map_midpoint _ _,
      show $repr (AffineMap.lineMap _ _ _) = _ from ($repr).toAffineEquiv.apply_lineMap _ _ _,
      ← ($repr).norm_map, ← ($repr).dist_map,
      /- other lemmas: -/
      LinearEquiv.coe_coe,
      LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv, vsub_eq_sub, map_sub,
      map_smul, map_add] at *)

macro "euclidean_space_to_algebra" : tactic => `(tactic|
    simp only [PiLp.ext_iff, dotProduct, EuclideanSpace.collinear_iff', EuclideanSpace.inner_eq,
    AffineSubspace.affineSpan_pair_parallel_iff_eq_or_ne_and_not_linearIndependent,
    EuclideanSpace.linearIndependent_iff',
    midpoint, EuclideanSpace.lineMap_eq,
    dist_eq_norm_sub, EuclideanSpace.norm_sq_eq', EuclideanSpace.norm_eq_iff',
    invOf_eq_inv,
    /- other lemmas: -/
    Fin.isValue, vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, ne_eq, not_not,
    Fin.sum_univ_two, Fin.forall_fin_two] at *)

/-- Polynomial closer used with `euclidean_space_to_algebra` (full `grind`; the
bare `grobner` wrapper is unreliable on simp-produced hypotheses). -/
macro "solve_polynomials" : tactic =>
  `(tactic| set_option maxRecDepth 10000 in grind (ringSteps := 10000000))
