import GeoTheorem.ToPoly
/-!
## Convert geometric objects to algebraic expressions

The process to convert geometric objects and expressions to algebraic expressions (mainly equalities and inequalities of polynomials) can be split into two steps:

1. convert derived expressions to basic expressions: the following "Derived" section, the `to_basic` tactic;
2. convert basic expressions to algebraic expressions: the following "Basic" section, the `basic_to_poly` tactic.

The two steps can also done in a single tactic `to_poly`. These three tactics can be call with an extra argument `at POSITION(s)` like `simp`, such as `to_poly at h`

Step 1 and its reverse can also serve as a bridge between different derive expressions.

Every used rules are listed following "Basic" and "Derived" section in case you need to apply a subset of them manually. All of them are in `ToPoly` namespace.

Assume `p p₁ p₂ p₃ p₄ A B : EuclideanSpace ℝ (Fin 2)`,
where `p p₁ p₂ p₃ p₄` are usually points, and `A B` are usually vectors, while not absolutely;
assume reals `a b a' b' t : ℝ`; and assum cycle `S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))`.

A method to convert an expression to another in section "Basic" and "Derived" is de scribed in form

```
`original expression` <- `(the lemma of the equivalence or equality of two sides) (h : extra arguments if needed)` -> `the result` or informal description
```

Tips:
- Don't open `ToPoly` namespace, or there will be some naming conflicts.
- `p.ofLp 0` / `p.ofLp 1`, the 1st/2nd coordinate of `p`, can be written as `p 0` / `p 1`. For simplicity in the following document we write them as `p 0` / `p 1`.

### Basic

`√(a ^ 2 + b ^ 2) = √(a' ^ 2 + b' ^ 2)` <- `ToPoly.sqrt_sq_add_sq` -> `a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2`
`(0 : EuclideanSpace ℝ (Fin 2)) 0)` <- `ToPoly.zero_apply` -> `0`
`(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0` <- `ToPoly.apply_zero` -> `a`
`(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1` <- `ToPoly.apply_one` -> `b`
`![a, b] 0` <- `ToPoly.apply_zero'` -> `a`
`![a, b] 1` <- `ToPoly.apply_one'` -> `b`
`(A + B) i` <- `ToPoly.add_apply` -> `A i + B i`
`(A - B) i` <- `ToPoly.sub_apply` -> `A i - B i`
`(A -ᵥ B) i` <- `ToPoly.vsub_apply` -> `A i - B i`
`(A + B) i` <- `ToPoly.add_apply` -> `A i + B i`
`((a : ℝ) • A) i` <- `ToPoly.real_smul_apply` -> `a * A i`
`((n : ℕ) • A) i` <- `ToPoly.nat_smul_apply` -> `n * A i`
`((z : ℤ) • A) i` <- `ToPoly.int_smul_apply` -> `z * A i`
`A = B` <- `ToPoly.eq` -> `A 0 = B 0 ∧ A 1 = B 1`
`Inner.inner ℝ A B` <- `ToPoly.inner` -> `A 0 * B 0 + A 1 * B 1`
`Norm.norm A = Norm.norm B` <- `ToPoly.norm_eq_norm` -> `A 0 ^ 2 + A 1 ^ 2 = B 0 ^ 2 + B 1 ^ 2`
`Norm.norm A = |a|` <- `ToPoly.norm_eq_abs` -> `A 0 ^ 2 + A 1 ^ 2 = a ^ 2`
`Norm.norm A` <- `ToPoly.norm` -> `√(A 0 ^ 2 + A 1 ^ 2)`
`AffineMap.lineMap p₁ p₂ t` <- `ToPoly.lineMap` -> `!₂[(1 - t) * p₁ 0 + t * p₂ 0, (1 - t) * p₁ 1 + t * p₂ 1]`
`¬ LinearIndependent ℝ ![A, B]` <- `ToPoly.not_linearIndependent` -> `A 0 * B 1 - A 1 * B 0 = 0`
`LinearIndependent ℝ ![A, B]` <- `ToPoly.linearIndependent` -> `A 0 * B 1 - A 1 * B 0 ≠ 0`

### Derived

`midpoint ℝ p₁ p₂` <- `ToPoly.midpoint` -> `(2⁻¹ : ℝ) • (p₁ + p₂)`
`Finset.centroid ℝ Finset.univ ![p₁, p₂, p₃]` <- `ToPoly.centroid` -> `(3⁻¹ : ℝ) • (p₁ + p₂ + p₃)`
`Finset.univ.centerMass (Finset.centroidWeights ℝ Finset.univ) ![p₁, p₂, p₃]` <- `ToPoly.centroidMass` -> `(3⁻¹ : ℝ) • (p₁ + p₂ + p₃)`
`Collinear ℝ {p₁, p₂, p₃}` <- `ToPoly.collinear` -> `¬ LinearIndependent ℝ ![p₁ - p₂, p₃ - p₂]`
`AffineIndependent ℝ ![p₁, p₂, p₃]` <- `ToPoly.affineIndependent` -> `LinearIndependent ℝ ![p₁ - p₂, p₃ - p₂]`
`Dist.dist p₁ p₂` <- `ToPoly.dist` -> `Norm.norm (p₁ - p₂)`
`EuclideanGeometry.Concyclic {p₁, p₂, p₃, p₄}` <- `ToPoly.concyclic` -> `∃ O : EuclideanSpace ℝ (Fin 2), dist p₁ O = dist p₂ O ∧ dist p₂ O = dist p₃ O ∧ dist p₃ O = dist p₄ O ∧ dist p₄ O = dist p₁ O`
`Dist.dist p (EuclideanGeometry.orthogonalProjection (affineSpan ℝ {A, B}) p)` <- `ToPoly.dist_orthogonalProjection (h : p₁ ≠ p₂)` -> `|((p₁ 1 - p₂ 1) * p 0 + (p₂ 0 - p₁ 0) * p 1 + (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0)) / Dist.dist p₁ p₂|`
`EuclideanGeometry.Sphere.IsTangent S (affineSpan ℝ {p₁, p₂})` <- `ToPoly.isTangent` -> `|((p₁.ofLp 1 - p₂.ofLp 1) * S.center.ofLp 0 + (p₂.ofLp 0 - p₁.ofLp 0) * S.center.ofLp 1 + (p₁.ofLp 0 * p₂.ofLp 1 - p₁.ofLp 1 * p₂.ofLp 0)) / Dist.dist p₁ p₂| = |S.radius| ∧ S.radius ≥ 0`
`(Affine.Simplex.insphere ⟨![p₁, p₂, p₃], h⟩).center` <- `Affine.Simplex.insphere_center` -> `Affine.Simplex.incenter ⟨![p₁, p₂, p₃], h⟩`
`(Affine.Simplex.insphere ⟨![p₁, p₂, p₃], h⟩).radius` <- `Affine.Simplex.insphere_radius` -> `Affine.Simplex.inradius ⟨![p₁, p₂, p₃], h⟩`
`({ center := p, radius := a } : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).center` <- `EuclideanGeometry.Sphere.mk_center` -> `p`
`({ center := p, radius := a } : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).radius` <- `EuclideanGeometry.Sphere.mk_radius` -> `a`
`p ∈ S` <- `EuclideanGeometry.Sphere.mem_coe'.symm` -> `dist p s.center = s.radius`
`SameRay ℝ A B` <- `ToPoly.sameRay` -> `¬ LinearIndependent ℝ ![A, B] ∧ Inner.inner ℝ A B ≥ 0`
`Wbtw ℝ p₁ p p₂` <- `ToPoly.wbtw` -> `¬ LinearIndependent ℝ ![p₁ - p, p₂ - p] ∧ Inner.inner ℝ (p₁ - p) (p₂ - p) ≤ 0`
`Sbtw ℝ p₁ p p₂` <- `ToPoly.sbtw` -> `¬ LinearIndependent ℝ ![p₁ - p, p₂ - p] ∧ Inner.inner ℝ (p₁ - p) (p₂ - p) < 0`
`InnerProductGeometry.angle A B = Real.pi / 2` <- `ToPoly.angle_eq_pi_div_two` -> `Inner.inner ℝ A B = 0`
`EuclideanGeometry.angle p₁ p₂ p₃ = Real.pi / 2` <- `ToPoly.angle_eq_pi_div_two'` -> `Inner.inner ℝ (p₁ - p₂) (p₃ - p₂) = 0`
`Real.cos (InnerProductGeometry.angle A B)` <- `ToPoly.cos_angle` -> `Inner.inner ℝ A B / (Norm.norm A * Norm.norm B)`
`Real.sin (InnerProductGeometry.angle A B)` <- `ToPoly.sin_angle (hA : A ≠ 0) (hB : B ≠ 0)` -> `|A 0 * B 1 - A 1 * B 0| / (Norm.norm A * Norm.norm B)`
`Real.cos (EuclideanGeometry.angle p₁ p₂ p₃)` <- `ToPoly.cos_angle'` -> `Inner.inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) / (Norm.norm (p₁ -ᵥ p₂) * Norm.norm (p₃ -ᵥ p₂))`
`Real.sin (EuclideanGeometry.angle p₁ p₂ p₃)` <- `ToPoly.sin_angle' (h₁ : p₁ ≠ p₂) (h₃ : p₃ ≠ p₂)` -> `|(p₁ -ᵥ p₂) 0 * (p₃ -ᵥ p₂) 1 - (p₁ -ᵥ p₂) 1 * (p₃ -ᵥ p₂) 0| / (Norm.norm (p₁ -ᵥ p₂) * Norm.norm (p₃ -ᵥ p₂))`
`(Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).areaForm A B` <- `ToPoly.areaForm` -> `A 0 * B 1 - A 1 * B 0`
`((Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).oangle A B).sign` <- `ToPoly.sin_oangle` -> `(A 0 * B 1 - A 1 * B 0) / (Norm.norm A * Norm.norm B)`
`IsConvexQuad p₁ p₂ p₃ p₄` <- `ToPoly.IsConvexQuad` -> too long to present here

### Some other maybe useful lemmas

(These lemmas aren't automatically applied when call the above tactics.)

`sq_add_sq_nonneg : a ^ 2 + b ^ 2 ≥ 0`
`sq_add_sq_eq_zero : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0`
`abs_sqrt : |√a| = √a`
`norm_eq_sqrt_inner_self : Norm.norm A = √(Inner.inner ℝ A A)`
`inner_self_eq_norm_sq_to_K : Inner.inner ℝ A A = Norm.norm A ^ 2`
`concyclic_iff_cospherical (s : Set (EuclideanSpace ℝ (Fin 2))) : EuclideanGeometry.Concyclic s ↔ EuclideanGeometry.Cospherical s`
`ToPoly.eq' : p₁ = p₂ ↔ (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 = 0`
`ToPoly.eq_zero' : A = 0 ↔ A 0 ^ 2 + A 1 ^ 2 = 0`
`Affine.Triangle.ToPoly.insphere` (characterization of incircle (`insphere`) with tangent, which can be converted by `ToPoly.isTangent` later)
`AffineSubspace.affineSpan_pair_parallel_iff_eq_or_ne_and_not_linearIndependent : (affineSpan R {p₁, p₂}).Parallel (affineSpan R {p₃, p₄}) ↔ (p₁ = p₂ ∧ p₃ = p₄) ∨ (p₁ ≠ p₂ ∧ p₃ ≠ p₄ ∧ ¬ LinearIndependent R ![p₂ -ᵥ p₁, p₄ -ᵥ p₃])`
-/

/- extract a list of lemmas:
```bash
{ A=$(cat); echo "rules:"; echo "$A" | sed --quiet -E 's/(.*[^ ]) *<- `([^` ]+)( [^`]+)?` -> *([^ ].*)/\2,     -- \1 <--> \4/p'; }
```
Run the command, paste the section to be extracted, and press ctrl+d to close the input stream.
TODO: more automatic method
-/

-- don't construct the lists one-by-one manually
section Macros

open Lean.Parser.Tactic

macro "basic_to_poly" g:(location)? : tactic => `(tactic| simp only [
  ne_eq,
  not_not,
  -- extract from ## Basic
  ToPoly.sqrt_sq_add_sq,     -- `√(a ^ 2 + b ^ 2) = √(a' ^ 2 + b' ^ 2)` <--> `a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2`
  ToPoly.zero_apply,     -- `(0 : EuclideanSpace ℝ (Fin 2)) 0)` <--> `0`
  ToPoly.apply_zero,     -- `(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0` <--> `a`
  ToPoly.apply_one,     -- `(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1` <--> `b`
  ToPoly.apply_zero',     -- `![a, b] 0` <--> `a`
  ToPoly.apply_one',     -- `![a, b] 1` <--> `b`
  ToPoly.add_apply,     -- `(A + B) i` <--> `A i + B i`
  ToPoly.sub_apply,     -- `(A - B) i` <--> `A i - B i`
  ToPoly.vsub_apply,     -- `(A -ᵥ B) i` <--> `A i -ᵥ B i`
  ToPoly.add_apply,     -- `(A + B) i` <--> `A i + B i`
  ToPoly.real_smul_apply,     -- `((a : ℝ) • A) i` <--> `a * A i`
  ToPoly.nat_smul_apply,     -- `((n : ℕ) • A) i` <--> `n * A i`
  ToPoly.int_smul_apply,     -- `((z : ℤ) • A) i` <--> `z * A i`
  ToPoly.eq,     -- `A = B` <--> `A 0 = B 0 ∧ A 1 = B 1`
  ToPoly.inner,     -- `Inner.inner ℝ A B` <--> `A 0 * B 0 + A 1 * B 1`
  ToPoly.norm_eq_norm,     -- `Norm.norm A = Norm.norm B` <--> `A 0 ^ 2 + A 1 ^ 2 = B 0 ^ 2 + B 1 ^ 2`
  ToPoly.norm_eq_abs,     -- `Norm.norm A = |a|` <--> `A 0 ^ 2 + A 1 ^ 2 = a ^ 2`
  ToPoly.norm,     -- `Norm.norm A` <--> `√(A 0 ^ 2 + A 1 ^ 2)`
  ToPoly.lineMap,     -- `AffineMap.lineMap p₁ p₂ t` <--> `!₂[(1 - t) * p₁ 0 + t * p₂ 0, (1 - t) * p₁ 1 + t * p₂ 1]`
  ToPoly.not_linearIndependent,     -- `¬ LinearIndependent ℝ ![A, B]` <--> `A 0 * B 1 - A 1 * B 0 = 0`
  ToPoly.linearIndependent,     -- `LinearIndependent ℝ ![A, B]` <--> `A 0 * B 1 - A 1 * B 0 ≠ 0`
] $(g)?)

macro "to_basic" g:(location)? : tactic => `(tactic| simp only [
  ne_eq,
  not_not,
  -- extract from ## Derived
  ToPoly.midpoint,     -- `midpoint ℝ p₁ p₂` <--> `(2⁻¹ : ℝ) • (p₁ + p₂)`
  ToPoly.centroid,     -- `Finset.centroid ℝ Finset.univ ![p₁, p₂, p₃]` <--> `(3⁻¹ : ℝ) • (p₁ + p₂ + p₃)`
  ToPoly.centroidMass,     -- `Finset.univ.centerMass (Finset.centroidWeights ℝ Finset.univ) ![p₁, p₂, p₃]` <--> `(3⁻¹ : ℝ) • (p₁ + p₂ + p₃)`
  ToPoly.collinear,     -- `Collinear ℝ {p₁, p₂, p₃}` <--> `¬ LinearIndependent ℝ ![p₁ - p₂, p₃ - p₂]`
  ToPoly.affineIndependent,     -- `AffineIndependent ℝ ![p₁, p₂, p₃]` <--> `LinearIndependent ℝ ![p₁ - p₂, p₃ - p₂]`
  ToPoly.dist,     -- `Dist.dist p₁ p₂` <--> `Norm.norm (p₁ - p₂)`
  ToPoly.concyclic,     -- `EuclideanGeometry.Concyclic {p₁, p₂, p₃, p₄}` <--> `∃ O : EuclideanSpace ℝ (Fin 2), dist p₁ O = dist p₂ O ∧ dist p₂ O = dist p₃ O ∧ dist p₃ O = dist p₄ O ∧ dist p₄ O = dist p₁ O`
  ToPoly.dist_orthogonalProjection,     -- `Dist.dist p (EuclideanGeometry.orthogonalProjection (affineSpan ℝ {A, B}) p)` <--> `|((p₁ 1 - p₂ 1) * p 0 + (p₂ 0 - p₁ 0) * p 1 + (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0)) / Dist.dist p₁ p₂|`
  ToPoly.isTangent,     -- `EuclideanGeometry.Sphere.IsTangent S (affineSpan ℝ {p₁, p₂})` <--> `|((p₁.ofLp 1 - p₂.ofLp 1) * S.center.ofLp 0 + (p₂.ofLp 0 - p₁.ofLp 0) * S.center.ofLp 1 + (p₁.ofLp 0 * p₂.ofLp 1 - p₁.ofLp 1 * p₂.ofLp 0)) / Dist.dist p₁ p₂| = |S.radius| ∧ S.radius ≥ 0`
  Affine.Simplex.insphere_center,     -- `(Affine.Simplex.insphere ⟨![p₁, p₂, p₃], h⟩).center` <--> `Affine.Simplex.incenter ⟨![p₁, p₂, p₃], h⟩`
  Affine.Simplex.insphere_radius,     -- `(Affine.Simplex.insphere ⟨![p₁, p₂, p₃], h⟩).radius` <--> `Affine.Simplex.inradius ⟨![p₁, p₂, p₃], h⟩`
  EuclideanGeometry.Sphere.mk_center,     -- `({ center := p, radius := a } : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).center` <--> `p`
  EuclideanGeometry.Sphere.mk_radius,     -- `({ center := p, radius := a } : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).radius` <--> `a`
  EuclideanGeometry.Sphere.mem_coe'.symm,     -- `p ∈ S` <--> `dist p s.center = s.radius`
  ToPoly.sameRay,     -- `SameRay ℝ A B` <--> `¬ LinearIndependent ℝ ![A, B] ∧ Inner.inner ℝ A B ≥ 0`
  ToPoly.wbtw,     -- `Wbtw ℝ p₁ p p₂` <--> `¬ LinearIndependent ℝ ![p₁ - p, p₂ - p] ∧ Inner.inner ℝ (p₁ - p) (p₂ - p) ≤ 0`
  ToPoly.sbtw,     -- `Sbtw ℝ p₁ p p₂` <--> `¬ LinearIndependent ℝ ![p₁ - p, p₂ - p] ∧ Inner.inner ℝ (p₁ - p) (p₂ - p) < 0`
  ToPoly.angle_eq_pi_div_two,     -- `InnerProductGeometry.angle A B = Real.pi / 2` <--> `Inner.inner ℝ A B = 0`
  ToPoly.angle_eq_pi_div_two',     -- `EuclideanGeometry.angle p₁ p₂ p₃ = Real.pi / 2` <--> `Inner.inner ℝ (p₁ - p₂) (p₃ - p₂) = 0`
  ToPoly.cos_angle,     -- `Real.cos (InnerProductGeometry.angle A B)` <--> `Inner.inner ℝ A B / (Norm.norm A * Norm.norm B)`
  ToPoly.sin_angle,     -- `Real.sin (InnerProductGeometry.angle A B)` <--> `|A 0 * B 1 - A 1 * B 0| / (Norm.norm A * Norm.norm B)`
  ToPoly.cos_angle',     -- `Real.cos (EuclideanGeometry.angle p₁ p₂ p₃)` <--> `Inner.inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) / (Norm.norm (p₁ -ᵥ p₂) * Norm.norm (p₃ -ᵥ p₂))`
  ToPoly.sin_angle',     -- `Real.sin (EuclideanGeometry.angle p₁ p₂ p₃)` <--> `|(p₁ -ᵥ p₂) 0 * (p₃ -ᵥ p₂) 1 - (p₁ -ᵥ p₂) 1 * (p₃ -ᵥ p₂) 0| / (Norm.norm (p₁ -ᵥ p₂) * Norm.norm (p₃ -ᵥ p₂))`
  ToPoly.areaForm,     -- `(Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).areaForm A B` <--> `A 0 * B 1 - A 1 * B 0`
  ToPoly.sin_oangle,     -- `((Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).oangle A B).sign` <--> `(A 0 * B 1 - A 1 * B 0) / (Norm.norm A * Norm.norm B)`
  ToPoly.IsConvexQuad,     -- `IsConvexQuad p₁ p₂ p₃ p₄` <--> too long to present here
  ] $(g)?
)

macro "to_poly" g:(location)? : tactic => `(tactic| simp only [
  ne_eq,
  not_not,
  -- extract from ## Derived
  ToPoly.midpoint,     -- `midpoint ℝ p₁ p₂` <--> `(2⁻¹ : ℝ) • (p₁ + p₂)`
  ToPoly.centroid,     -- `Finset.centroid ℝ Finset.univ ![p₁, p₂, p₃]` <--> `(3⁻¹ : ℝ) • (p₁ + p₂ + p₃)`
  ToPoly.centroidMass,     -- `Finset.univ.centerMass (Finset.centroidWeights ℝ Finset.univ) ![p₁, p₂, p₃]` <--> `(3⁻¹ : ℝ) • (p₁ + p₂ + p₃)`
  ToPoly.collinear,     -- `Collinear ℝ {p₁, p₂, p₃}` <--> `¬ LinearIndependent ℝ ![p₁ - p₂, p₃ - p₂]`
  ToPoly.affineIndependent,     -- `AffineIndependent ℝ ![p₁, p₂, p₃]` <--> `LinearIndependent ℝ ![p₁ - p₂, p₃ - p₂]`
  ToPoly.dist,     -- `Dist.dist p₁ p₂` <--> `Norm.norm (p₁ - p₂)`
  ToPoly.concyclic,     -- `EuclideanGeometry.Concyclic {p₁, p₂, p₃, p₄}` <--> `∃ O : EuclideanSpace ℝ (Fin 2), dist p₁ O = dist p₂ O ∧ dist p₂ O = dist p₃ O ∧ dist p₃ O = dist p₄ O ∧ dist p₄ O = dist p₁ O`
  ToPoly.dist_orthogonalProjection,     -- `Dist.dist p (EuclideanGeometry.orthogonalProjection (affineSpan ℝ {A, B}) p)` <--> `|((p₁ 1 - p₂ 1) * p 0 + (p₂ 0 - p₁ 0) * p 1 + (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0)) / Dist.dist p₁ p₂|`
  ToPoly.isTangent,     -- `EuclideanGeometry.Sphere.IsTangent S (affineSpan ℝ {p₁, p₂})` <--> `|((p₁.ofLp 1 - p₂.ofLp 1) * S.center.ofLp 0 + (p₂.ofLp 0 - p₁.ofLp 0) * S.center.ofLp 1 + (p₁.ofLp 0 * p₂.ofLp 1 - p₁.ofLp 1 * p₂.ofLp 0)) / Dist.dist p₁ p₂| = |S.radius| ∧ S.radius ≥ 0`
  Affine.Simplex.insphere_center,     -- `(Affine.Simplex.insphere ⟨![p₁, p₂, p₃], h⟩).center` <--> `Affine.Simplex.incenter ⟨![p₁, p₂, p₃], h⟩`
  Affine.Simplex.insphere_radius,     -- `(Affine.Simplex.insphere ⟨![p₁, p₂, p₃], h⟩).radius` <--> `Affine.Simplex.inradius ⟨![p₁, p₂, p₃], h⟩`
  EuclideanGeometry.Sphere.mk_center,     -- `({ center := p, radius := a } : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).center` <--> `p`
  EuclideanGeometry.Sphere.mk_radius,     -- `({ center := p, radius := a } : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).radius` <--> `a`
  EuclideanGeometry.Sphere.mem_coe'.symm,     -- `p ∈ S` <--> `dist p s.center = s.radius`
  ToPoly.sameRay,     -- `SameRay ℝ A B` <--> `¬ LinearIndependent ℝ ![A, B] ∧ Inner.inner ℝ A B ≥ 0`
  ToPoly.wbtw,     -- `Wbtw ℝ p₁ p p₂` <--> `¬ LinearIndependent ℝ ![p₁ - p, p₂ - p] ∧ Inner.inner ℝ (p₁ - p) (p₂ - p) ≤ 0`
  ToPoly.sbtw,     -- `Sbtw ℝ p₁ p p₂` <--> `¬ LinearIndependent ℝ ![p₁ - p, p₂ - p] ∧ Inner.inner ℝ (p₁ - p) (p₂ - p) < 0`
  ToPoly.angle_eq_pi_div_two,     -- `InnerProductGeometry.angle A B = Real.pi / 2` <--> `Inner.inner ℝ A B = 0`
  ToPoly.angle_eq_pi_div_two',     -- `EuclideanGeometry.angle p₁ p₂ p₃ = Real.pi / 2` <--> `Inner.inner ℝ (p₁ - p₂) (p₃ - p₂) = 0`
  ToPoly.cos_angle,     -- `Real.cos (InnerProductGeometry.angle A B)` <--> `Inner.inner ℝ A B / (Norm.norm A * Norm.norm B)`
  ToPoly.sin_angle,     -- `Real.sin (InnerProductGeometry.angle A B)` <--> `|A 0 * B 1 - A 1 * B 0| / (Norm.norm A * Norm.norm B)`
  ToPoly.cos_angle',     -- `Real.cos (EuclideanGeometry.angle p₁ p₂ p₃)` <--> `Inner.inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) / (Norm.norm (p₁ -ᵥ p₂) * Norm.norm (p₃ -ᵥ p₂))`
  ToPoly.sin_angle',     -- `Real.sin (EuclideanGeometry.angle p₁ p₂ p₃)` <--> `|(p₁ -ᵥ p₂) 0 * (p₃ -ᵥ p₂) 1 - (p₁ -ᵥ p₂) 1 * (p₃ -ᵥ p₂) 0| / (Norm.norm (p₁ -ᵥ p₂) * Norm.norm (p₃ -ᵥ p₂))`
  ToPoly.areaForm,     -- `(Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).areaForm A B` <--> `A 0 * B 1 - A 1 * B 0`
  ToPoly.sin_oangle,     -- `((Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)).oangle A B).sign` <--> `(A 0 * B 1 - A 1 * B 0) / (Norm.norm A * Norm.norm B)`
  ToPoly.IsConvexQuad,     -- `IsConvexQuad p₁ p₂ p₃ p₄` <--> too long to present here
  -- extract from ## Basic
  ToPoly.sqrt_sq_add_sq,     -- `√(a ^ 2 + b ^ 2) = √(a' ^ 2 + b' ^ 2)` <--> `a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2`
  ToPoly.zero_apply,     -- `(0 : EuclideanSpace ℝ (Fin 2)) 0)` <--> `0`
  ToPoly.apply_zero,     -- `(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0` <--> `a`
  ToPoly.apply_one,     -- `(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1` <--> `b`
  ToPoly.apply_zero',     -- `![a, b] 0` <--> `a`
  ToPoly.apply_one',     -- `![a, b] 1` <--> `b`
  ToPoly.add_apply,     -- `(A + B) i` <--> `A i + B i`
  ToPoly.sub_apply,     -- `(A - B) i` <--> `A i - B i`
  ToPoly.vsub_apply,     -- `(A -ᵥ B) i` <--> `A i -ᵥ B i`
  ToPoly.add_apply,     -- `(A + B) i` <--> `A i + B i`
  ToPoly.real_smul_apply,     -- `((a : ℝ) • A) i` <--> `a * A i`
  ToPoly.nat_smul_apply,     -- `((n : ℕ) • A) i` <--> `n * A i`
  ToPoly.int_smul_apply,     -- `((z : ℤ) • A) i` <--> `z * A i`
  ToPoly.eq,     -- `A = B` <--> `A 0 = B 0 ∧ A 1 = B 1`
  ToPoly.inner,     -- `Inner.inner ℝ A B` <--> `A 0 * B 0 + A 1 * B 1`
  ToPoly.norm_eq_norm,     -- `Norm.norm A = Norm.norm B` <--> `A 0 ^ 2 + A 1 ^ 2 = B 0 ^ 2 + B 1 ^ 2`
  ToPoly.norm_eq_abs,     -- `Norm.norm A = |a|` <--> `A 0 ^ 2 + A 1 ^ 2 = a ^ 2`
  ToPoly.norm,     -- `Norm.norm A` <--> `√(A 0 ^ 2 + A 1 ^ 2)`
  ToPoly.lineMap,     -- `AffineMap.lineMap p₁ p₂ t` <--> `!₂[(1 - t) * p₁ 0 + t * p₂ 0, (1 - t) * p₁ 1 + t * p₂ 1]`
  ToPoly.not_linearIndependent,     -- `¬ LinearIndependent ℝ ![A, B]` <--> `A 0 * B 1 - A 1 * B 0 = 0`
  ToPoly.linearIndependent,     -- `LinearIndependent ℝ ![A, B]` <--> `A 0 * B 1 - A 1 * B 0 ≠ 0`
] $(g)?)

example : True := by
  to_basic

example : True := by
  basic_to_poly

example : True := by
  to_poly

end Macros

-- section BasicToPolyTest


-- end BasicToPolyTest

-- section ToPolyTest


-- end ToPolyTest
