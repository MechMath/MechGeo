import GeoTheorem.Basic

/-!
# Certificate support lemmas

Reusable lemmas the CAS-certificate prover (`GeoCert.certify`) emits when a
geometry equality only holds away from degenerate configurations. The CAS finds
the goal in the ideal *saturated* by some non-degeneracy polynomial `NDG`; the
emitted proof establishes `NDG ≠ 0` from the program's hypotheses, proves the
scaled identity `NDG * (lhs - rhs) = Σ cᵢ·hᵢ` by `linear_combination`, then
divides. These lemmas discharge the `NDG ≠ 0` obligations.
-/

namespace GeoCert

private lemma _coord_eq_of_sumsq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 := by
  have h1 : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg b]
  have h2 : a ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
  exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h2

/-- A strict `between` forbids the middle point from coinciding with the first
    endpoint: `is_between X Y Z` (X strictly between Y and Z) gives `X ≠ Y`,
    i.e. `dist_sq X Y ≠ 0`. -/
lemma is_between_ne_left (X Y Z : Point) (h : is_between X Y Z) :
    dist_sq X Y ≠ 0 := by
  obtain ⟨_, hdot⟩ := h
  simp only [dot_product] at hdot
  intro hd
  simp only [dist_sq] at hd
  have hx : Y.x - X.x = 0 := _coord_eq_of_sumsq hd
  have hy : Y.y - X.y = 0 := by
    rw [add_comm] at hd; exact _coord_eq_of_sumsq hd
  rw [hx, hy] at hdot
  simp at hdot

/-- Symmetric form: `is_between X Y Z` gives `X ≠ Z`, i.e. `dist_sq X Z ≠ 0`. -/
lemma is_between_ne_right (X Y Z : Point) (h : is_between X Y Z) :
    dist_sq X Z ≠ 0 := by
  obtain ⟨_, hdot⟩ := h
  simp only [dot_product] at hdot
  intro hd
  simp only [dist_sq] at hd
  have hx : Z.x - X.x = 0 := _coord_eq_of_sumsq hd
  have hy : Z.y - X.y = 0 := by
    rw [add_comm] at hd; exact _coord_eq_of_sumsq hd
  rw [hx, hy] at hdot
  simp at hdot

/-- Parametrise a point on a line (block 1 helper). From the collinearity of
    `(ax,ay)`, `(cx,cy)`, `(px,py)` and `(ax,ay) ≠ (cx,cy)`, the point `(px,py)`
    is `A + σ·(C − A)` for some `σ`. The model uses this to set coordinates. -/
lemma get_param {ax ay cx cy px py : ℝ} (hne : ax ≠ cx ∨ ay ≠ cy)
    (h : (ax - cx) * (py - cy) = (ay - cy) * (px - cx)) :
    ∃ σ : ℝ, px = ax + σ * (cx - ax) ∧ py = ay + σ * (cy - ay) := by
  rcases hne with hx | hy
  · have hcx : cx - ax ≠ 0 := fun hh => hx (by linarith)
    refine ⟨(px - ax) / (cx - ax), ?_, ?_⟩
    · field_simp; ring
    · field_simp; linear_combination -h
  · have hcy : cy - ay ≠ 0 := fun hh => hy (by linarith)
    refine ⟨(py - ay) / (cy - ay), ?_, ?_⟩
    · field_simp; linear_combination h
    · field_simp; ring

end GeoCert
