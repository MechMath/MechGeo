import Mathlib
import GeoTheorem.Basic

namespace GeoCert
open Lean Elab Tactic

/-- Name existing non-degeneracy hypotheses and unfold their coordinate forms.
Each listed condition must already follow by assumption in the current goal. -/
syntax (name := assumeNdg) "assume_ndg" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| assume_ndg [ $ts,* ]) => do
    for (t, i) in ts.getElems.zipIdx do
      let name := mkIdent (Name.mkSimple ("hndg" ++ toString (i + 1)))
      evalTactic (← `(tactic| have $name : $t := by assumption))
    evalTactic (← `(tactic|
      try dsimp only [pt_neq, not_collinear, collinear, isParallel, isPerp,
        lengthEq, equidistFrom, dist_sq, cross_area, mid, centroid, lerp,
        section_pt, dist_sq_to_line] at *))

example (A B : Point) (h : pt_neq A B) : dist_sq A B ≠ 0 := by
  assume_ndg [pt_neq A B]
  grind

example (A B : Point) : A = A ∧ B = B := by
  fail_if_success assume_ndg [pt_neq A B]
  exact ⟨rfl, rfl⟩

end GeoCert
