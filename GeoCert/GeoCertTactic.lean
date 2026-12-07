import Mathlib.Tactic.LinearCombination
import GeoTheorem.Basic
import GeoCert.Cert

/-!
# The `geo_cert` tactic — CAS-backed `linear_combination` (block 2)

`geo_cert` closes a coordinate-polynomial *equality* goal that follows from the
ℝ-equality hypotheses in context, by asking the CAS service
(`GeoCert.cert_service`, via `GeoCert/cert_service.sh`) for the exact
cofactors and applying `linear_combination`. This is the deterministic half of
the prover: the model (an agentic session) does the creative setup
(parametrise / set coordinates) and assembly, and calls `geo_cert` for the
algebra it must not guess. For a goal that only holds away from degeneracies,
the model multiplies in the non-degeneracy factor itself
(`have h : NDG * (lhs - rhs) = 0 := by geo_cert`, which *is* in the raw ideal),
proves `NDG ≠ 0` with the `GeoCert` lemmas, and divides.

Mechanics: reflect the goal and each ℝ-equality hypothesis to coordinate
polynomials (unfolding the geometry defs in `MetaM`, since `simp … at *` does
not reliably unfold them in hypotheses), serialise to JSON, shell out to the CAS
(precedent: `polyrith`), and apply the returned term with a `norm` tactic that
unfolds the defs in the *goal* (which simp does handle) before `ring1`.

The shell command is relative (`GeoCert/cert_service.sh`); it expects the
process cwd to be the project root, which is how `lake env lean` / lean-lsp run.
-/

open Lean Elab Tactic Meta

namespace GeoCert

/-- The geometry definitions unfolded to expose point coordinates. -/
private def geoDefs : List Name :=
  [``dist_sq, ``mid, ``equidistFrom, ``lengthEq, ``collinear, ``isPerp,
   ``cross_area, ``dot_product]

/-- Unfold the geometry defs in an `Expr` (in `MetaM`, leaving the goal state
    untouched), exposing `Point.x` / `Point.y` so the CAS sees raw polynomials. -/
private def unfoldGeo (e : Expr) : MetaM Expr := do
  let mut s : SimpTheorems := {}
  for n in geoDefs do s ← s.addDeclToUnfold n
  let ctx ← Simp.mkContext (simpTheorems := #[s])
  -- Use dsimp (definitional simplification only) to avoid introducing
  -- metavariables that can corrupt FVarIds in the subsequent `mv.change` call.
  let (r, _) ← Lean.Meta.dsimp e ctx
  return r

/-- One-line pretty-print (the CAS parser reads `A.x`/`A.y`, `^`). -/
private def ppStr (e : Expr) : MetaM String := do
  return ((toString (← Lean.PrettyPrinter.ppExpr e)).replace "\n" " ")

private def jsonStr (s : String) : String := "\"" ++ s ++ "\""

elab "geo_cert" : tactic => do
  -- Unfold the geometry defs in the goal using dsimp (avoids mv.change FVarId issue)
  withMainContext do
    let tgt ← unfoldGeo (← getMainTarget)
    let tgt' ← instantiateMVars tgt
    if tgt' != (← getMainTarget) then
      -- Only change if needed. FVarId corruption can occur from elaboration-time
      -- metavariables; catch the failure and proceed with the current (folded) goal.
      try liftMetaTactic1 fun mv => mv.change tgt'
      catch _ => pure ()
  let some (α, glhs, grhs) := (← getMainTarget).eq?
    | throwError "geo_cert: goal is not an equality"
  unless α.isConstOf ``Real do
    throwError "geo_cert: goal is not an equality over ℝ"
  let glhsS ← ppStr glhs
  let grhsS ← ppStr grhs
  -- Collect ℝ-equality hypotheses for the CAS.
  -- The user must have already `dsimp`'d geometric definitions in all
  -- hypotheses so their types are syntactic `Eq` over ℝ (ready for
  -- `linear_combination`). We unfold them again via `unfoldGeo` for
  -- the CAS JSON — but we do NOT call `changeLocalDecl` (which would
  -- invalidate FVarIds). Instead we rely on the user's `dsimp` calls.
  let mut hyps : Array String := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ut ← unfoldGeo ldecl.type
    if let some (β, hl, hr) := ut.eq? then
      if β.isConstOf ``Real then
        hyps := hyps.push <|
          "{\"name\":" ++ jsonStr ldecl.userName.toString
            ++ ",\"lhs\":" ++ jsonStr (← ppStr hl)
            ++ ",\"rhs\":" ++ jsonStr (← ppStr hr) ++ "}"
  let json :=
    "{\"goal\":[" ++ jsonStr glhsS ++ "," ++ jsonStr grhsS ++ "],\"hyps\":["
      ++ String.intercalate "," hyps.toList ++ "]}"
  let out ← IO.Process.output
    { cmd := "bash", args := #["GeoCert/cert_service.sh", json] }
  if out.exitCode != 0 then
    throwError "geo_cert: CAS found no certificate: {out.stderr}"
  let term := out.stdout.trimAscii.toString
  match Lean.Parser.runParserCategory (← getEnv) `tactic ("linear_combination " ++ term) with
  | .ok stx => evalTactic stx
  | .error e => throwError "geo_cert: cannot parse certificate {term}: {e}"

end GeoCert
