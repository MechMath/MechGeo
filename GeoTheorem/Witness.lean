import Lean

open Lean Meta Elab Term

namespace MechGeo

/-- Feasibility of the leading telescope of a theorem. This keeps the dependencies
between the objects and hypotheses and drops the final conclusion. -/
private partial def witnessType (type : Expr) : MetaM Expr := do
  match type.consumeMData with
  | .letE _ _ value body _ => witnessType (body.instantiate1 value)
  | .forallE name domain body bi =>
    withLocalDecl name bi domain fun x => do
      let rest ← witnessType (body.instantiate1 x)
      mkAppM ``Exists #[← mkLambdaFVars #[x] rest]
  | _ => pure (mkConst ``True)

/-- `witnessFor% T` is an existential proposition for the arguments and assumptions of `T`. -/
elab "witnessFor% " thm:ident : term => do
  let decl ← realizeGlobalConstNoOverloadWithInfo thm
  witnessType (← inferType (← mkConstWithFreshMVarLevels decl))

end MechGeo
