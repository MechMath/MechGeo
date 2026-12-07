import GeoTheorem.Basic

/-!
# The `geo_decide` tactic — numerical soundness / vacuity gate

`geo_decide "<GeoIR source>"` runs the numerical model-finder
(`GeoCert.model_finder`, via `GeoCert/decide_service.sh`) on the GeoIR
*statement* and acts on its verdict.  It is the deterministic faithfulness gate
that complements `geo_cert` (which proves TRUE goals): the model-finder samples
point configurations, so it can *refute* a formalization (find a configuration
satisfying every hypothesis but violating the goal) or detect that the
hypotheses have no non-degenerate model at all (vacuous), but it cannot prove a
statement TRUE.

  * `FALSE`   → the formalization is unsound; fail with the witness coordinates
                (you cannot prove it — fix the formalization).
  * `VACUOUS` → the hypotheses are contradictory; `exfalso` and try to close.
  * `SOUND`   → no counterexample sampled; report and leave the goal for a real
                proof (e.g. `geo_cert`).

The GeoIR source is the string already written in the statement's
`fromExternal GeoIR "…"`; pass it verbatim.  The shell command is relative
(`GeoCert/decide_service.sh`) and expects the process cwd to be the project
root, which is how `lake env lean` / lean-lsp run (same convention as
`geo_cert`).
-/

open Lean Elab Tactic

namespace GeoCert

elab "geo_decide" s:str : tactic => do
  let src := s.getString
  let out ← IO.Process.output
    { cmd := "bash", args := #["GeoCert/decide_service.sh", src] }
  let stdout := out.stdout
  let verdict := ((stdout.splitOn "\n").headD "").trimAscii.toString
  let detail := stdout
  match verdict with
  | "FALSE" =>
      throwError "geo_decide: formalization is FALSE — a configuration satisfies \
        every hypothesis but violates the goal, so it cannot be proved. \
        Fix the formalization.\n{detail}"
  | "VACUOUS" =>
      logWarning m!"geo_decide: the hypotheses look contradictory (vacuously \
        true) — the formalization is unfaithful. Trying `exfalso` + closers.\n{detail}"
      evalTactic (← `(tactic| exfalso))
      try
        evalTactic (← `(tactic| first | grind | nlinarith | simp_all | linarith))
      catch _ =>
        throwError "geo_decide: suspected vacuous, but could not auto-close the \
          contradiction with grind/nlinarith. Discharge `False` from the \
          conflicting hypotheses manually, or fix the formalization."
  | "SOUND" =>
      logInfo m!"geo_decide: no counterexample found — the statement may be \
        genuinely provable (this is NOT a proof). Continue with `geo_cert`.\n{detail}"
  | _ =>
      logWarning m!"geo_decide: inconclusive (could not analyse the source).\n{detail}"

end GeoCert
