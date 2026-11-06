module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Fwd
public meta import NumLeanAD.Meta.Tactic.DataSynth.Rev
public meta import NumLeanAD.Meta.Tactic.DataSynth.Discharge
import NumLeanAD.AD.HasFwdFDeriv
import NumLeanAD.AD.HasRevFDeriv

/-!
# The `data_synth` tactic

For a main goal `R K f f'` the tactic calls the engine on the relation prefix (`R` applied to all
but the output) and closes the goal with the proof. If `f'` is an unassigned metavariable it is
assigned the synthesized function, else `isDefEq` must show it equal to it; this is the only
`Meta` check, and the consumer's kernel check the only other. `HasFwdFDeriv` goals go to `synthFwd`,
`HasRevFDeriv` and `HasRevFDerivUpdate` goals to `synthRev`; a goal of any other relation is an error
that names it. The side conditions of the rules (the hypotheses that are not premises, `∀ x, g x
≠ 0` of a division) go to `defaultDischarger` (`Discharge.lean`: the context's hypotheses, then
`Sym.simp` with the `@[data_synth_disch]` set, which proves the `2 ≠ 0` of a division by a
numeral); `data_synth (disch := tac)` adds the tactic `tac` after them, as `fun_prop` is used by
`simp`'s discharger. A condition nobody proves fails the rule, unless `set_option
data_synth.sorrySides true` closes it with `sorry`.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Elab Tactic

register_option data_synth.check : Bool := {
  defValue := false
  descr := "run `Meta.check` on the proof that `data_synth` produces" }

syntax (name := dataSynth) "data_synth" (Lean.Parser.Tactic.discharger)? : tactic

@[tactic dataSynth] def evalDataSynth : Tactic := fun stx => withMainContext do
  -- `(disch := tac)`: the discharger node's fourth child is the tactic sequence
  let user? : Option Discharger := stx[1].getOptional?.map fun d => .ofTactic ⟨d[3]⟩
  let discharge? := some (← defaultDischarger user?)
  let g ← getMainGoal
  -- (`letI` in the tactic block leaves the goal under `mdata`)
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let pre := goal.appFn!
  let r ← match goal.getAppFn.constName? with
    | some ``NumLeanAD.HasFwdFDeriv => synthFwd pre (discharge? := discharge?)
    | some ``NumLeanAD.HasRevFDeriv | some ``NumLeanAD.HasRevFDerivUpdate =>
      synthRev pre (discharge? := discharge?)
    | some n => throwError "data_synth: no synthesizer for the relation {n}"
    | none => throwError "data_synth: not a goal of a registered relation{indentExpr goal}"
  let f' ← instantiateMVars goal.appArg!
  if f'.isMVar then
    f'.mvarId!.assign r.out
  else unless ← isDefEq f' r.out do
    throwError "data_synth: the synthesized function is not definitionally equal to the given one\
      \nsynthesized:{indentExpr r.out}\ngiven:{indentExpr f'}"
  if data_synth.check.get (← getOptions) then
    Meta.check r.proof
  g.assign r.proof
  replaceMainGoal []

end NumLeanAD.DataSynth
