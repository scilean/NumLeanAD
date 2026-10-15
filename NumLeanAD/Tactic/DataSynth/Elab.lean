module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Fwd
public meta import NumLeanAD.Tactic.DataSynth.Rev
import NumLeanAD.AD.HasFwdFDeriv
import NumLeanAD.AD.HasRevFDeriv

/-!
# The `data_synth` tactic

For a main goal `R K f f'` the tactic calls the engine on the relation prefix (`R` applied to all
but the output) and closes the goal with the proof. If `f'` is an unassigned metavariable it is
assigned the synthesized function, else `isDefEq` must show it equal to it; this is the only
`Meta` check, and the consumer's kernel check the only other. `HasFwdFDeriv` goals go to `synthFwd`,
`HasRevFDeriv` and `HasRevFDerivUpdate` goals to `synthRev`; a goal of any other relation is an error
that names it.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Elab Tactic

register_option data_synth.check : Bool := {
  defValue := false
  descr := "run `Meta.check` on the proof that `data_synth` produces" }

syntax (name := dataSynth) "data_synth" : tactic

@[tactic dataSynth] def evalDataSynth : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  let pre := goal.appFn!
  let r ← match goal.getAppFn.constName? with
    | some ``NumLeanAD.HasFwdFDeriv => synthFwd pre
    | some ``NumLeanAD.HasRevFDeriv | some ``NumLeanAD.HasRevFDerivUpdate => synthRev pre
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
