module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Fwd
import NumLeanAD.AD.HasFwdFDeriv

/-!
# The `data_synth` tactic

For a main goal `R K f f'` the tactic calls the engine on the relation prefix (`R` applied to all
but the output) and closes the goal with the proof. If `f'` is an unassigned metavariable it is
assigned the synthesized function, else `isDefEq` must show it equal to it; this is the only
`Meta` check, and the consumer's kernel check the only other. Only `HasFwdFDeriv` is implemented.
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
  unless goal.getAppFn.constName? == some ``NumLeanAD.HasFwdFDeriv do
    throwError "data_synth: relation not supported yet"
  let pre := goal.appFn!
  let r ← synthFwd pre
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
