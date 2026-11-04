module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Fwd
public meta import NumLeanAD.Tactic.DataSynth.Rev
public meta import Mathlib.Tactic.FunProp.Decl
public meta import Mathlib.Tactic.NormNum
import NumLeanAD.AD.HasFwdFDeriv
import NumLeanAD.AD.HasRevFDeriv

/-!
# The `data_synth` tactic

For a main goal `R K f f'` the tactic calls the engine on the relation prefix (`R` applied to all
but the output) and closes the goal with the proof. If `f'` is an unassigned metavariable it is
assigned the synthesized function, else `isDefEq` must show it equal to it; this is the only
`Meta` check, and the consumer's kernel check the only other. `HasFwdFDeriv` goals go to `synthFwd`,
`HasRevFDeriv` and `HasRevFDerivUpdate` goals to `synthRev`; a goal of any other relation is an error
that names it. `data_synth (disch := tac)` proves the side conditions of the rules (the hypotheses
that are not premises, such as the `IsContinuousLinearMap` of a lifted level) with `tac`, as
`fun_prop` is used by `simp`'s discharger; without `(disch := tac)` the discharger is
`defaultDischarger` (`intros; first | assumption | norm_num`: the `2 ≠ 0` of a division by a
numeral). A condition no discharger proves fails the rule, unless `set_option data_synth.sorrySides
true` closes it with `sorry`.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Elab Tactic

register_option data_synth.check : Bool := {
  defValue := false
  descr := "run `Meta.check` on the proof that `data_synth` produces" }

/-- The discharger of the side conditions when the caller names none: `intros; first | assumption
| norm_num`, the shape of a division's `∀ x, 2 ≠ 0` (the simproc form runs it after `simp`'s). -/
def defaultDischarger : MetaM (Expr → MetaM (Option Expr)) := do
  return Mathlib.Meta.FunProp.tacticToDischarge (← `(tactic| (intros; first | assumption | norm_num)))

syntax (name := dataSynth) "data_synth" (Lean.Parser.Tactic.discharger)? : tactic

@[tactic dataSynth] def evalDataSynth : Tactic := fun stx => withMainContext do
  -- `(disch := tac)`: the discharger node's fourth child is the tactic sequence
  let discharge? : Option (Expr → MetaM (Option Expr)) ← match stx[1].getOptional? with
    | some d => pure (some (Mathlib.Meta.FunProp.tacticToDischarge ⟨d[3]⟩))
    | none => some <$> defaultDischarger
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
