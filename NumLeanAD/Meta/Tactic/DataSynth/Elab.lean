/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Fwd
public meta import NumLeanAD.Meta.Tactic.DataSynth.Rev
public meta import NumLeanAD.Meta.Tactic.DataSynth.Discharge
public meta import NumLeanAD.Meta.Tactic.DataSynth.Memo
public meta import NumLeanAD.Meta.Tactic.DataSynth.Preprocess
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
  descr := "data_synth: type-check the produced proof with `Meta.check` before closing the goal \
    (debugging the engine; the kernel checks the proof anyway)" }

/-- `data_synth`: compute a derivative and prove it, for a goal `HasRevFDeriv K f ?f'`,
`HasRevFDerivUpdate K f ?f'` or `HasFwdFDeriv K f ?f'`.

The goal states a relation between a function `f` and its derivative; the derivative `?f'` is
usually left open (`∃ f', HasRevFDeriv ℝ f f'` and `⟨_, by data_synth⟩`), and the tactic fills it
with a program and closes the goal. If `f'` is given, the computed one must be definitionally
equal to it.

```
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x * Real.exp x) f' := ⟨_, by data_synth⟩
```

The derivative is assembled from rules tagged `@[data_synth]` (the chain rule, `let`, products,
`+ * /`, `exp`, tensor operations, the user's `@[autodiff]` primitives, …), one rule per subterm
of `f`, so its cost grows with the size of `f`, not with repeated unfolding. Usually one does not
call the tactic directly but uses `revFDeriv_simproc` (`simp only [revFDeriv_simproc]`) or the
`@[autodiff]` attribute, which call the same engine.

`data_synth (disch := tac)` adds `tac` for the side conditions of rules (the `∀ x, g x ≠ 0` of a
division); by default only hypotheses in context and numeral facts (`2 ≠ 0`) are used. When no
rule applies to a subterm, the error names the subterm and each rule tried with the reason it was
rejected. -/
syntax (name := dataSynth) "data_synth" (Lean.Parser.Tactic.discharger)? : tactic

/-- The engine of the relation of `pre` (the relation applied to all but the output), after the registered
preprocessors (`Preprocess.lean`). -/
def synthOf (pre : Expr) (discharge? : Option Discharger) : MetaM Result :=
  withPreprocess pre fun pre =>
    match pre.getAppFn.constName? with
      | some ``NumLeanAD.HasFwdFDeriv => synthFwd pre (discharge? := discharge?)
      | some `NumLeanAD.HasVecFwdFDeriv => synthFwd pre (discharge? := discharge?)
      | some ``NumLeanAD.HasRevFDeriv | some ``NumLeanAD.HasRevFDerivUpdate =>
        synthRev pre (discharge? := discharge?)
      | some n => throwError "data_synth: no synthesizer for the relation {n}"
      | none => throwError "data_synth: not a registered relation{indentExpr pre}"

@[tactic dataSynth] def evalDataSynth : Tactic := fun stx => withMainContext do
  -- `(disch := tac)`: the discharger node's fourth child is the tactic sequence
  let user? : Option Discharger := stx[1].getOptional?.map fun d => .ofTactic ⟨d[3]⟩
  let discharge? := some (← defaultDischarger user?)
  let g ← getMainGoal
  -- (`letI` in the tactic block leaves the goal under `mdata`)
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let pre := goal.appFn!
  let r ← memoized pre (synthOf pre discharge?)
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

/-- `data_synth% (R … f)`: the output of the relation `R` at `f` (the relation applied to all but
the output), synthesized by the engine; the proof is type-checked (`Meta.check`) and dropped. The
program of a relation without a function behind it: vectorized forward mode on a batch that is not
determined by its columns (a sparse batch, `Data/Sparse/Batch.lean`), where `vecFwdFDeriv` does not
apply. -/
syntax (name := dataSynthOut) "data_synth% " term:max : term

@[term_elab dataSynthOut] def elabDataSynthOut : Term.TermElab := fun stx _ => do
  let pre ← Term.elabTerm stx[1] none
  Term.synthesizeSyntheticMVarsNoPostponing
  let pre ← instantiateMVars pre
  let r ← synthOf pre (some (← defaultDischarger none))
  Meta.check r.proof
  instantiateMVars r.out

end NumLeanAD.DataSynth
