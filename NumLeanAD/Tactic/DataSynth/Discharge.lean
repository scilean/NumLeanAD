module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Fwd
public meta import Mathlib.Tactic.FunProp.Decl
public meta import Mathlib.Tactic.NormNum

/-!
# The side-condition discharger

A `Discharger` proves a side condition of a rule (a hypothesis that is neither a premise nor an
instance, `∀ x, g x ≠ 0` of a division) in the engine's `SymM`: `Expr → SymM (Option Expr)`, a
proof or `none`. The engine (`Fwd.lean`, `discharge`) runs it in its own context on the condition
over the node's inputs with its functions unfolded to the source (`∀ x, 2 ≠ 0`).

`defaultDischarger` is what `data_synth`, the simproc forms and `autodiff` install: the tactic
`intros; first | assumption | norm_num` (the shape of a division's `∀ x, 2 ≠ 0`, and the
`(assuming := …)` facts of `autodiff`, binders of the theorem it proves), then the user's
discharger if given: `Discharger.ofTactic tac` for `(disch := tac)`, run as a tactic on the
condition in the engine's context (`Mathlib.Meta.FunProp.tacticToDischarge`); the simproc forms
add `simp`'s own discharger here.

A condition none of them proves fails the rule (`discharge`, naming the condition and the rule),
unless `data_synth.sorrySides` is set.
-/

namespace NumLeanAD.DataSynth

public meta section

open Lean Meta

/-- A `MetaM` discharger (`simp`'s) as a `Discharger`. -/
def Discharger.ofMeta (d : Expr → MetaM (Option Expr)) : Discharger := fun e => d e

/-- The tactic `tac` run on the condition as a goal in the engine's context (`(disch := tac)`). -/
def Discharger.ofTactic (tac : TSyntax `tactic) : Discharger :=
  .ofMeta (Mathlib.Meta.FunProp.tacticToDischarge tac)

/-- The default discharger (the module doc): `intros; first | assumption | norm_num`, then
`user?`. -/
def defaultDischarger (user? : Option Discharger := none) : MetaM Discharger := do
  let tac ← `(tactic| (intros; first | assumption | norm_num))
  let d := Discharger.ofTactic tac
  return fun e => do
    if let some p ← d e then return some p
    match user? with
    | some u => u e
    | none => return none

end

end NumLeanAD.DataSynth
