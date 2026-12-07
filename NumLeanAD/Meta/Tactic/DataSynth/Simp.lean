/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr
public meta import Mathlib.Algebra.Module.Defs
public meta import Mathlib.Algebra.GroupWithZero.Basic
public meta import Mathlib.Algebra.Notation.Prod

/-!
# `@[data_synth_simp]`: the propositional simplification set

`@[data_synth_simp] theorem …` adds an equation to a named `Sym.Simp` theorem set, compiled once
by the stock `mkTheoremFromDecl` (`attribute [local data_synth_simp]` scopes it). The default set
removes zeros (the projections of a zero pair too) and identities. `rewriteValue` rewrites one
emitted value with the set; lambdas are not entered.

Cost contract. A value where nothing fires is one traversal with discrimination-tree lookups and
no `Meta.isDefEq`. A firing rewrite compares the lemma's instance term with the value's through
`Sym.isDefEqI` (a `Meta.isDefEq` under instance transparency, cached by pointer pair in
`Sym.State.defEqI`, so once per distinct pair) and synthesizes the lemma's instance parameters
through `Meta`'s instance cache (once per type and class); the engine reports both counts later.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta

def getSimpTheorems : CoreM Sym.Simp.Theorems := dataSynthSimpExt.getTheorems

attribute [data_synth_simp] zero_add add_zero mul_zero zero_mul smul_zero zero_smul neg_zero
  sub_zero zero_sub zero_div mul_one one_mul one_smul div_one Prod.fst_zero Prod.snd_zero

/-- Rewrites `e` with `thms`: `some (e', h)` with `h : e = e'`, or `none` if nothing fires. -/
def rewriteValue (thms : Sym.Simp.Theorems) (e : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let skipLambdas : Sym.Simp.Simproc := fun e =>
    if e.isLambda then return .rfl (done := true) else return .rfl
  match ← Sym.simp (← Sym.share e) { pre := skipLambdas, post := thms.rewrite } with
  | .rfl .. => return none
  | .step e' h .. => return some (e', h)

end NumLeanAD.DataSynth
