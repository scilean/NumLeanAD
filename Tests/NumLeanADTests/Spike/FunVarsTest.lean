/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Naive
meta import NumLeanADTests.Spike.FunVars
meta import NumLeanADTests.Bench.Harness

open Lean Meta NumLeanADTests

meta section

/-- Runs a function-variables spike (`synth` or `synthEq`) on `f`, kernel-checks `pre f' := proof`
once and compares `f'` with the naive synthesizer's up to defeq. -/
def funVarsCheck (synth : Expr → Expr → MetaM (Expr × Expr)) (f : Expr) : MetaM Unit := do
  let rel := ``NumLeanAD.HasFwdFDeriv
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let pre ← Bench.mkPre rel K f
  let (f', proof) ← synth pre f
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.funVarsCheck.thm, levelParams := [], type := mkApp pre f',
      value := proof }
  let (g', _) ← Naive.synth rel K f
  unless ← isDefEq f' g' do
    throwError "fnvars: f' differs from the naive one for{indentExpr f}"

#eval show MetaM Unit from do
  for fam in Bench.families do
    if ["let chain", "diamond", "repeated squaring"].contains fam.name then
      for n in [2, 4, 8] do
        funVarsCheck Spike.FunVars.synth (← fam.gen n)
        funVarsCheck Spike.FunVars.synthEq (← fam.gen n)

end
