/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Spike.FinalPass
meta import NumLeanADTests.Bench.Harness

open Lean Meta NumLeanADTests

meta section

/-- Runs `Spike.FinalPass.synth` on `f`, kernel-checks `goal f' := proof` and returns the number
of trivial bindings of `f'` and of rounds. -/
def finalPassCheck (f : Expr) : MetaM (Nat × Nat) := do
  let goal ← Bench.mkPre ``NumLeanAD.HasFwdFDeriv (mkConst ``Real) f
  withOptions (synthInstance.maxSize.set · 4096) do
  let (f', proof, rounds) ← Spike.FinalPass.synth goal
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.finalPassCheck.thm, levelParams := [], type := mkApp goal f',
      value := proof }
  return (Bench.countTrivialLets f', rounds)

#eval show MetaM Unit from do
  let some chainConst := Bench.families.find? (·.name == "let chain const") | throwError "no family"
  let some zeroChain := Bench.families.find? (·.name == "zero chain") | throwError "no family"
  let mut zeroRounds := #[]
  for n in [4, 8, 16] do
    let (trivial, rounds) ← finalPassCheck (← chainConst.gen n)
    unless trivial == 0 do throwError "let chain const {n}: {trivial} trivial bindings"
    unless rounds ≤ 3 do throwError "let chain const {n}: {rounds} rounds"
    let (trivial, rounds) ← finalPassCheck (← zeroChain.gen n)
    unless trivial == 0 do throwError "zero chain {n}: {trivial} trivial bindings"
    zeroRounds := zeroRounds.push rounds
  unless zeroRounds[2]! ≥ zeroRounds[1]! + 4 do throwError "zero chain rounds {zeroRounds}"

end
