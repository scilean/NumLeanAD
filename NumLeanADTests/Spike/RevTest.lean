module

import NumLeanAD
meta import NumLeanADTests.Spike.Rev
meta import NumLeanADTests.Bench.Harness

open Lean Meta NumLeanADTests

meta section

/-- Runs the reverse spike on `f` (`restrict` selects the proj candidate), kernel-checks
`pre f' := proof` once and asserts the raw output's binding count: at most `40 n`, which is linear
(the measured counts at n = 2 / 4 / 8 are 60 / 87 / 111 on the let chain and the diamond and 36 /
48 / 72 on repeated squaring for the proj candidate, 60 / 139 / 297 and 57 / 111 / 219 for the full
candidate on the diamond and repeated squaring), except for the full candidate on the let chain,
whose raw output is quadratic (60 / 146 / 402: the operand `x` is at depth `k` in `ctx k`, and
each projection of its chain costs the 8 lets of a `comp_rule` output), where the bound is
`4 n² + 24 n`. -/
def revCheck (f : Expr) (restrict : Bool) (n : Nat) (quadratic : Bool := false) : MetaM Unit := do
  let rel := ``NumLeanAD.HasRevFDeriv
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let pre ← Bench.mkPre rel K f
  let (f', proof) ← Spike.Rev.synth pre f restrict
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.revCheck.thm, levelParams := [], type := mkApp pre f',
      value := proof }
  let lets := Bench.countLets f'
  let bound := if quadratic then 4 * n * n + 24 * n else 40 * n
  unless lets ≤ bound do
    throwError "rev ({if restrict then "proj" else "full"}): {lets} raw bindings at n = {n}, \
      bound {bound}"

#eval show MetaM Unit from do
  for fam in Bench.families do
    if ["let chain", "diamond", "repeated squaring"].contains fam.name then
      for n in [2, 4, 8] do
        for restrict in [false, true] do
          revCheck (← fam.gen n) restrict n (quadratic := !restrict && fam.name == "let chain")

end
