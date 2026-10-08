module

import NumLeanAD
meta import NumLeanADTests.Spike.Rev
meta import NumLeanADTests.Bench.Harness
meta import NumLeanADTests.Bench.Synthesizers
meta import NumLeanADTests.DataSynth.Oracle

open Lean Meta NumLeanADTests

meta section

/-- Runs the reverse spike on `f` (`restrict` selects the proj candidate), asserts the proof's
shape (along the spine, lets and exactly `n` opaque binders `(fun F dF => …) v (Eq.refl v)` before
the root, which is the `Eq.mp` transport over the primal telescope), kernel-checks `pre f' := proof` once and asserts the raw output's binding count: at
most `40 n`, which is linear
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
  let mut body := proof
  let mut opaques := 0
  repeat
    if body.isLet then
      body := body.letBody!
    else if body.isApp && body.appFn!.isApp && body.appFn!.appFn!.isLambda
        && body.appFn!.appFn!.bindingBody!.isLambda && body.appArg!.isAppOfArity ``Eq.refl 2 then
      opaques := opaques + 1
      body := body.appFn!.appFn!.bindingBody!.bindingBody!
    else
      break
  unless opaques == n do
    throwError "rev ({if restrict then "proj" else "full"}): {opaques} opaque binders at n = {n}"
  unless body.isAppOfArity ``Eq.mp 4 do throwError "rev: the proof does not end in `Eq.mp`"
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
      for n in [2, 4, 8, 16] do
        for restrict in [false, true] do
          revCheck (← fam.gen n) restrict n (quadratic := !restrict && fam.name == "let chain")

/-- Synthesis plus the kernel check on the let chain at `n` through the harness (median of three),
in milliseconds. -/
def revTime (synth : Bench.Synthesizer) (n : Nat) : MetaM Float := do
  let some fam := Bench.families.find? (·.name == "let chain") | throwError "no let chain"
  let rel := ``NumLeanAD.HasRevFDeriv
  let K := mkConst ``Real
  let f ← fam.gen n
  let pre ← Bench.mkPre rel K f
  let mut ts : Array Float := #[]
  for _ in [0:3] do
    let some (ms, _) ← Bench.runOnce synth rel K f pre | throwError "rev: timeout at n = {n}"
    ts := ts.push ms
  return Bench.median ts

/- Smoke test of the kernel cost: synthesis plus the kernel check on the let chain from n = 32 to
n = 64, both candidates printed. The ratio is asserted below 4 for the proj candidate only, whose
output and telescope are linear; the full candidate's raw output is quadratic on the let chain
(the `x` chains, s2.1), so its ratio is printed only. -/
#eval show MetaM Unit from do
  for synth in [Bench.spikeRevFull, Bench.spikeRevProj] do
    let t32 ← revTime synth 32
    let t64 ← revTime synth 64
    logInfo m!"{synth.name}, let chain: {Bench.fmt t32} ms at n = 32, {Bench.fmt t64} ms at n = 64, \
      ratio {Bench.fmt (t64 / t32) 2}"
    if synth.name == "spike-rev-proj" then
      unless t64 / t32 < 4 do
        throwError "{synth.name}: the 32 → 64 ratio {Bench.fmt (t64 / t32) 2} is not below 4"

/-- The tape of `fam` at `n`: both tapes type-check; the zeros-kept tape agrees with the oracle
(`normalizeCore` then `sparse`) on the raw output of both candidates; the zeros-removed tape has
`expectedLets` bindings and no trivial one. -/
def tapeCheck (fam : Bench.Family) (n : Nat) : MetaM Unit := do
  let f ← fam.gen n
  let (bs, _, p) ← Spike.Packing.parse f
  let E ← Spike.Rev.mkEnv (← Spike.Rev.realPre f) 0
  let tz ← Spike.Rev.tape bs p n true
  let t0 ← Spike.Rev.tape bs p n false
  Meta.check tz
  Meta.check t0
  for restrict in [false, true] do
    let nrm ← Spike.Rev.sparse E.addH E.zero {} (Oracle.normalizeCore (← Spike.Rev.rawOut f restrict))
    unless Oracle.agree nrm tz do
      throwError "tape ({fam.name}, n = {n}, {if restrict then "proj" else "full"}): the oracle's \
        shape differs from the tape"
  let lets := Bench.countLets t0
  let expected := Spike.Rev.expectedLets fam.name n
  unless lets == expected do
    throwError "tape ({fam.name}, n = {n}): {lets} bindings, expected {expected}"
  let trivial := Bench.countTrivialLets t0
  unless trivial == 0 do throwError "tape ({fam.name}, n = {n}): {trivial} trivial bindings"

#eval show MetaM Unit from do
  for fam in Bench.families do
    if ["let chain", "diamond", "repeated squaring"].contains fam.name then
      for n in [2, 4, 8, 16] do
        tapeCheck fam n

end
