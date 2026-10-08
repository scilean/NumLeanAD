module

import NumLeanAD
meta import NumLeanADTests.Spike.Rev
meta import NumLeanADTests.Bench.Harness
meta import NumLeanADTests.DataSynth.Oracle

open Lean Meta NumLeanADTests

meta section

/-- Runs the reverse spike on `f` (`restrict` selects the proj candidate), asserts the proof's
shape (along the spine, lets and exactly `n` opaque binders `(fun F dF => …) v (Eq.refl v)` before
the root), kernel-checks `pre f' := proof` once and asserts the raw output's binding count: at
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
