/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Spike.Rev
meta import NumLeanADTests.Bench.Harness
meta import NumLeanADTests.Bench.Synthesizers
meta import NumLeanADTests.DataSynth.Oracle

open Lean Meta NumLeanADTests NumLeanAD.DataSynth

meta section

/-- The number of subterms of `e` satisfying `p`. -/
partial def countSub (p : Expr → Bool) (e : Expr) : Nat :=
  (if p e then 1 else 0) + match e with
    | .app f a => countSub p f + countSub p a
    | .lam _ t b _ | .forallE _ t b _ => countSub p t + countSub p b
    | .letE _ t v b _ => countSub p t + countSub p v + countSub p b
    | .mdata _ e | .proj _ _ e => countSub p e
    | _ => 0

/-- Walks the spine of a reverse spike proof: lets and opaque binders `(fun F dF => b) v (Eq.refl v)`;
returns the number of opaque binders and the root. -/
def spine (proof : Expr) : Nat × Expr := Id.run do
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
  return (opaques, body)

/-- Runs the reverse spike on `f` (`mode` the output), asserts the proof's shape (along the spine,
lets and exactly `n` opaque binders `(fun F dF => …) v (Eq.refl v)` before the root, which is the
`Eq.mp` transport; with `.closures` the output side's equality is a `funext`, not an `Eq.refl`),
kernel-checks `pre f' := proof` once and asserts the output's binding count. `.raw`: at most `40 n`
on the diamond and repeated squaring (54 / 133 / 291 / 607 and 52 / 106 / 214 / 430 at
n = 2 / 4 / 8 / 16), quadratic on the let chain (54 / 140 / 396 / 1244: the operand `x` is at depth
`k` in `ctx k`, each projection of its chain the 8 lets of a `comp_rule` output), bound
`4 n² + 24 n`. `.closures` (`f'Clos`, the pullbacks as bound closures): at most `32 n` on the
diamond (30 / 94 / 222 / 478) and repeated squaring (29 / 69 / 149 / 309) and `4 n² + 15 n` on the
let chain (30 / 101 / 327 / 1115, the raw path outputs of the `x` chains inside `Gpₖ`). -/
def revCheck (f : Expr) (n : Nat) (mode : Spike.Rev.Out) (family : String) : MetaM Unit := do
  let rel := ``NumLeanAD.HasRevFDeriv
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let pre ← Bench.mkPre rel K f
  let (f', proof) ← Spike.Rev.synth pre f mode
  let (opaques, body) := spine proof
  let tag := match mode with | .raw => "raw" | .closures => "closures" | .tape => "tape"
  unless opaques == n do throwError "rev ({tag}): {opaques} opaque binders at n = {n}"
  unless body.isAppOfArity ``Eq.mp 4 do throwError "rev ({tag}): the proof does not end in `Eq.mp`"
  let hb := (body.getArg! 2).getArg! 9
  if mode != .raw then
    unless hb.isAppOfArity ``funext 5 do throwError "rev ({tag}): the output equality is not a funext"
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.revCheck.thm, levelParams := [], type := mkApp pre f',
      value := proof }
  let lets := Bench.countLets f'
  let chain := family == "let chain"
  if mode == .tape then
    -- the normalized tape: the primal lets, then `(yₙ, fun dz => tape)`, no tuple, no `0 +`
    let expected := Spike.Rev.expectedLets family n
    unless lets == expected do
      throwError "rev ({tag}, {family}): {lets} output bindings at n = {n}, expected {expected}"
    unless Bench.countTrivialLets f' == 0 do throwError "rev ({tag}, {family}): a trivial binding"
    let pairs := countSub (·.isAppOfArity ``Prod.mk 4) f'
    let zeroAdds := countSub (fun x => x.isAppOfArity ``HAdd.hAdd 6 && Spike.Rev.isZero (x.getArg! 4)) f'
    unless pairs == 1 && zeroAdds == 0 do
      throwError "rev ({tag}, {family}): {pairs} tuples and {zeroAdds} `0 +` in the tape at n = {n}"
  else
    let bound := match mode with
      | .raw => if chain then 4 * n * n + 24 * n else 40 * n
      | _ => if chain then 4 * n * n + 15 * n else 32 * n
    unless lets ≤ bound do
      throwError "rev ({tag}, {family}): {lets} output bindings at n = {n}, bound {bound}"

#eval show MetaM Unit from do
  for fam in Bench.families do
    if ["let chain", "diamond", "repeated squaring"].contains fam.name then
      for n in [2, 4, 8, 16] do
        revCheck (← fam.gen n) n .tape fam.name
      for n in [2, 8] do
        for mode in [Spike.Rev.Out.raw, .closures] do
          revCheck (← fam.gen n) n mode fam.name

/- The `skip` switches of `Spike.Rev.build` (`Benchmarks/RevProf.lean`) produce checkable proofs:
n = 16 with the Update telescope alone (`hf`, `hf'` skipped: both arguments of the root's
`congrArg₂` are `silentSorry`) and without it (`upd`: the first `h` is `silentSorry`),
kernel-checked. -/
#eval show MetaM Unit from do
  withOptions (synthInstance.maxSize.set · 4096) do
  for fam in Bench.families do
    if ["let chain", "diamond", "repeated squaring"].contains fam.name then
      let f ← fam.gen 16
      let pre ← Bench.mkPre ``NumLeanAD.HasRevFDeriv (mkConst ``Real) f
      for skip in [["hf", "hf'"], ["upd"]] do
        let (f', proof) ← Spike.Rev.synth pre f .tape skip
        let skipped := if skip == ["upd"] then #[proof.letBody!.letBody!.letValue!]
          else ((spine proof).2.getArg! 2).getAppArgs.extract 8 10
        unless skipped.size > 0 && skipped.all (·.isAppOfArity ``silentSorry 1) do
          throwError "rev skip {skip} ({fam.name}): the skipped proofs are not `silentSorry`"
        withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
          { name := `NumLeanADTests.revSkip.thm, levelParams := [], type := mkApp pre f',
            value := proof }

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

/- Smoke test of the kernel cost: synthesis plus the kernel check on the let chain at n = 32 and
n = 64, not printed (timings belong to `Benchmarks/scripts/bench.sh`). The ratio is not asserted: the raw
output is quadratic on the let chain (the `x` chains, s2.1). -/
#eval show MetaM Unit from do
  let synth := Bench.spikeRevFull
  discard <| revTime synth 32
  discard <| revTime synth 64

/-- The tape of `fam` at `n`: both tapes type-check; the zeros-kept tape agrees with the oracle
(`normalizeCore` then `sparse`) on the raw output; the zeros-removed tape has `expectedLets`
bindings and no trivial one. -/
def tapeCheck (fam : Bench.Family) (n : Nat) : MetaM Unit := do
  let f ← fam.gen n
  let (bs, _, p) ← Spike.Packing.parse f
  let E ← Spike.Rev.mkEnv (← Spike.Rev.realPre f) 0
  let tz ← Spike.Rev.tape bs p n true
  let t0 ← Spike.Rev.tape bs p n false
  Meta.check tz
  Meta.check t0
  let nrm ← Spike.Rev.sparse E.addH E.zero {} (Oracle.normalizeCore (← Spike.Rev.rawOut f))
  unless Oracle.agree nrm tz do
    throwError "tape ({fam.name}, n = {n}): the oracle's shape differs from the tape"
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

/-- The Phase 2 emitter on the raw reverse output, `normalizeFun (rawOut f)` with the tier off: the
output bindings and `EmitState.visits` of `fam` at `n`. -/
def emitRaw (fam : Bench.Family) (n : Nat) : MetaM (Nat × Nat) := do
  let raw ← Spike.Rev.rawOut (← fam.gen n)
  let (r, visits) ← Sym.SymM.run (normalizeFun raw (← mkFreshId))
  return (Bench.countLets r, visits)

/- The emitter on the raw output, pinned, at n = 32 and 64: the
contexts are wider than two entries from `k = 2` on, so the paths keep the `comp_rule` chains and
the output keeps tuple-valued sums and their projections
(`dx := (0, 0, 0, 0) + (dy, 0); dy := dx.1; dx := dx.2`, `6 n + 1` and `7 n + 1` bindings), and the
visits grow 5.2–5.3× per doubling (100–116 thousand at n = 32, 545–611 thousand at 64). -/
/--
info: emitter on raw, let chain, n = 32: 193 bindings, 115709 visits
---
info: emitter on raw, let chain, n = 64: 385 bindings, 611405 visits
---
info: emitter on raw, diamond, n = 32: 193 bindings, 100484 visits
---
info: emitter on raw, diamond, n = 64: 385 bindings, 545220 visits
---
info: emitter on raw, repeated squaring, n = 32: 225 bindings, 106442 visits
---
info: emitter on raw, repeated squaring, n = 64: 449 bindings, 557066 visits
-/
#guard_msgs in
#eval show MetaM Unit from do
  for fam in Bench.families do
    if ["let chain", "diamond", "repeated squaring"].contains fam.name then
      for n in [32, 64] do
        let (lets, v) ← emitRaw fam n
        logInfo m!"emitter on raw, {fam.name}, n = {n}: {lets} bindings, {v} visits"

end
