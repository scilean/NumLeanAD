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

/-- Runs the reverse spike on `f` (`restrict` selects the proj candidate, `mode` the output),
asserts the proof's shape (along the spine, lets and exactly `n` opaque binders
`(fun F dF => …) v (Eq.refl v)` before the root, which is the `Eq.mp` transport; with `.closures`
the output side's equality is a `funext`, not an `Eq.refl`), kernel-checks `pre f' := proof` once
and asserts the output's binding count. `.raw`: at most `40 n`, linear (measured at n = 2 / 4 / 8:
proj 60 / 87 / 111 on the let chain and the diamond, 36 / 48 / 72 on repeated squaring; full
60 / 139 / 297 and 57 / 111 / 219 on the diamond and repeated squaring), except the full candidate on
the let chain, quadratic (60 / 146 / 402: the operand `x` is at depth `k` in `ctx k`, each projection
of its chain the 8 lets of a `comp_rule` output), bound `4 n² + 24 n`. `.closures` (`f'Clos`, the
pullbacks as bound closures): proj at most `9 n + 30` (measured at n = 2 / 4 / 8 / 16: 41 / 61 / 93 /
157 on the let chain and the diamond, 28 / 46 / 82 / 154 on repeated squaring; the step's `6 n + 2`
does not hold because each closure carries the inner lets of its `let'` expansions, `countLets`
sharing those with the same relative references across levels), full at most `32 n` on the diamond
(`32 n − 26`) and repeated squaring (`20 n − 4`) and `4 n² + 15 n` on the let chain
(`3.5 n² + 14.5 n − 5`, the raw path outputs of the `x` chains inside `Gpₖ`). -/
def revCheck (f : Expr) (restrict : Bool) (n : Nat) (mode : Spike.Rev.Out)
    (family : String) : MetaM Unit := do
  let rel := ``NumLeanAD.HasRevFDeriv
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let pre ← Bench.mkPre rel K f
  let (f', proof) ← Spike.Rev.synth pre f restrict mode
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
  let tag := s!"{if restrict then "proj" else "full"}, {match mode with | .raw => "raw" | .closures => "closures" | .tape => "tape"}"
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
    let bound := match mode, restrict with
      | .raw, false => if chain then 4 * n * n + 24 * n else 40 * n
      | .raw, true => 40 * n
      | _, false => if chain then 4 * n * n + 15 * n else 32 * n
      | _, true => 9 * n + 30
    unless lets ≤ bound do
      throwError "rev ({tag}, {family}): {lets} output bindings at n = {n}, bound {bound}"

#eval show MetaM Unit from do
  for fam in Bench.families do
    if ["let chain", "diamond", "repeated squaring"].contains fam.name then
      for n in [2, 4, 8, 16] do
        for restrict in [false, true] do
          revCheck (← fam.gen n) restrict n .tape fam.name
      for n in [2, 8] do
        for restrict in [false, true] do
          for mode in [Spike.Rev.Out.raw, .closures] do
            revCheck (← fam.gen n) restrict n mode fam.name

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

/-- The Phase 2 emitter on the raw reverse output, `normalizeFun (rawOut f restrict)` with the tier
off: the output bindings and `EmitState.visits` of `fam` at `n`. -/
def emitRaw (fam : Bench.Family) (restrict : Bool) (n : Nat) : MetaM (Nat × Nat) := do
  let raw ← Spike.Rev.rawOut (← fam.gen n) restrict
  let (r, visits) ← Sym.SymM.run (normalizeFun raw (← mkFreshId))
  return (Bench.countLets r, visits)

/- The emitter on the raw output, printed to the log (not asserted on time). Closures with replay
force each pullback once: on the proj candidate the visits are linear (about 594 per source
binding on the let chain and the diamond, 650 on repeated squaring) and asserted at n = 512 at most
9× those at n = 64. The bindings are about 6 n, not the tape's 3 n: the context cotangents stay
tuple-valued sums (`dx := (0, dx₂) + (0, dy₁)`, the `HAdd` of `Prod` is opaque to the emitter, no
sparse update) followed by their projections, and the `0 + dy` of the first update stays (the tier
is off in child scopes). The full candidate runs at n = 32 and 64 only: its visits grow 5–6× per
doubling (100–116 thousand at n = 32, 545–612 thousand at 64, 3.5–3.8 million at 128 in 30–45 s,
measured outside the test), the context-wide tuples being summed at every level; its bindings are
linear (about 6 n, 7 n on repeated squaring). -/
#eval show MetaM Unit from do
  for restrict in [true, false] do
    for fam in Bench.families do
      if ["let chain", "diamond", "repeated squaring"].contains fam.name then
        let mut visits : Array Nat := #[]
        for n in (if restrict then [64, 128, 256, 512] else [32, 64]) do
          let (lets, v) ← emitRaw fam restrict n
          visits := visits.push v
          logInfo m!"emitter on raw, {if restrict then "proj" else "full"}, {fam.name}, n = {n}: \
            {lets} bindings, {v} visits"
        if restrict then
          unless visits[3]! ≤ 9 * visits[0]! do
            throwError "emitter on raw ({fam.name}): {visits[3]!} visits at n = 512 against \
              {visits[0]!} at n = 64"

end
