module

import NumLeanAD
meta import NumLeanADTests.Naive
meta import NumLeanADTests.Bench.Harness
meta import NumLeanADTests.DataSynth.Oracle

/-!
# The forward engine on first-order bodies
-/

open Lean Meta Elab NumLeanAD.DataSynth NumLeanADTests

meta section

/-- Runs `synthFwd` on `f : X → Y`: one kernel check of `goal f' := proof`, no `isDefEq` fallback,
and the instance cache, emptied before the call, has exactly `stats.instSyntheses` entries after
it. With `naive`, `f'` is `isDefEq` to the naive synthesizer's. With `oracle`, `synthFwd` is run
once more without normalization (the Phase 1 output, one `let p := …` per node) and the oracle
on that output must agree with the normalized `f'` up to binder names. -/
def fwdCheck (f : Expr) (naive : Bool) (oracle := true) : MetaM Result := do
  let rel := ``NumLeanAD.HasFwdFDeriv
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let goal ← Bench.mkPre rel K f
  modifyThe Meta.State fun s => { s with cache := { s.cache with synthInstance := {} } }
  let r ← synthFwd goal
  let syntheses := (← getThe Meta.State).cache.synthInstance.toList.length
  unless syntheses == r.stats.instSyntheses do
    throwError "fast: {syntheses} instances synthesized, {r.stats.instSyntheses} counted"
  unless r.stats.isDefEqFallbacks == 0 do throwError "fast: isDefEq fallbacks"
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.fwdCheck.thm, levelParams := [], type := mkApp goal r.out,
      value := r.proof }
  if naive then
    let (g', _) ← Naive.synth rel K f
    unless ← isDefEq r.out g' do
      throwError "fast: f' differs from the naive one for{indentExpr f}{indentExpr r.out}"
  if oracle then
    let raw ← synthFwd goal (normalize := false)
    let x := Oracle.normalizeCore raw.out
    unless Oracle.agree x r.out do
      throwError "fast: the oracle on the raw output{indentExpr raw.out}\ngives{indentExpr x}\n\
        but the engine emits{indentExpr r.out}"
  return r

-- the seven families: one kernel check each and the oracle agreement (n ≤ 8); on the scalar ones
-- one node per binding and `x`, exactly `2n` output bindings on the let chain, the diamond and
-- repeated squaring and at most `3n` on the composition chain, and the number of instance
-- syntheses is independent of the size; the number of rule templates is independent of the size
-- on every family (at 8 and 32: a small input may use fewer rules)
#eval show MetaM Unit from do
  for fam in Bench.families do
    let mut insts := #[]
    let mut tmpls := #[]
    for n in [2, 4, 8, 32] do
      let r ← fwdCheck (← fam.gen n) (n ≤ 8) (oracle := n ≤ 8)
      let s := r.stats
      let lets := Bench.countLets r.out
      if ["let chain", "diamond", "repeated squaring", "composition chain"].contains fam.name then
        unless s.nodes == n + 1 do throwError "{fam.name} {n}: {s.nodes} nodes"
      if ["let chain", "diamond", "repeated squaring"].contains fam.name then
        unless lets == 2 * n do throwError "{fam.name} {n}: {lets} output bindings"
      if fam.name == "composition chain" then
        unless lets ≤ 3 * n do throwError "{fam.name} {n}: {lets} output bindings"
      insts := insts.push s.instSyntheses
      tmpls := tmpls.push s.templates
    if ["let chain", "diamond", "repeated squaring", "composition chain"].contains fam.name then
      unless insts.all (· == insts[0]!) do throwError "{fam.name}: instance syntheses {insts}"
    unless tmpls[2]! == tmpls[3]! && 0 < tmpls[3]! && tmpls[3]! ≤ 8 do
      throwError "{fam.name}: rule templates {tmpls}"

-- wide projections: `Prod.snd (… (Prod.snd x))` is one node wherever it occurs
#eval show MetaM Unit from do
  let some fam := Bench.families.find? (·.name == "wide projections") | throwError "no family"
  for n in [8, 16, 32] do
    let s := (← fwdCheck (← fam.gen n) false (oracle := n ≤ 8)).stats
    unless s.nodes ≤ 3 * n do throwError "wide projections {n}: {s.nodes} nodes"

-- the emitter's visits grow linearly: at n = 512 at most 9 times those at n = 64 (on the product
-- families the output of a node is a tuple that the next node's output body contains: it is
-- registered by pointer and not walked or rebuilt again). On the chain families the emission of a
-- rule instance's output body is compiled once and instantiated by the later nodes: at least half
-- of the nodes at n = 512 are cached, and the visits do not grow at all. The synthesizer alone:
-- the kernel check of a product-typed statement at n = 512 takes minutes.
#eval show MetaM Unit from do
  let rel := ``NumLeanAD.HasFwdFDeriv
  withOptions (synthInstance.maxSize.set · 4096) do
  for name in ["let chain", "diamond", "repeated squaring", "composition chain", "left product",
      "balanced product"] do
    let some fam := Bench.families.find? (·.name == name) | throwError "no family"
    let stats (n : Nat) : MetaM Stats := do
      return (← synthFwd (← Bench.mkPre rel (mkConst ``Real) (← fam.gen n))).stats
    let (s64, s512) := (← stats 64, ← stats 512)
    unless 0 < s64.emitVisits && s512.emitVisits ≤ 9 * s64.emitVisits do
      throwError "{name}: {s64.emitVisits} emit visits at 64, {s512.emitVisits} at 512"
    if !name.endsWith "product" then
      unless 256 ≤ s512.emitCached && s512.emitVisits ≤ s64.emitVisits + 64 do
        throwError "{name}: {s512.emitCached} cached nodes, {s512.emitVisits} visits at 512"

def elabFn (stx : TSyntax `term) : MetaM Expr :=
  Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)

-- the hand-written forward inputs of `NaiveTest.lean`
#eval show MetaM Unit from do
  for stx in [
      ← `(fun x : ℝ => x * x + Real.sin x),
      ← `(fun x : ℝ => let y := x * x; y + x),
      ← `(fun x : ℝ × ℝ => (x.1 * x.2, Real.exp x.2)),
      ← `(fun x : ℝ => x / (x * x)),
      ← `(fun x : ℝ => -x - x),
      ← `(fun x : ℝ => x • x),
      ← `(fun x : ℝ => Real.cos (Real.exp (x * x)) / 2),
      ← `(fun x : ℝ × ℝ × ℝ => let y := x.2.1 • x.2.2; (-y, x.1 - y, (3 : ℝ)))] do
    discard <| fwdCheck (← elabFn stx) true

-- nested `let`s, a repeated value, a variable, constants (of a type that has occurred: no
-- synthesis; of a new type: its instances are synthesized once), a rule parameter, a side
-- condition and an eta-reduced function
#eval show MetaM Unit from do
  let s := (← fwdCheck (← elabFn (← `(fun x : ℝ => let y := (let a := x * x; a + x); y • x)))
    true).stats
  unless s.nodes == 4 do throwError "{s.nodes} nodes"
  let s := (← fwdCheck (← elabFn (← `(fun x : ℝ => let a := x * x; let b := x * x; a + b)))
    true).stats
  unless s.nodes == 3 do throwError "{s.nodes} nodes"
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => x))) true
  let s := (← fwdCheck (← elabFn (← `(fun x : ℝ => (x * 2 + 3) * (2 / x) + Real.exp 3 / 2)))
    true).stats
  unless s.instSyntheses == 0 do throwError "{s.instSyntheses} instance syntheses"
  let s := (← fwdCheck (← elabFn (← `(fun x : ℝ => (x, ((3 : ℝ), (4 : ℝ)), ((3 : ℝ), (4 : ℝ))))))
    true).stats
  unless 2 ≤ s.instSyntheses ∧ s.instSyntheses ≤ 4 do
    throwError "{s.instSyntheses} instance syntheses"
  discard <| fwdCheck (← elabFn (← `(fun _ : ℝ => (2 : ℝ)))) true
  discard <| fwdCheck (mkConst ``Real.sin) true

-- an unused binding leaves no binding in `f'`: only the two of `x + x`
#eval show MetaM Unit from do
  let r ← fwdCheck (← elabFn (← `(fun x : ℝ => let a := x * x; x + x))) true
  unless Bench.countLets r.out == 2 do throwError "unused: {Bench.countLets r.out} bindings"

-- a missing rule is reported by the head of the subterm and the relation
/-- error: data_synth: no rule for Real.sqrt among the rules of NumLeanAD.HasFwdFDeriv, in
  √x✝ -/
#guard_msgs in
#eval show MetaM Unit from do
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => Real.sqrt x + x))) false

end
