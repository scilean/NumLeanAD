module

import NumLeanAD
meta import NumLeanADTests.Naive
meta import NumLeanADTests.Bench.Harness

/-!
# The forward engine on first-order bodies
-/

open Lean Meta Elab NumLeanAD.DataSynth NumLeanADTests

meta section

/-- Runs `synthFwd` on `f : X → Y`: one kernel check of `goal f' := proof`, no `isDefEq` fallback,
and the instance cache, emptied before the call, has exactly `stats.instSyntheses` entries after
it. With `naive`, `f'` is `isDefEq` to the naive synthesizer's. -/
def fwdCheck (f : Expr) (naive : Bool) : MetaM Stats := do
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
  return r.stats

-- the seven families: one kernel check each; on the scalar ones one node per binding and `x`,
-- and the number of instance syntheses is independent of the size; the number of rule templates
-- is independent of the size on every family (at 8 and 32: a small input may use fewer rules)
#eval show MetaM Unit from do
  for fam in Bench.families do
    let mut insts := #[]
    let mut tmpls := #[]
    for n in [2, 4, 8, 32] do
      let s ← fwdCheck (← fam.gen n) (n ≤ 8)
      if ["let chain", "diamond", "repeated squaring", "composition chain"].contains fam.name then
        unless s.nodes == n + 1 do throwError "{fam.name} {n}: {s.nodes} nodes"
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
    let s ← fwdCheck (← fam.gen n) false
    unless s.nodes ≤ 3 * n do throwError "wide projections {n}: {s.nodes} nodes"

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
  let s ← fwdCheck (← elabFn (← `(fun x : ℝ => let y := (let a := x * x; a + x); y • x))) true
  unless s.nodes == 4 do throwError "{s.nodes} nodes"
  let s ← fwdCheck (← elabFn (← `(fun x : ℝ => let a := x * x; let b := x * x; a + b))) true
  unless s.nodes == 3 do throwError "{s.nodes} nodes"
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => x))) true
  let s ← fwdCheck (← elabFn (← `(fun x : ℝ => (x * 2 + 3) * (2 / x) + Real.exp 3 / 2))) true
  unless s.instSyntheses == 0 do throwError "{s.instSyntheses} instance syntheses"
  let s ← fwdCheck (← elabFn (← `(fun x : ℝ => (x, ((3 : ℝ), (4 : ℝ)), ((3 : ℝ), (4 : ℝ)))))) true
  unless 2 ≤ s.instSyntheses ∧ s.instSyntheses ≤ 4 do
    throwError "{s.instSyntheses} instance syntheses"
  discard <| fwdCheck (← elabFn (← `(fun _ : ℝ => (2 : ℝ)))) true
  discard <| fwdCheck (mkConst ``Real.sin) true

-- a missing rule is reported by the head of the subterm and the relation
/-- error: data_synth: no rule for Real.sqrt among the rules of NumLeanAD.HasFwdFDeriv, in
  √x✝ -/
#guard_msgs in
#eval show MetaM Unit from do
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => Real.sqrt x + x))) false

end
