module

import NumLeanAD
meta import NumLeanADTests.Naive
meta import NumLeanADTests.Bench.Harness

/-!
# The forward engine on let spines of rule applications to variables
-/

open Lean Meta Elab NumLeanAD.DataSynth NumLeanADTests

meta section

/-- Runs `synthFwd` on `f : ℝ → Y`: one kernel check of `goal f' := proof`, no `isDefEq` fallback,
and the instance cache, emptied before the call, has at most `stats.instSyntheses` entries after
it. With `naive`, `f'` is `isDefEq` to the naive synthesizer's. -/
def fwdCheck (f : Expr) (naive : Bool) : MetaM Stats := do
  let rel := ``NumLeanAD.HasFwdFDeriv
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let goal ← Bench.mkPre rel K f
  modifyThe Meta.State fun s => { s with cache := { s.cache with synthInstance := {} } }
  let r ← synthFwd goal
  let syntheses := (← getThe Meta.State).cache.synthInstance.toList.length
  unless syntheses ≤ r.stats.instSyntheses do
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

-- the three scalar families: one node per binding and `x`; no instance synthesis at any size
#eval show MetaM Unit from do
  for fam in Bench.families do
    if ["let chain", "diamond", "repeated squaring"].contains fam.name then
      let mut insts := #[]
      for n in [2, 4, 8, 32] do
        let s ← fwdCheck (← fam.gen n) (n ≤ 8)
        unless s.nodes == n + 1 do throwError "{fam.name} {n}: {s.nodes} nodes"
        insts := insts.push s.instSyntheses
      unless insts[2]! == insts[3]! do throwError "{fam.name}: instance syntheses {insts}"

def elabFn (stx : TSyntax `term) : MetaM Expr :=
  Term.TermElabM.run' do instantiateMVars (← Term.elabTerm stx none)

-- a variable as the result, a nested `let` in a value, `•`, `-`, unary `-` and a repeated value
#eval show MetaM Unit from do
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => let y := x * x; y + x))) true
  let s ← fwdCheck (← elabFn (← `(fun x : ℝ => let y := (let a := x * x; a + x); y • x))) true
  unless s.nodes == 4 do throwError "{s.nodes} nodes"
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => let y := x - x; let z := -y; z))) true
  let s ← fwdCheck (← elabFn (← `(fun x : ℝ => let a := x * x; let b := x * x; a + b))) true
  unless s.nodes == 3 do throwError "{s.nodes} nodes"
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => x))) true

-- outside the scope of this step
/-- error: data_synth: not supported yet
  Real.sin x✝ -/
#guard_msgs in
#eval show MetaM Unit from do
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => Real.sin x))) false

end
