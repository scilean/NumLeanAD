import NumLeanAD.Tactic.FwdDeriv
open Lean Meta NumLean NumLean.Tactic.FwdDeriv
axiom sm (a b da db : ℝ) (out : ℝ × ℝ) : HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1 • z.2) (a,b) (a•b) ((a,b),(da,db)) out
axiom su (x dx : ℝ) (out : ℝ × ℝ) : HasFwdDeriv ℝ (fun z : ℝ => ∑ i : Fin 3, z + (i:ℝ)) x (∑ i : Fin 3, x+(i:ℝ)) (x,dx) out
run_meta for n in #[``sm, ``su] do
  let i ← getConstInfo n
  forallTelescope i.type fun _ t => do
    let y := t.getAppArgs[16]!
    logInfo m!"{n} y={y} rules={repr ((← lookup y).map (·.name))}"
run_meta do
  let i ← getConstInfo ``sm
  forallTelescope i.type fun _ t => do
    let a := t.getAppArgs
    let o ← mkFreshExprSyntheticOpaqueMVar (← inferType a.back!)
    let g ← mkFreshExprSyntheticOpaqueMVar (mkAppN t.getAppFn (a.set! (a.size-1) o))
    let d ← recognize g.mvarId!
    try
      discard <| ((synthesize d.goal).run {}).run' {}
    catch e => logInfo m!"synth error {e.toMessageData}"
