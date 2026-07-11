import NumLeanAD.Tactic.FwdDeriv

/-!
End-to-end correctness tests for the user-facing forward derivative tactic.

This module is intentionally not imported by `NumLeanAD.lean`.  Each positive theorem runs the
actual tactic with a fresh output metavariable and then checks that assignment against an explicit
output.  The final meta tests additionally compare the uncommitted full and synthetic results.
-/

namespace NumLean.Tactic.FwdDeriv.CorrectnessTest

open scoped BigOperators RealInnerProductSpace
open Lean Meta Elab Tactic NumLean.Tactic.FwdDeriv

elab "check_fwd" : tactic => do
  let goalId ← getMainGoal
  goalId.withContext do
    let target ← instantiateMVars (← goalId.getType)
    let args := target.getAppArgs
    unless target.getAppFn.isConstOf ``HasFwdDeriv do
      throwError "check_fwd expects a HasFwdDeriv goal"
    let output ← mkFreshExprSyntheticOpaqueMVar (← inferType args.back!)
    let generatedGoal ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN target.getAppFn (args.set! (args.size - 1) output))
    let (result, _) ← synthesizeMVar generatedGoal.mvarId!
    unless ← isDefEq result.ydy args.back! do
      throwError "generated output{indentExpr result.ydy}\ndoes not match expected{indentExpr args.back!}"
    let some proof ← getExprMVarAssignment? generatedGoal.mvarId!
      | throwError "generated correctness proof was not assigned"
    goalId.assign (← instantiateMVars proof)
    replaceMainGoal []

theorem identity (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) (x, dx) := by check_fwd

theorem constant (x dx c : ℝ) :
    HasFwdDeriv ℝ (fun _ : ℝ => c) x c (x, dx) (c, 0) := by check_fwd

theorem addSubNeg (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => -(z + z) - z) x (-(x + x) - x) (x, dx)
      (-(x + x) - x, -(dx + dx) - dx) := by check_fwd

theorem constSmul (x dx c : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => c • z) x (c • x) (x, dx) (c • x, c • dx) := by
  check_fwd

-- Regression for the eta-expanded `(c • ·)` query shape. Candidate preparation uses the standard
-- meta telescope and one configured conclusion unification, matching production application.
run_meta do
  let info ← getConstInfo ``constSmul
  forallTelescope info.type fun _ target => do
    let args := target.getAppArgs
    let mkGoal := do
      let output ← mkFreshExprSyntheticOpaqueMVar (← inferType args[18]!)
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN target.getAppFn (args.set! 18 output))
      return (output, proofGoal, (← recognize proofGoal.mvarId!).goal)
    let (_, _, probe) ← mkGoal
    let candidates ← ((lookupM probe).run {}).run' {}
    unless candidates.any (·.name == ``NumLean.hasFwdDeriv_const_smul) do
      throwError "eta-expanded const-smul target did not retrieve the specialized theorem"
    let theoremConst ← mkConstWithFreshMVarLevels ``NumLean.hasFwdDeriv_const_smul
    let (_, _, conclusion) ← forallMetaTelescope (← inferType theoremConst)
    let candidateOutput ← mkFreshExprMVar (some (← inferType args[18]!))
    unless ← withTransparency .reducible <| isDefEq conclusion (mkApp probe.abstractedTarget candidateOutput) do
      throwError "retrieved const-smul theorem did not unify with the eta-expanded target"
    let (_, _, goal) ← mkGoal
    let (result, state) ← ((synthesize goal).run { config := { transparency := .reducible } }).run {}
    if result.proof.isNone then
      throwError "eta-expanded const-smul synthesis did not produce a proof"
    unless (state.statistics.successfulRules.get? ``NumLean.hasFwdDeriv_const_smul).getD 0 == 1 do
      throwError "eta-expanded const-smul target did not select the specialized theorem"

theorem smulConst (x dx c : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => z • c) x (x • c) (x, dx) (x • c, dx • c) := by
  check_fwd

theorem generalSmul (x c : ℝ) (y : ℝ × ℝ) (xdx cdc : ℝ × ℝ)
    (ydy : (ℝ × ℝ) × (ℝ × ℝ)) (s : ℝ → ℝ) (f : ℝ → ℝ × ℝ)
    (hc : HasFwdDeriv ℝ s x c xdx cdc)
    (hf : HasFwdDeriv ℝ f x y xdx ydy) :
    HasFwdDeriv ℝ (fun z => s z • f z) x (c • y) xdx
      (let (c, dc) := cdc
       let (y, dy) := ydy
       (c • y, c • dy + dc • y)) := by check_fwd

theorem cubic (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => z * z * z) x (x * x * x) (x, dx)
      (x * x * x, (x * x) • dx + x • (x • dx + x • dx)) := by check_fwd

theorem product (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => (z, -z)) x (x, -x) (x, dx)
      ((x, -x), (dx, -dx)) := by check_fwd

theorem fstSnd (a b da db : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ × ℝ => (z.1, z.2)) (a, b) (a, b)
      ((a, b), (da, db)) ((a, b), (da, db)) := by check_fwd

theorem composition (x dx : ℝ) (g f : ℝ → ℝ) (dy dz : ℝ)
    (hg : HasFwdDeriv ℝ g x (g x) (x, dx) (g x, dy))
    (hf : HasFwdDeriv ℝ f (g x) (f (g x)) (g x, dy) (f (g x), dz)) :
    HasFwdDeriv ℝ (fun t => f (g t)) x (f (g x)) (x, dx) (f (g x), dz) := by
  check_fwd

theorem dependentLet (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => let y := z + z; y * z) x
      (let y := x + x; y * x) (x, dx)
      (let y := x + x; let dy := dx + dx; (y * x, y • dx + x • dy)) := by check_fwd

theorem nestedLet (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => let y := z + z; let w := y * z; (w, y)) x
      (let y := x + x; let w := y * x; (w, y)) (x, dx)
      (let y := x + x; let dy := dx + dx; let w := y * x
       let dw := y • dx + x • dy; ((w, y), (dw, dy))) := by check_fwd

theorem applyRule (x dx : Fin 3 → ℝ) (i : Fin 3) :
    HasFwdDeriv ℝ (fun z : Fin 3 → ℝ => z i) x (x i) (x, dx) (x i, dx i) := by
  check_fwd

theorem piRule (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => fun _ : Fin 3 => z) x
      (fun _ : Fin 3 => x) (x, dx)
      (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ℝ) (fun _ => ℝ)
        (fun _ => (x, dx))) := by check_fwd

theorem finiteSum (u : Finset (Fin 3)) (x dx : ℝ) :
    HasFwdDeriv ℝ (∑ _i ∈ u, fun z : ℝ => z) x
      (∑ _i ∈ u, x) (x, dx)
      (∑ _i ∈ u, (x, dx)) := by check_fwd

theorem innerProduct (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => inner ℝ z z) x (inner ℝ x x) (x, dx)
      (inner ℝ x x, inner ℝ x dx + inner ℝ dx x) := by check_fwd

theorem normSq (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => ‖z‖ ^ 2) x (‖x‖ ^ 2) (x, dx)
      (‖x‖ ^ 2, 2 • inner ℝ x dx) := by check_fwd

-- Projection dispatch: none, all, contiguous, and sparse dependency sets.
theorem projectionNone (a b da db c : ℝ) :
    HasFwdDeriv ℝ (fun _ : ℝ × ℝ => c) (a, b) c ((a, b), (da, db)) (c, 0) := by
  check_fwd

theorem projectionAll (a b da db : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ × ℝ => z) (a, b) (a, b)
      ((a, b), (da, db)) ((a, b), (da, db)) := by check_fwd

theorem projectionContiguous (a b c d da db dc dd : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × ℝ)) => (z.2.1, z.2.2.1))
      (a, (b, (c, d))) (b, c) ((a, (b, (c, d))), (da, (db, (dc, dd))))
      ((b, c), (db, dc)) := by check_fwd

theorem projectionSparse (a b c d da db dc dd : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × ℝ)) => (z.1, z.2.2.2))
      (a, (b, (c, d))) (a, d) ((a, (b, (c, d))), (da, (db, (dc, dd))))
      ((a, d), (da, dd)) := by check_fwd

theorem localAssumption (x dx y dy : ℝ) (f : ℝ → ℝ)
    (h : HasFwdDeriv ℝ f x y (x, dx) (y, dy)) :
    HasFwdDeriv ℝ f x y (x, dx) (y, dy) := by check_fwd

private theorem impossibleCandidate (x dx : ℝ) (_ : False) :
    HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) (x + x, 37) := by
  contradiction

attribute [fwd_deriv 5000] impossibleCandidate

-- The impossible high-priority candidate must roll back before the production addition rule wins.
theorem sideConditionFallback (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) (x + x, dx + dx) := by
  check_fwd

set_option linter.unusedVariables false in
example (x dx : ℝ) (unknownFn : ℝ → ℝ) : True := by
  fail_if_success
    have : HasFwdDeriv ℝ unknownFn x (unknownFn x) (x, dx) ?_ := by fwd_deriv
  trivial

-- Literal user syntax smoke test, independent of the explicit-output meta elaborator above.
example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z * z) x (x * x) (x, dx) ?_ := by fwd_deriv
  trivial

/-- error: @[fwd_deriv] requires a theorem whose conclusion is a fully applied NumLean.HasFwdDeriv, got
  True -/
#guard_msgs in
@[fwd_deriv] theorem malformedRule : True := trivial

private def compareModes (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  forallTelescope info.type fun _ target => do
    let args := target.getAppArgs
    let outputType ← inferType args.back!
    let runMode (mode : ProofMode) : MetaM Result := do
      let output ← mkFreshExprSyntheticOpaqueMVar outputType
      let goal ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN target.getAppFn (args.set! (args.size - 1) output))
      let recognized ← recognize goal.mvarId!
      ((synthesize recognized.goal).run { config := { proof := mode } }).run' {}
    let fullResult ← runMode ProofMode.full
    let syntheticResult ← runMode ProofMode.synthetic
    unless ← isDefEq fullResult.ydy syntheticResult.ydy do
      throwError "{declName}: full and synthetic generated outputs differ"
    unless ← isDefEq fullResult.ydy args.back! do
      throwError "{declName}: meta output does not match the explicit expected output"
    if fullResult.proof.isNone || syntheticResult.proof.isSome then
      throwError "{declName}: proof modes returned the wrong proof payload"
    let some proof := fullResult.proof | unreachable!
    if fullResult.ydy.hasExprMVar || proof.hasExprMVar ||
        (← hasUnresolvedLevelMVars fullResult.ydy) || (← hasUnresolvedLevelMVars proof) then
      throwError "{declName}: full result retained unresolved metavariables"

run_meta for name in #[``identity, ``constant, ``addSubNeg, ``constSmul, ``smulConst,
    ``generalSmul, ``cubic, ``product, ``fstSnd, ``composition, ``dependentLet, ``nestedLet,
    ``applyRule, ``piRule, ``finiteSum, ``innerProduct, ``normSq, ``projectionNone,
    ``projectionAll, ``projectionContiguous, ``projectionSparse, ``localAssumption,
    ``sideConditionFallback] do
  compareModes name

-- Lets must remain visible in generated output; zeta expansion here would duplicate cubic work.
private partial def containsLet : Expr → Bool
  | .letE .. => true
  | .app f a => containsLet f || containsLet a
  | .lam _ t b _ | .forallE _ t b _ => containsLet t || containsLet b
  | .mdata _ b | .proj _ _ b => containsLet b
  | _ => false

run_meta do
  let info ← getConstInfo ``nestedLet
  forallTelescope info.type fun _ target => do
    let args := target.getAppArgs
    let output ← mkFreshExprSyntheticOpaqueMVar (← inferType args.back!)
    let goal ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN target.getAppFn (args.set! (args.size - 1) output))
    let recognized ← recognize goal.mvarId!
    let result ← ((synthesize recognized.goal).run {}).run' {}
    unless containsLet result.ydy do
      throwError "nested let output lost its sharing binders"

end NumLean.Tactic.FwdDeriv.CorrectnessTest
