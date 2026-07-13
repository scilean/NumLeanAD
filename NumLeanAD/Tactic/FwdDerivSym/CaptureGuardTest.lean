import NumLeanAD.Tactic.FwdDerivSym.Realize

namespace NumLean.Tactic.FwdDerivSym.CaptureGuardTest

open Lean Meta NumLean.Tactic.FwdDerivSym

opaque guardOp : (ℝ → ℝ) → ℝ → ℝ

axiom constSmulIndependentTarget (x dx c : ℝ) (out : (ℝ × ℝ) × (ℝ × ℝ)) :
  NumLean.HasFwdDeriv ℝ (fun z : ℝ => (let q := c; q) • (z, z)) x
    (c • (x, x)) (x, dx) out

axiom constSmulCaptureTarget (x dx : ℝ) (out : (ℝ × ℝ) × (ℝ × ℝ)) :
  NumLean.HasFwdDeriv ℝ (fun z : ℝ => (let q := z; q) • (z, z)) x
    (x • (x, x)) (x, dx) out

axiom smulConstIndependentTarget (x dx c : ℝ) (out : ℝ × ℝ) :
  NumLean.HasFwdDeriv ℝ (fun z : ℝ => z • (let q := c; q)) x (x • c) (x, dx) out

axiom smulConstCaptureTarget (x dx : ℝ) (out : ℝ × ℝ) :
  NumLean.HasFwdDeriv ℝ (fun z : ℝ => z • (let q := z; q)) x (x • x) (x, dx) out

axiom normSqIndependentTarget [TopologicalSpace Nat] [FiberedAddTorsor ℝ Nat]
    (x : Nat) (dx c : ℝ) (out : ℝ × ℝ) :
  NumLean.HasFwdDeriv ℝ (fun _ : Nat => ‖c‖ ^ (let n := 2; n)) x (‖c‖ ^ 2) (x, dx) out

axiom normSqCaptureTarget [TopologicalSpace Nat] [FiberedAddTorsor ℝ Nat]
    (x : Nat) (dx c : ℝ) (out : ℝ × ℝ) :
  NumLean.HasFwdDeriv ℝ (fun z : Nat => ‖c‖ ^ (let n := z; n)) x (‖c‖ ^ x) (x, dx) out

@[fwd_deriv 4000] axiom higherOrderIndependent (c x dx : ℝ) :
    NumLean.HasFwdDeriv ℝ (fun z => guardOp (fun _ => c) z) x
      (guardOp (fun _ => c) x) (x, dx) (guardOp (fun _ => c) x, dx)

@[fwd_deriv 3990] axiom higherOrderDependent (x dx : ℝ) :
    NumLean.HasFwdDeriv ℝ (fun z => guardOp (fun w => z + w) z) x
      (guardOp (fun w => x + w) x) (x, dx) (guardOp (fun w => x + w) x, dx)

private def rule! (db : CompiledRules) (name : Name) : MetaM BackwardRule :=
  match db.rules.find? (·.name == name) with
  | some rule => pure rule
  | none => throwError "capture-guard test rule is missing: {name}"

private def openTarget (conclusion : Expr) : MetaM Expr := do
  let conclusion ← whnf conclusion
  let args := conclusion.getAppArgs
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN conclusion.getAppFn (args.set! 18 output))

private def replaceIndependentArg (rule : BackwardRule) (target : Expr)
    (replacement : Expr → Expr → Expr) : MetaM Expr := do
  let some guard := rule.productionShapeGuard?
    | throwError "rule {rule.name} has no capture guard"
  let some index := guard.independentArgs[0]?
    | throwError "rule {rule.name} has an empty capture guard"
  let targetArgs := target.getAppArgs
  let .lam name type body bi := normalizeMatchRoot targetArgs[14]!
    | throwError "guarded target is not a lambda"
  let bodyArgs := body.getAppArgs
  unless body.getAppFn.constName? == some guard.head && bodyArgs.size == guard.arity do
    throwError "guarded target application shape changed"
  let nextBody := mkAppN body.getAppFn (bodyArgs.set! index (replacement type bodyArgs[index]!))
  let fn := Expr.lam name type nextBody bi
  pure (mkAppN target.getAppFn (targetArgs.set! 14 fn))

private def probe (db : CompiledRules) (rule : BackwardRule) (target : Expr)
    (expectGuard expectRaw : Bool) : MetaM ProductionSelection := do
  Sym.SymM.run do
    let lineage ← registerContext (← getLCtx)
    let .ok search ← prepareProductionSearch target lineage true true true
      | throwError "capture-guard probe target failed sanitation"
    let result ← debugCaptureGuardProbe rule search
    unless result == (expectGuard, expectRaw) do
      throwError "capture/raw disagreement for {rule.name}: expected={(expectGuard, expectRaw)}, got={result}"
    selectProductionRecipe db search

private def skipCount (selection : ProductionSelection) : Nat :=
  selection.attempts.foldl (init := 0) fun count attempt =>
    count + attempt.stats.coarseCaptureSkips

private def compareDiagnostics (db : CompiledRules) (target : Expr) : MetaM Unit := do
  let run (enabled : Bool) := Sym.SymM.run do
    let lineage ← registerContext (← getLCtx)
    let .ok search ← prepareProductionSearch target lineage true true enabled
      | throwError "capture diagnostic target failed sanitation"
    selectProductionRecipe db search
  let off ← run false
  let on ← run true
  unless off.recipe?.isNone == on.recipe?.isNone && off.orderedFailures == on.orderedFailures &&
      off.rejectionCounts == on.rejectionCounts && off.primaryFailure? == on.primaryFailure? &&
      off.rejectionSummary == on.rejectionSummary do
    throwError "capture guard changed unsupported diagnostics"
  let render (selection : ProductionSelection) : MetaM String := Sym.SymM.run do
    try
      selection.ensureSupported 100 10000
      pure "supported"
    catch ex => ex.toMessageData.toString
  unless (← render off) == (← render on) do
    throwError "capture guard changed the rendered unsupported diagnostic"
  unless skipCount off == 0 && skipCount on > 0 do
    throwError "capture skip accounting did not distinguish guard modes"

private def compareSelected (db : CompiledRules) (target : Expr) (expected : Name) : MetaM Unit := do
  let run (enabled : Bool) := Sym.SymM.run do
    let lineage ← registerContext (← getLCtx)
    let .ok search ← prepareProductionSearch target lineage true true enabled
      | throwError "selected capture target failed sanitation"
    let selection ← selectProductionRecipe db search
    selection.ensureSupported 100 10000
    let realized ← validateAndRealize search selection true true
    pure (selection.recipe?.map (·.ruleName), selection.recipeDag?, realized)
  let off ← run false
  let on ← run true
  unless off.1 == some expected && on.1 == off.1 && off.2.1 == on.2.1 do
    throwError "capture guard changed selected rule or recipe DAG"
  unless ← isDefEq off.2.2.1 on.2.2.1 do
    throwError "capture guard changed selected proof"
  unless ← isDefEq off.2.2.2.1 on.2.2.2.1 do
    throwError "capture guard changed selected output"
  unless off.2.2.2.2.recipeFingerprint == on.2.2.2.2.recipeFingerprint do
    throwError "capture guard changed selected recipe fingerprint"

run_meta do
  let db ← getCompiledRules
  let guarded := #[``NumLean.hasFwdDeriv_const_smul, ``NumLean.hasFwdDeriv_smul_const,
    ``NumLean.hasFwdDeriv_norm_sq, ``higherOrderIndependent]
  for name in guarded do
    let rule ← rule! db name
    forallTelescope (← getConstInfo name).type fun _ conclusion => do
      let target ← openTarget conclusion
      discard <| probe db rule target false true

  let concrete := #[
    (``NumLean.hasFwdDeriv_const_smul, ``constSmulIndependentTarget, false, false),
    (``NumLean.hasFwdDeriv_const_smul, ``constSmulCaptureTarget, true, false),
    (``NumLean.hasFwdDeriv_smul_const, ``smulConstIndependentTarget, false, true),
    (``NumLean.hasFwdDeriv_smul_const, ``smulConstCaptureTarget, true, false),
    (``NumLean.hasFwdDeriv_norm_sq, ``normSqIndependentTarget, false, false),
    (``NumLean.hasFwdDeriv_norm_sq, ``normSqCaptureTarget, true, false)]
  for (ruleName, targetName, expectGuard, expectRaw) in concrete do
    let rule ← rule! db ruleName
    forallTelescope (← getConstInfo targetName).type fun _ conclusion => do
      let target ← openTarget conclusion
      discard <| probe db rule target expectGuard expectRaw
      if expectGuard then compareDiagnostics db target

  let inner ← rule! db ``NumLean.hasFwdDeriv_inner
  unless inner.productionShapeGuard?.isNone do
    throwError "inner scalar type parameter must not receive a runtime capture guard"
  forallTelescope (← getConstInfo ``NumLean.hasFwdDeriv_inner).type fun _ conclusion => do
    let target ← openTarget conclusion
    discard <| probe db inner target false true

  let independent ← rule! db ``higherOrderIndependent
  forallTelescope (← getConstInfo ``higherOrderIndependent).type fun _ conclusion => do
    let target ← openTarget conclusion
    compareSelected db target ``higherOrderIndependent
    let nestedCapture ← replaceIndependentArg independent target fun _ _ =>
      .lam `w (mkConst ``Real) (.bvar 1) .default
    discard <| probe db independent nestedCapture true false
    let nestedIndependent ← replaceIndependentArg independent target fun _ _ =>
      .lam `w (mkConst ``Real) (.bvar 0) .default
    discard <| probe db independent nestedIndependent false false

  let dependent ← rule! db ``higherOrderDependent
  unless dependent.productionShapeGuard?.isNone do
    throwError "dependent higher-order custom rule acquired a capture guard"

end NumLean.Tactic.FwdDerivSym.CaptureGuardTest
