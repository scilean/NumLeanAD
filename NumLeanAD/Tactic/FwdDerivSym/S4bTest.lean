import NumLeanAD.Tactic.FwdDerivSym.ProductionMatch

namespace NumLean.Tactic.FwdDerivSym.S4bTest

open Lean Meta NumLean.Tactic.FwdDerivSym

opaque fixtureFn (x : ℝ) : ℝ → ℝ
opaque x0 : ℝ
opaque dx0 : ℝ
opaque xy0 : ℝ × ℝ
opaque xydxy0 : (ℝ × ℝ) × (ℝ × ℝ)
opaque i0 : Fin 2
opaque ix0 : Fin 2 → ℝ
opaque ixdx0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)

axiom fstTarget : NumLean.HasFwdDeriv ℝ (Prod.fst : ℝ × ℝ → ℝ) xy0 xy0.1
  xydxy0 (xy0.1, xydxy0.2.1)
axiom sndTarget : NumLean.HasFwdDeriv ℝ (Prod.snd : ℝ × ℝ → ℝ) xy0 xy0.2
  xydxy0 (xy0.2, xydxy0.2.2)
axiom applyTarget : NumLean.HasFwdDeriv ℝ (fun x : Fin 2 → ℝ => x i0)
  ix0 (ix0 i0) ixdx0 (ixdx0.1 i0, ixdx0.2 i0)

@[fwd_deriv 3000] axiom premiseFree (x dx : ℝ) :
  NumLean.HasFwdDeriv ℝ (fixtureFn x) x x (x, dx) (x, dx)

opaque instanceFn [Inhabited ℝ] (x : ℝ) : ℝ → ℝ

@[fwd_deriv 2990] axiom instanceOnly [Inhabited ℝ] (x dx : ℝ) :
  NumLean.HasFwdDeriv ℝ (instanceFn x) x x (x, dx) (x, dx)

opaque recursiveFn : ℝ → ℝ

class MissingInstance where value : Nat
opaque missingFn : ℝ → ℝ
@[fwd_deriv 2970] axiom missingInstanceRule [MissingInstance] (x dx : ℝ) :
  NumLean.HasFwdDeriv ℝ missingFn x x (x, dx) (x, dx)
axiom missingInstanceTarget : NumLean.HasFwdDeriv ℝ missingFn x0 x0 (x0, dx0) (x0, dx0)

@[fwd_deriv 2980] axiom recursiveRule (x dx ydy : ℝ) (h :
    NumLean.HasFwdDeriv ℝ recursiveFn x x (x, dx) (x, ydy)) :
    NumLean.HasFwdDeriv ℝ recursiveFn x x (x, dx) (x, ydy)

axiom recursiveTarget : NumLean.HasFwdDeriv ℝ recursiveFn x0 x0 (x0, dx0) (x0, dx0)
axiom identityTarget : NumLean.HasFwdDeriv ℝ (fun x : ℝ => x) x0 x0 (x0, dx0) (x0, dx0)
axiom constantTarget : NumLean.HasFwdDeriv ℝ (fun _ : ℝ => x0) x0 x0 (x0, dx0) (x0, 0)

opaque cacheLeaf : ℝ → ℝ
opaque cacheWrapper : ℝ → ℝ
@[fwd_deriv 2960] axiom cacheRuleA (x dx ydy : ℝ)
    (h : NumLean.HasFwdDeriv ℝ cacheLeaf x x (x, dx) (x, ydy)) :
    NumLean.HasFwdDeriv ℝ cacheWrapper x x (x, dx) (x, ydy)
@[fwd_deriv 2950] axiom cacheRuleB (x dx ydy : ℝ)
    (h : NumLean.HasFwdDeriv ℝ cacheLeaf x x (x, dx) (x, ydy)) :
    NumLean.HasFwdDeriv ℝ cacheWrapper x x (x, dx) (x, ydy)
axiom cacheTarget : NumLean.HasFwdDeriv ℝ cacheWrapper x0 x0 (x0, dx0) (x0, dx0)

opaque transientWrapper : ℝ → ℝ
@[fwd_deriv 2940] axiom transientRuleA (x dx ydy : ℝ)
    (h : NumLean.HasFwdDeriv ℝ missingFn x x (x, dx) (x, ydy)) :
    NumLean.HasFwdDeriv ℝ transientWrapper x x (x, dx) (x, ydy)
@[fwd_deriv 2930] axiom transientRuleB (x dx ydy : ℝ)
    (h : NumLean.HasFwdDeriv ℝ missingFn x x (x, dx) (x, ydy)) :
    NumLean.HasFwdDeriv ℝ transientWrapper x x (x, dx) (x, ydy)
axiom transientTarget : NumLean.HasFwdDeriv ℝ transientWrapper x0 x0
  (x0, dx0) (x0, dx0)
axiom letMulTarget : NumLean.HasFwdDeriv ℝ
    (fun z => let shared := fixtureFn x0 z + fixtureFn x0 z; shared * shared)
    x0 ((x0 + x0) * (x0 + x0)) (x0, dx0)
    (let ydy := (x0 + x0, dx0 + dx0)
     let y := ydy.1
     let dy := ydy.2
     (y * y, y • dy + y • dy))

axiom projectionFixture (a b da db : ℝ) (out : ℝ × ℝ) :
  NumLean.HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) (a, b) a
    ((a, b), (da, db)) out

universe u vX vY vTX vTY
axiom heterogeneousProjectionFixture
    {𝕜 : Type u} {X : Type vX} {Y : Type vY} {TX : Type vTX} {TY : Type vTY}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY]
    [TopologicalSpace X] [NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor TX X]
    [TopologicalSpace Y] [NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor TY Y]
    (x : X) (y : Y) (dx : TX) (dy : TY) (out : Y × TY) :
    NumLean.HasFwdDeriv 𝕜 (fun z : X × Y => z.2) (x, y) y
      ((x, y), (dx, dy)) out

private def targetFromProof (proof : Expr) : MetaM Expr := do
  let conclusion ← whnf (← inferType proof)
  let args := conclusion.getAppArgs
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN conclusion.getAppFn (args.set! 18 output))

private def mctxSignature : MetaM (Nat × Nat × Nat × Nat × Nat) := do
  let m ← getMCtx
  pure (m.mvarCounter, m.decls.toList.length, m.eAssignment.toList.length,
    m.lAssignment.toList.length, m.dAssignment.toList.length)

private def targetFor (name : Name) : MetaM Expr := do
  let proof ← if name == ``premiseFree then mkAppM name #[mkConst ``x0, mkConst ``dx0]
    else if name == ``instanceOnly then mkAppM name #[mkConst ``x0, mkConst ``dx0]
    else if name == ``NumLean.hasFwdDeriv_fst || name == ``NumLean.hasFwdDeriv_snd then
      pure (mkConst (if name == ``NumLean.hasFwdDeriv_fst then ``fstTarget else ``sndTarget))
    else if name == ``NumLean.hasFwdDeriv_apply then pure (mkConst ``applyTarget)
    else if name == ``recursiveRule then pure (mkConst ``recursiveTarget)
    else if name == ``missingInstanceRule then pure (mkConst ``missingInstanceTarget)
    else
      let (_, _, conclusion) ← forallMetaTelescopeReducing (← getConstInfo name).type
      let conclusion ← whnf conclusion
      let args := conclusion.getAppArgs
      return mkAppN conclusion.getAppFn (args.set! 18 (← mkFreshExprMVar (some (← inferType args[18]!))))
  let conclusion ← whnf (← inferType proof)
  let args := conclusion.getAppArgs
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN conclusion.getAppFn (args.set! 18 output))

private def rule! (db : CompiledRules) (name : Name) : MetaM BackwardRule :=
  match db.rules.find? (·.name == name) with
  | some rule => pure rule
  | none => throwError "missing S4b fixture {name}"

private def runSelection (db : CompiledRules) (target : Expr) (profile : Bool := false)
    (maxDepth : Nat := 100) (maxSteps : Nat := 10000) : Sym.SymM
    (ProductionSearchContext × ProductionSelection) := do
  let lineage ← registerContext (← getLCtx)
  let prepared ← prepareProductionSearch target lineage profile
  let .ok search := prepared
    | let .error reason := prepared | unreachable!
      throwError "fixture target failed sanitation: {repr reason}"
  pure (search, ← selectProductionRecipe db search maxDepth maxSteps)

run_meta do
  let db ← getCompiledRules
  let sentinel ← mkFreshExprMVar (mkConst ``Nat)
  for name in #[``premiseFree, ``instanceOnly] do
    let target ← targetFor name
    let before ← mctxSignature
    let (selection, valid) ← Sym.SymM.run do
      let (search, selection) ← runSelection db target
      let valid ← match selection.recipe? with
        | some recipe => debugValidateProductionRecipe search recipe
        | none => pure false
      pure (selection, valid)
    unless (← mctxSignature) == before do throwError "candidate {name} leaked Meta state"
    let some recipe := selection.recipe? | throwError "supported candidate {name} was rejected"
    unless selection.elapsedNs == 0 && selection.attempts.all fun attempt =>
        attempt.stats.setupNs == 0 && attempt.stats.patternNs == 0 &&
        attempt.stats.argumentsNs == 0 && attempt.stats.outputNs == 0 &&
        attempt.stats.stabilityNs == 0 && attempt.stats.rollbackNs == 0 &&
        attempt.stats.resharingNs == 0 do
      throwError "non-profile candidate collected timing data"
    unless recipe.ruleName == name do throwError "selector chose {recipe.ruleName}, expected {name}"
    unless recipe.arguments.size == (← rule! db name).binders.size do
      throwError "recipe argument dimensions differ"
    unless recipe.universes.length == (← rule! db name).universeParams.length do
      throwError "recipe universe dimensions differ"
    if recipe.output.hasExprMVar || recipe.output.hasLevelMVar then
      throwError "recipe retained candidate metavariables"
    unless valid do
      throwError "debug theorem reconstruction failed for {name}"
    unless !(← sentinel.mvarId!.isAssigned) do throwError "candidate assigned caller sentinel"

run_meta do
  let db ← getCompiledRules
  let target ← targetFor ``recursiveRule
  let (_, selection) ← Sym.SymM.run <| runSelection db target false 100 1
  unless selection.recipe?.isNone do throwError "recursive premise unexpectedly produced a recipe"
  unless selection.orderedFailures.contains .cycle && selection.failureCacheHits == 0 &&
      selection.stepsUsed == 1 && !selection.orderedFailures.contains .stepLimit do
    throwError "cycle was not reported as a transient ordered failure: {repr selection.orderedFailures}"

run_meta do
  let db ← getCompiledRules
  unless db.rules.all fun rule =>
      rule.name != ``NumLean.hasFwdDeriv_id && rule.name != ``NumLean.hasFwdDeriv_const do
    throwError "structural identity/constant leaked into the legacy registration set"
  let idTarget ← targetFromProof (mkConst ``identityTarget)
  let (_, idSelection) ← Sym.SymM.run <| runSelection db idTarget
  let some idRecipe := idSelection.recipe? | throwError "identity structural recipe was not selected"
  unless idRecipe.structural? == some .identity do throwError "identity was not marked structural"
  let constTarget ← targetFromProof (mkConst ``constantTarget)
  let (_, constSelection) ← Sym.SymM.run <| runSelection db constTarget
  let some constRecipe := constSelection.recipe? | throwError "constant structural recipe was not selected"
  unless constRecipe.structural? == some .constant do throwError "constant was not marked structural"

run_meta do
  let db ← getCompiledRules
  let child ← mkAppM ``premiseFree #[mkConst ``x0, mkConst ``dx0]
  let addProof ← mkAppM ``NumLean.hasFwdDeriv_add #[child, child]
  let target ← targetFromProof addProof
  let (_, exactBudget) ← Sym.SymM.run <| runSelection db target true 100 2
  unless exactBudget.recipe?.isSome && exactBudget.stepsUsed == 2 &&
      exactBudget.successCacheHits > 0 do
    throwError "shared DAG did not pass at its two distinct targets: steps={exactBudget.stepsUsed}, hits={exactBudget.successCacheHits}"
  let (_, shortBudget) ← Sym.SymM.run <| runSelection db target true 100 1
  unless shortBudget.recipe?.isNone && shortBudget.stepsUsed == 1 &&
      shortBudget.orderedFailures.contains .stepLimit do
    throwError "shared DAG did not fail one below its distinct-target boundary"
  let (selection, valid) ← Sym.SymM.run do
    let (search, selection) ← runSelection db target
    let some recipe := selection.recipe? | throwError "recursive add recipe was not selected"
    pure (selection, ← debugValidateProductionRecipe search recipe selection.recipes)
  let some recipe := selection.recipe? | unreachable!
  unless recipe.ruleName == ``NumLean.hasFwdDeriv_add do throwError "wrong recursive parent rule"
  unless recipe.arguments.size == (← rule! db ``NumLean.hasFwdDeriv_add).binders.size do
    throwError "recursive recipe omitted theorem binders"
  let childIds := recipe.arguments.filterMap fun | .child id => some id | _ => none
  unless childIds.size == 2 && childIds[0]! == childIds[1]! do
    throwError "identical recursive children did not share a SolutionId"
  unless selection.recipes.size == 2 && selection.recipes.all fun r =>
      r.generation == recipe.generation && r.arenaIndex < selection.recipes.size &&
        selection.recipes[r.arenaIndex]!.arenaIndex == r.arenaIndex do
    throwError "recipe arena generations are inconsistent"
  unless selection.candidatesAttempted == selection.attempts.size do
    throwError "recursive candidate attempts were not aggregated"
  let summedPattern := selection.attempts.foldl (init := 0) fun n attempt =>
    n + attempt.stats.patternNs
  unless summedPattern == 0 do throwError "non-profile recursive attempts acquired timings"
  unless valid do throwError "recursive debug reconstruction failed"

  let second ← Sym.SymM.run do
    let (_, selection) ← runSelection db target
    pure selection
  let some secondRoot := second.recipe? | throwError "second arena search failed"
  let foreign? := secondRoot.arguments.findSome? fun
    | .child ref => some ref
    | _ => none
  let some foreign := foreign? | throwError "second arena has no child"
  let corrupted := { recipe with arguments := recipe.arguments.map fun
    | .child _ => .child foreign
    | plan => plan }
  let crossArenaAccepted ← Sym.SymM.run do
    let (search, _) ← runSelection db target
    debugValidateProductionRecipe search corrupted selection.recipes
  if crossArenaAccepted then throwError "cross-arena SolutionRef was accepted"

  let profiled ← Sym.SymM.run do
    let lineage ← registerContext (← getLCtx)
    let .ok search ← prepareProductionSearch target lineage true | throwError "profile target rejected"
    selectProductionRecipe db search
  unless profiled.successCacheHits > 0 &&
      profiled.candidatesAttempted == profiled.attempts.size &&
      profiled.maxRecursionDepth == (profiled.attempts.map (·.depth)).foldl Nat.max 0 do
    throwError "recursive attempt/depth statistics do not reconcile"
  let attemptFailures := profiled.attempts.filterMap (·.rejection?)
  unless attemptFailures == profiled.orderedFailures do
    throwError "ordered failure aggregation differs from deterministic attempt order"
  let foldedCounts := attemptFailures.foldl
      (init := ({} : Std.HashMap ProductionRejection Nat)) fun counts reason =>
    counts.insert reason (counts[reason]?.getD 0 + 1)
  unless foldedCounts.toList.all fun entry => profiled.rejectionCounts[entry.1]? == some entry.2 do
    throwError "recursive rejection counts do not reconcile"

  Sym.SymM.run do
    let rootOwner ← registerContext (← getLCtx)
    withLocalDeclD `unused (mkConst ``Real) fun _ => do
      let childOwner ← registerChildContext rootOwner (← getLCtx)
      let .ok search ← prepareProductionSearch target childOwner | throwError "child-owner target rejected"
      let promoted ← selectProductionRecipe db search
      let some root := promoted.recipe? | throwError "child-owner recipe search failed"
      unless ← debugCheckRecipePromotion promoted.recipes root rootOwner do
        throwError "closed multi-owner recipe promotion failed"

run_meta do
  let db ← getCompiledRules
  for name in #[``NumLean.hasFwdDeriv_add, ``NumLean.hasFwdDeriv_mul,
      ``NumLean.hasFwdDeriv_smul, ``recursiveRule] do
    let eligibility := (← rule! db name).productionEligibility
    unless eligibility.recursiveEligible && eligibility.forallRecursiveBinders.isEmpty &&
        eligibility.unresolvedFlatBinders.isEmpty do
      throwError "first-order recursive eligibility audit failed for {name}"
  let sumEligibility := (← rule! db ``NumLean.hasFwdDeriv_sum).productionEligibility
  unless !sumEligibility.recursiveEligible && !sumEligibility.forallRecursiveBinders.isEmpty do
    throwError "forall-recursive sum became eligible"
  let child ← mkAppM ``premiseFree #[mkConst ``x0, mkConst ``dx0]
  let smulProof ← mkAppM ``NumLean.hasFwdDeriv_smul #[child, child]
  let smulTarget ← targetFromProof smulProof
  let (selection, valid) ← Sym.SymM.run do
    let (search, selection) ← runSelection db smulTarget
    pure (selection, ← match selection.recipe? with
      | some recipe => debugValidateProductionRecipe search recipe selection.recipes
      | none => pure false)
  let some recipe := selection.recipe? | throwError "direct smul recursive probe failed"
  unless recipe.ruleName == ``NumLean.hasFwdDeriv_smul_search do
    throwError "direct smul chose {recipe.ruleName}"
  unless valid do
    throwError "direct smul recipe reconstruction failed"
  let letMulTarget ← targetFromProof (mkConst ``letMulTarget)
  let (letMulSelection, letMulValid) ← Sym.SymM.run do
    let (search, selection) ← runSelection db letMulTarget
    pure (selection, ← match selection.recipe? with
      | some recipe => debugValidateProductionRecipe search recipe selection.recipes
      | none => pure false)
  let some letMulRecipe := letMulSelection.recipe? | throwError "lambda-let mul probe failed"
  unless letMulRecipe.ruleName == ``NumLean.hasFwdDeriv_mul && letMulValid do
    throwError "lambda-let mul rule/output parity failed"

run_meta do
  let db ← getCompiledRules
  let ci ← getConstInfo ``projectionFixture
  forallTelescope ci.type fun _ conclusion => do
    let args := conclusion.getAppArgs
    let output ← mkFreshExprMVar (some (← inferType args[18]!))
    let target := mkAppN conclusion.getAppFn (args.set! 18 output)
    let (selection, valid) ← Sym.SymM.run do
      let (search, selection) ← runSelection db target
      pure (selection, ← match selection.recipe? with
        | some recipe => debugValidateProductionRecipe search recipe selection.recipes
        | none => pure false)
    let some recipe := selection.recipe? | throwError "ProductProjection recipe was not selected"
    unless recipe.structural? == some .productProjection && recipe.productProjection?.isSome &&
        recipe.arguments.countP (fun | .child _ => true | _ => false) == 1 && valid do
      throwError "ProductProjection recipe or bridge reconstruction is invalid: kind={repr recipe.structural?}, payload={recipe.productProjection?.isSome}, children={recipe.arguments.countP (fun | .child _ => true | _ => false)}, valid={valid}, rule={recipe.ruleName}"
    Sym.SymM.run do
      let (search, selection) ← runSelection db target
      let some root := selection.recipe? | throwError "projection corruption fixture failed"
      let some payload := root.productProjection? | unreachable!
      let badProgram := { root with productProjection? := some {
        payload with projection := mkConst ``x0 } }
      if ← debugValidateProductionRecipe search badProgram selection.recipes then
        throwError "corrupted ProductProjection program validated"
      let badChild := { root with arguments := root.arguments.map fun
        | .child ref => .child { ref with generation := ref.generation + 1 }
        | plan => plan }
      if ← debugValidateProductionRecipe search badChild selection.recipes then
        throwError "corrupted ProductProjection child generation validated"
      let badKind := { root with structural? := none }
      if ← debugValidateProductionRecipe search badKind selection.recipes then
        throwError "ProductProjection payload without structural kind validated"
      let badRule := { root with ruleName := ``NumLean.hasFwdDeriv_id }
      if ← debugValidateProductionRecipe search badRule selection.recipes then
        throwError "ProductProjection payload with wrong bridge rule validated"
      let badPayloadChild := { root with productProjection? := some {
        payload with child? := some { id := root.arenaIndex, generation := root.generation } } }
      if ← debugValidateProductionRecipe search badPayloadChild selection.recipes then
        throwError "ProductProjection payload with mismatched child validated"
      let childRef := root.arguments.findSome? fun
        | .child ref => some ref
        | _ => none
      let some childRef := childRef | unreachable!
      let child := selection.recipes[childRef.id]!
      let badNonProjection := { child with productProjection? := some payload }
      if ← debugValidateProductionRecipe search badNonProjection selection.recipes then
        throwError "non-projection recipe carrying a ProductProjection payload validated"

run_meta do
  let db ← getCompiledRules
  let ci ← getConstInfo ``heterogeneousProjectionFixture
  forallTelescope ci.type fun _ conclusion => do
    let args := conclusion.getAppArgs
    let output ← mkFreshExprMVar (some (← inferType args[18]!))
    let target := mkAppN conclusion.getAppFn (args.set! 18 output)
    let before ← mctxSignature
    let (selection, valid, actualType, expectedType) ← Sym.SymM.run do
      let (search, selection) ← runSelection db target
      let some recipe := selection.recipe? | throwError "heterogeneous projection was not selected"
      let saved ← Meta.saveState
      let valid ← debugValidateProductionRecipe search recipe selection.recipes
      saved.restore
      pure (selection, valid, ← inferType recipe.output, search.outputType)
    let some recipe := selection.recipe? | unreachable!
    unless recipe.structural? == some .productProjection && recipe.productProjection?.isSome && valid do
      throwError "heterogeneous ProductProjection selection/debug realization failed"
    unless ← isDefEq actualType expectedType do
      throwError "heterogeneous ProductProjection output has the wrong final type"
    unless (← mctxSignature) == before do
      throwError "heterogeneous ProductProjection leaked caller Meta state"

run_meta do
  let db ← getCompiledRules
  let child ← mkAppM ``premiseFree #[mkConst ``x0, mkConst ``dx0]
  let addProof ← mkAppM ``NumLean.hasFwdDeriv_add #[child, child]
  let target ← targetFromProof addProof
  let (_, depthLimited) ← Sym.SymM.run do
    let lineage ← registerContext (← getLCtx)
    let .ok search ← prepareProductionSearch target lineage | throwError "limit target rejected"
    pure (search, ← selectProductionRecipe db search 0 100)
  unless depthLimited.recipe?.isNone && depthLimited.rejectionCounts.contains .depthLimit do
    throwError "maxDepth=0 did not permit only the root"
  let (_, stepLimited) ← Sym.SymM.run do
    let lineage ← registerContext (← getLCtx)
    let .ok search ← prepareProductionSearch target lineage | throwError "limit target rejected"
    pure (search, ← selectProductionRecipe db search 100 0)
  unless stepLimited.recipe?.isNone && stepLimited.rejectionCounts.contains .stepLimit &&
      stepLimited.stepsUsed == 0 do
    throwError "zero shared step budget semantics changed"

run_meta do
  let db ← getCompiledRules
  let target ← targetFor ``missingInstanceRule
  let (_, selection) ← Sym.SymM.run <| runSelection db target true
  unless selection.primaryFailure? == selection.orderedFailures[0]? do
    throwError "primary failure is not the stable first ordered failure"
  unless selection.orderedFailures.any (fun | .instanceSynthesis _ => true | _ => false) &&
      selection.orderedFailures.any (· == .patternMismatch) do
    throwError "mixed stable/transient failure set was not retained"

run_meta do
  let db ← getCompiledRules
  let target ← targetFromProof (mkConst ``cacheTarget)
  let (_, selection) ← Sym.SymM.run <| runSelection db target true 100 2
  unless selection.recipe?.isNone && selection.failureCacheHits > 0 do
    throwError "stable child failure was not reused by the second parent rule: hits={selection.failureCacheHits}, failures={repr selection.orderedFailures}"
  unless selection.primaryFailure? == selection.orderedFailures[0]? do
    throwError "stable-cache primary failure order changed"
  unless selection.stepsUsed == 2 && !selection.orderedFailures.contains .stepLimit do
    throwError "failure-cache hit consumed a search step: steps={selection.stepsUsed}"

run_meta do
  let db ← getCompiledRules
  let target ← targetFromProof (mkConst ``transientTarget)
  let (_, selection) ← Sym.SymM.run <| runSelection db target true 100 2
  let transientFailures := selection.orderedFailures.countP fun
    | .instanceSynthesis _ => true
    | _ => false
  unless selection.recipe?.isNone && selection.stepsUsed == 2 &&
      selection.failureCacheHits == 0 && transientFailures >= 2 &&
      !selection.orderedFailures.contains .stepLimit do
    throwError "transient retry semantics changed: steps={selection.stepsUsed}, failures={transientFailures}, cacheHits={selection.failureCacheHits}, ordered={repr selection.orderedFailures}"

run_meta do
  let good ← targetFor ``premiseFree
  let args := good.getAppArgs
  let extra ← mkFreshExprMVar (mkConst ``Nat)
  let bad := mkAppN good.getAppFn (args.set! 15 extra)
  match ← Sym.SymM.run do
      let lineage ← registerContext (← getLCtx)
      prepareProductionSearch bad lineage with
  | .error .targetMetavariables => pure ()
  | other => throwError "non-output target metavariable sanitation changed: {repr other.isOk}"
  withLocalDeclD `localX (mkConst ``Real) fun localX => do
    let localProof ← mkAppM ``premiseFree #[localX, mkConst ``dx0]
    let localConclusion ← whnf (← inferType localProof)
    let localArgs := localConclusion.getAppArgs
    let output ← mkFreshExprMVar (some (← inferType localArgs[18]!))
    let localTarget := mkAppN localConclusion.getAppFn (localArgs.set! 18 output)
    let .ok search ← Sym.SymM.run do
        let localLineage ← registerContext (← getLCtx)
        prepareProductionSearch localTarget localLineage
      | throwError "real local-context target was rejected"
    unless search.allowedFVars.contains localX.fvarId! do
      throwError "local-context scope cache omitted target local"

run_meta do
  Sym.SymM.run do
    let root ← registerContext (← getLCtx)
    let (left, leftVar) ← withLocalDeclD `left (mkConst ``Real) fun leftVar => do
      pure (← registerChildContext root (← getLCtx), leftVar)
    let (right, rightVar) ← withLocalDeclD `right (mkConst ``Real) fun rightVar => do
      pure (← registerChildContext root (← getLCtx), rightVar)
    unless (← checkScopeTranslation left root (mkConst ``x0)).isOk do
      throwError "closed child root did not translate to its ancestor"
    match ← checkScopeTranslation left root leftVar with
    | .error _ => pure () | .ok _ => throwError "child-local escaped into ancestor"
    match ← checkScopeTranslation left right leftVar with
    | .error _ => pure () | .ok _ => throwError "sibling scope translation was accepted"
    match ← checkScopeTranslation { index := 1000000 } root rightVar with
    | .error _ => pure () | .ok _ => throwError "forged source context was accepted"

run_meta do
  let db ← getCompiledRules
  let target ← targetFor ``premiseFree
  Sym.SymM.run do
    let (search, selection) ← runSelection db target
    let some recipe := selection.recipe? | throwError "corruption fixture did not match"
    unless ← debugValidateProductionRecipe search recipe do throwError "valid recipe failed"
    let wrongRule := { recipe with ruleName := ``NumLean.hasFwdDeriv_snd }
    if ← debugValidateProductionRecipe search wrongRule then throwError "wrong rule validated"
    let wrongUniverse := { recipe with universes := [.succ .zero] }
    if ← debugValidateProductionRecipe search wrongUniverse then throwError "wrong universe validated"
    let wrongArgs := { recipe with arguments := recipe.arguments.set! 0 (.expression (mkConst ``dx0)) }
    if ← debugValidateProductionRecipe search wrongArgs then throwError "wrong arguments validated"
    let wrongOutput := { recipe with output := mkConst ``dx0 }
    if ← debugValidateProductionRecipe search wrongOutput then throwError "wrong output validated"
    withLocalDeclD `escaped (mkConst ``Real) fun escaped => do
      let escapedRecipe := { recipe with output := escaped }
      if ← debugValidateProductionRecipe search escapedRecipe then
        throwError "escaped temporary local validated"

run_meta do
  let db ← getCompiledRules
  let assigned ← mkFreshExprMVar (mkConst ``Nat)
  assigned.mvarId!.assign (mkNatLit 7)
  Sym.SymM.run do
    modifyDomainState fun state => { state with sharingChecks := {
      state.sharingChecks with uniqueDagNodes := 991 } }
    discard <| Sym.shareCommon (mkApp (mkConst ``Nat.succ) (mkNatLit 0))
    let contextCount := (← getDomainState).contexts.size
    for name in #[``premiseFree, ``recursiveRule, ``missingInstanceRule,
        ``NumLean.hasFwdDeriv_fst, ``NumLean.hasFwdDeriv_snd, ``NumLean.hasFwdDeriv_apply] do
      let target ← targetFor name
      let before ← mctxSignature
      let (_, selection) ← runSelection db target
      unless (← mctxSignature) == before do throwError "candidate {name} leaked Meta state"
      if name == ``missingInstanceRule then
        unless selection.attempts.any fun attempt =>
            attempt.rejection?.any fun | .instanceSynthesis _ => true | _ => false do
          throwError "instance synthesis failure was not classified"
      let state ← getDomainState
      unless state.sharingChecks.uniqueDagNodes == 991 && state.contexts.size >= contextCount do
        throwError "candidate transaction damaged seeded domain state"
  unless ← assigned.mvarId!.isAssigned do throwError "pre-existing assignment was rolled back"

run_meta do
  let assigned ← mkFreshExprMVar (mkConst ``Nat)
  assigned.mvarId!.assign (mkNatLit 11)
  let before ← mctxSignature
  Sym.SymM.run do
    modifyDomainState fun state => { state with sharingChecks := {
      state.sharingChecks with uniqueDagNodes := 313 } }
    let checkRestored : Sym.SymM Unit := do
      unless (← getDomainState).sharingChecks.uniqueDagNodes == 313 do
        throwError "transaction did not restore seeded extension state"
      unless (← mctxSignature) == before do throwError "transaction did not restore Meta state"
    let success ← runOwnerLocalTransaction false do
      modifyDomainState fun state => { state with sharingChecks := {
        state.sharingChecks with uniqueDagNodes := 0 } }
      let candidateMVar ← mkFreshExprMVar (mkConst ``Nat)
      candidateMVar.mvarId!.assign (mkNatLit 1)
      pure 7
    unless success.isOk do throwError "successful transaction failed"
    checkRestored
    let ordinary ← runOwnerLocalTransaction false
      (throwError "ordinary candidate failure" : Sym.SymM Unit)
    match ordinary with
    | .error _ => pure ()
    | .ok _ => throwError "ordinary exception was not retained as diagnostic data"
    checkRestored
    let fatal ← runOwnerLocalTransaction false
      (throw (Exception.internal Lean.Meta.isDefEqStuckExceptionId) : Sym.SymM Unit)
    match fatal with
    | .error (.internal id _, _) =>
      unless id == Lean.Meta.isDefEqStuckExceptionId do throwError "wrong fatal exception propagated"
    | _ => throwError "fatal internal exception was swallowed"
    checkRestored

run_meta do
  let before ← mctxSignature
  Sym.SymM.run do
    modifyDomainState fun state => { state with sharingChecks := {
      state.sharingChecks with uniqueDagNodes := 719 } }
    let checkRestored : Sym.SymM Unit := do
      unless (← getDomainState).sharingChecks.uniqueDagNodes == 719 &&
          (← mctxSignature) == before do
        throwError "checked owner-local transaction leaked state"
    for expected in #[none, some 3] do
      let result ← runOwnerLocalTransactionChecked false do
        modifyDomainState fun state => { state with sharingChecks := {
          state.sharingChecks with uniqueDagNodes := 0 } }
        discard <| mkFreshExprMVar (mkConst ``Nat)
        return expected
      match result with
      | .ok actual _ => unless actual == expected do throwError "explicit early result changed"
      | .ordinaryFailure .. => throwError "explicit early result became an exception"
      checkRestored
    let ordinary ← runOwnerLocalTransactionChecked false
      (throwError "malformed tangent product topology" : Sym.SymM Unit)
    match ordinary with
    | .ordinaryFailure _ message _ =>
      unless message == "malformed tangent product topology" do
        throwError "ordinary construction diagnostic changed: {message}"
    | .ok .. => throwError "ordinary construction exception was swallowed"
    checkRestored
    let propagated ← try
        discard <| runOwnerLocalTransactionChecked false
          (throw (Exception.internal Lean.Meta.isDefEqStuckExceptionId) : Sym.SymM Unit)
        pure false
      catch ex => pure <| match ex with
        | .internal id _ => id == Lean.Meta.isDefEqStuckExceptionId
        | _ => false
    unless propagated do throwError "checked transaction did not propagate a fatal exception"
    checkRestored
  match projectionExceptionReason
      "fwd_deriv_sym: product calculus coherence rejection: incompatible topology" with
  | .productCoherence "incompatible topology" => pure ()
  | other => throwError "coherence exception classification changed: {repr other}"
  match projectionExceptionReason "fwd_deriv_sym: malformed tangent product topology" with
  | .exception message =>
    unless message == "ProductProjection dispatch failed: fwd_deriv_sym: malformed tangent product topology" do
      throwError "ordinary ProductProjection diagnostic changed: {message}"
  | other => throwError "ordinary ProductProjection exception was not recorded: {repr other}"

run_meta do
  let db ← getCompiledRules
  let registered := NumLean.Tactic.FwdDeriv.registeredTheorems (← getEnv)
  let eligible := db.rules.filterMap fun rule =>
    if rule.productionEligibility.flatEligible then some rule.name else none
  let mut supported := #[]
  let mut rejected : Std.HashMap String Nat := {}
  for name in #[``premiseFree, ``instanceOnly, ``NumLean.hasFwdDeriv_fst,
      ``NumLean.hasFwdDeriv_snd, ``NumLean.hasFwdDeriv_apply] do
    let target ← targetFor name
    let (selection, valid) ← Sym.SymM.run do
      let (search, selection) ← runSelection db target
      let valid ← match selection.recipe? with
        | some recipe => debugValidateProductionRecipe search recipe
        | none => pure false
      pure (selection, valid)
    match selection.recipe?, selection.attempts.back?.bind (·.rejection?) with
    | some _, _ =>
      unless valid do
        throwError "production audit debug validation failed for {name}"
      supported := supported.push name
    | none, some reason =>
      let key := toString (repr reason)
      rejected := rejected.insert key (rejected[key]?.getD 0 + 1)
    | _, _ => throwError "candidate returned neither recipe nor rejection"
  logInfo m!"S4b production coverage: staticallyEligible={eligible}; closedProbeSupported={supported}; probeRejected={rejected.toList}; registered={registered.size}"

end NumLean.Tactic.FwdDerivSym.S4bTest
