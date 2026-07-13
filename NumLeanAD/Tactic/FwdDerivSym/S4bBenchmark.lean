import NumLeanAD.Tactic.FwdDerivSym.S4bTest
import NumLeanAD.Tactic.FwdDerivSym.Realize

namespace NumLean.Tactic.FwdDerivSym.S4bBenchmark

open Lean Meta NumLean.Tactic.FwdDerivSym

private def percentile (samples : Array Nat) (percent : Nat) : Nat :=
  let sorted := samples.qsort (· < ·)
  sorted[((sorted.size - 1) * percent / 100).min (sorted.size - 1)]!

/-- Benchmark-only lower bound: replay an already selected immutable arena through the realizer. -/
private def replaySelected (search : ProductionSearchContext) (selection : ProductionSelection) :
    Sym.SymM Unit := do
  match ← runOwnerLocalTransaction false do
      discard <| validateAndRealize search selection false false with
  | .ok _ => pure ()
  | .error (ex, _) => throw ex

private def targetFor (name : Name) : MetaM Expr := do
  let proof ← if name == ``S4bTest.premiseFree || name == ``S4bTest.instanceOnly then
      mkAppM name #[mkConst ``S4bTest.x0, mkConst ``S4bTest.dx0]
    else if name == ``NumLean.hasFwdDeriv_fst then pure (mkConst ``S4bTest.fstTarget)
    else if name == ``NumLean.hasFwdDeriv_snd then pure (mkConst ``S4bTest.sndTarget)
    else pure (mkConst ``S4bTest.applyTarget)
  let conclusion ← whnf (← inferType proof)
  let args := conclusion.getAppArgs
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN conclusion.getAppFn (args.set! 18 output))

run_meta do
  let db ← getCompiledRules
  let target ← targetFor ``S4bTest.premiseFree
  let (plainNs, profiledNs) ← Sym.SymM.run do
    let lineage ← registerContext (← getLCtx)
    let .ok plain ← prepareProductionSearch target lineage false
      | throwError "no-profile benchmark target sanitation failed"
    let .ok profiled ← prepareProductionSearch target lineage true
      | throwError "profile benchmark target sanitation failed"
    let start ← IO.monoNanosNow
    for _ in [:100] do
      let selection ← selectProductionRecipe db plain
      unless selection.recipe?.isSome && selection.elapsedNs == 0 && selection.attempts.isEmpty &&
          selection.candidatesAttempted == 0 && selection.successCacheHits == 0 &&
          selection.stabilityCacheHits == 0 && selection.targetPreparationNs == 0 do
        throwError "profile=false retained optional search work"
    let plainNs := (← IO.monoNanosNow) - start
    let start ← IO.monoNanosNow
    for _ in [:100] do discard <| selectProductionRecipe db profiled
    pure (plainNs, (← IO.monoNanosNow) - start)
  logInfo m!"S4 no-profile benchmark (100 selections): plain={plainNs}ns profiled={profiledNs}ns"

private def rawPattern (rule : BackwardRule) (search : ProductionSearchContext) : Sym.SymM Unit := do
  let metaSaved ← Meta.saveState
  let symSaved : Sym.State ← get
  let output ← mkFreshExprMVar (some search.outputType)
  let target := mkAppN search.target.getAppFn (search.targetArgs.set! 18 output)
  discard <| rule.productionPattern.unify? target
  metaSaved.restore
  set symSaved

private def legacyValidated (name : Name) (target : Expr) : MetaM Unit := do
  let saved ← Meta.saveState
  let ci ← getConstInfo name
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let type := ci.type.instantiateLevelParams ci.levelParams us
  let (args, _, conclusion) ← forallMetaTelescopeReducing type
  if ← isDefEq (← whnf conclusion) target then
    let proof := mkAppN (mkConst name us) args
    discard <| isDefEq (← inferType proof) target
  saved.restore

run_meta do
  -- Excludes compilation, target preparation, debug validation, and rendering.
  -- Each measured batch interleaves raw, complete, and legacy-validated paths.
  let db ← getCompiledRules
  let fixtures := #[``S4bTest.premiseFree, ``S4bTest.instanceOnly,
    ``NumLean.hasFwdDeriv_fst, ``NumLean.hasFwdDeriv_snd, ``NumLean.hasFwdDeriv_apply]
  for name in fixtures do
    let target ← targetFor name
    let rule := db.rules.find? (·.name == name) |>.get!
    let (rawSamples, completeSamples, legacySamples, phaseTotals) ← Sym.SymM.run do
      let lineage ← registerContext (← getLCtx)
      let .ok search ← prepareProductionSearch target lineage true | throwError "benchmark target sanitation failed"
      for _ in [:20] do
        rawPattern rule search
        discard <| selectProductionRecipe db search
        legacyValidated name target
      let mut rawSamples := #[]
      let mut completeSamples := #[]
      let mut legacySamples := #[]
      let mut phaseTotals : ProductionPhaseStats := {}
      for _ in [:25] do
        let start ← IO.monoNanosNow
        for _ in [:20] do rawPattern rule search
        rawSamples := rawSamples.push (((← IO.monoNanosNow) - start) / 20)
        let start ← IO.monoNanosNow
        for _ in [:20] do
          let selection ← selectProductionRecipe db search
          if let some attempt := selection.attempts.find? (·.rule == name) then
            phaseTotals := { phaseTotals with
              setupNs := phaseTotals.setupNs + attempt.stats.setupNs
              patternNs := phaseTotals.patternNs + attempt.stats.patternNs
              argumentsNs := phaseTotals.argumentsNs + attempt.stats.argumentsNs
              outputNs := phaseTotals.outputNs + attempt.stats.outputNs
              stabilityNs := phaseTotals.stabilityNs + attempt.stats.stabilityNs
              rollbackNs := phaseTotals.rollbackNs + attempt.stats.rollbackNs
              resharingNs := phaseTotals.resharingNs + attempt.stats.resharingNs }
        completeSamples := completeSamples.push (((← IO.monoNanosNow) - start) / 20)
        let start ← IO.monoNanosNow
        for _ in [:20] do legacyValidated name target
        legacySamples := legacySamples.push (((← IO.monoNanosNow) - start) / 20)
      pure (rawSamples, completeSamples, legacySamples, phaseTotals)
    logInfo m!"S4b benchmark {name}: raw median/p90={percentile rawSamples 50}/{percentile rawSamples 90}ns; complete median/p90={percentile completeSamples 50}/{percentile completeSamples 90}ns; legacy-validated median/p90={percentile legacySamples 50}/{percentile legacySamples 90}ns; phases(total/500) setup={phaseTotals.setupNs / 500} pattern={phaseTotals.patternNs / 500} arguments={phaseTotals.argumentsNs / 500} output={phaseTotals.outputNs / 500} stability={phaseTotals.stabilityNs / 500} rollback={phaseTotals.rollbackNs / 500} resharing={phaseTotals.resharingNs / 500}ns"

private def leftMulTarget (n : Nat) : MetaM Expr := do
  let leaf ← mkAppM ``S4bTest.premiseFree #[mkConst ``S4bTest.x0, mkConst ``S4bTest.dx0]
  let mut proof := leaf
  for _ in [1:n] do proof ← mkAppM ``NumLean.hasFwdDeriv_mul #[leaf, proof]
  let conclusion ← whnf (← inferType proof)
  let args := conclusion.getAppArgs
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN conclusion.getAppFn (args.set! 18 output))

private def smulTarget (n : Nat) : MetaM Expr := do
  let leaf ← mkAppM ``S4bTest.premiseFree #[mkConst ``S4bTest.x0, mkConst ``S4bTest.dx0]
  let mut proof := leaf
  for _ in [1:n] do proof ← mkAppM ``NumLean.hasFwdDeriv_smul #[leaf, proof]
  let conclusion ← whnf (← inferType proof)
  let args := conclusion.getAppArgs
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN conclusion.getAppFn (args.set! 18 output))

run_meta do
  let db ← getCompiledRules
  let smulRules := #[``NumLean.hasFwdDeriv_const_smul, ``NumLean.hasFwdDeriv_smul_const,
    ``NumLean.hasFwdDeriv_smul_prod_search, ``NumLean.hasFwdDeriv_smul_search]
  for n in #[16, 32, 64] do
    let target ← smulTarget n
    let (samples, profiled) ← Sym.SymM.run do
      let lineage ← registerContext (← getLCtx)
      let .ok plain ← prepareProductionSearch target lineage false
        | throwError "smul benchmark target sanitation failed"
      discard <| selectProductionRecipe db plain
      let mut samples := #[]
      for _ in [:7] do
        let start ← IO.monoNanosNow
        discard <| selectProductionRecipe db plain
        samples := samples.push ((← IO.monoNanosNow) - start)
      let .ok profile ← prepareProductionSearch target lineage true
        | throwError "smul profile target sanitation failed"
      pure (samples, ← selectProductionRecipe db profile)
    let perRule := smulRules.map fun name =>
      let attempts := profiled.attempts.filter (·.rule == name)
      let patternNs := attempts.foldl (init := 0) fun total attempt =>
        total + attempt.stats.patternNs
      let coarseCaptureSkips := attempts.foldl (init := 0) fun total attempt =>
        total + attempt.stats.coarseCaptureSkips
      let rejections := attempts.filterMap (·.rejection?) |>.foldl (init := #[])
        fun counts reason =>
          match counts.findIdx? (·.1 == reason) with
          | some i => counts.set! i (reason, counts[i]!.2 + 1)
          | none => counts.push (reason, 1)
      (name, attempts.size, patternNs, coarseCaptureSkips, rejections)
    logInfo m!"S4 smul benchmark {n}: search median/p90={percentile samples 50}/{percentile samples 90}ns; perRule={repr perRule}"

run_meta do
  let db ← getCompiledRules
  for n in #[17, 65] do
    let target ← leftMulTarget n
    let (samples, replaySamples, attributed) ← Sym.SymM.run do
      let lineage ← registerContext (← getLCtx)
      let .ok search ← prepareProductionSearch target lineage false
        | throwError "left-mul benchmark target sanitation failed"
      let selected ← selectProductionRecipe db search
      let mut samples := #[]
      let mut replaySamples := #[]
      for _ in [:5] do
        let start ← IO.monoNanosNow
        let selection ← selectProductionRecipe db search
        unless selection.recipe?.isSome do throwError "left-mul-{n} recipe search failed"
        samples := samples.push ((← IO.monoNanosNow) - start)
        let start ← IO.monoNanosNow
        replaySelected search selected
        replaySamples := replaySamples.push ((← IO.monoNanosNow) - start)
      let .ok profiledSearch ← prepareProductionSearch target lineage true
        | throwError "left-mul profile target sanitation failed"
      let attributed ← selectProductionRecipe db profiledSearch
      pure (samples, replaySamples, attributed)
    let phases := attributed.attempts.foldl (init := (0, 0, 0, 0, 0)) fun total attempt =>
      (total.1 + attempt.stats.patternNs,
       total.2.1 + attempt.stats.argumentsNs,
       total.2.2.1 + attempt.stats.outputNs,
       total.2.2.2.1 + attempt.stats.stabilityNs,
       total.2.2.2.2 + attempt.stats.rollbackNs)
    let levels := attributed.attempts.map fun attempt =>
      (attempt.depth, attempt.rule, attempt.targetDagSize, attempt.stats.patternNs,
        attempt.stats.argumentsNs)
    logInfo m!"S4 recursive benchmark left-mul-{n}: search median/p90={percentile samples 50}/{percentile samples 90}ns; immutable-replay median/p90={percentile replaySamples 50}/{percentile replaySamples 90}ns; attributed pattern/arguments/output/stability/rollback={phases.1}/{phases.2.1}/{phases.2.2.1}/{phases.2.2.2.1}/{phases.2.2.2.2}ns; stabilityCache={attributed.stabilityCacheHits}/{attributed.stabilityCacheMisses}; levels={levels}"

private def rightAssociated (values : Array Expr) : MetaM Expr := do
  let mut result := values.back!
  for i in [0:values.size - 1] do
    result ← mkAppM ``Prod.mk #[values[values.size - 2 - i]!, result]
  pure result

private def projectionAt (root : Expr) (size index : Nat) : MetaM Expr := do
  let mut value := root
  for _ in [:index] do value ← mkAppM ``Prod.snd #[value]
  if index + 1 < size then mkAppM ``Prod.fst #[value] else pure value

private def benchmarkProjection (db : CompiledRules) (n : Nat) (sparse : Bool) : MetaM Unit := do
  let type := (Array.range (2 * n)).foldr
    (fun _ body => mkForall `x .default (mkConst ``Real) body) (mkConst ``True)
  forallTelescope type fun vars _ => do
    let point ← rightAssociated vars[:n]
    let tangent ← rightAssociated vars[n:]
    let xdx ← mkAppM ``Prod.mk #[point, tangent]
    let pointType ← inferType point
    let (fn, y, tangentType) ← withLocalDeclD `z pointType fun z => do
      let first ← projectionAt z n 0
      if sparse then
        let last ← projectionAt z n (n - 1)
        pure (← mkLambdaFVars #[z] (← mkAppM ``Prod.mk #[first, last]),
          ← mkAppM ``Prod.mk #[vars[0]!, vars[n - 1]!],
          ← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real])
      else
        pure (← mkLambdaFVars #[z] first, vars[0]!, mkConst ``Real)
    let outputType ← mkAppM ``Prod #[← inferType y, tangentType]
    let output ← mkFreshExprMVar outputType
    let target ← mkAppM ``NumLean.HasFwdDeriv #[mkConst ``Real, fn, point, y, xdx, output]
    let result : Except (Array ProductionRejection) (Array Nat × Array Nat) ← Sym.SymM.run do
      let lineage ← registerContext (← getLCtx)
      let .ok search ← prepareProductionSearch target lineage false
        | throwError "projection benchmark target sanitation failed"
      let warm ← selectProductionRecipe db search
      if warm.recipe?.isNone then return Except.error warm.orderedFailures
      let mut samples := #[]
      let mut replaySamples := #[]
      for _ in [:5] do
        let start ← IO.monoNanosNow
        let selection ← selectProductionRecipe db search
        let some recipe := selection.recipe? | return Except.error selection.orderedFailures
        unless recipe.structural? == some .productProjection do
          throwError "projection benchmark selected a non-projection recipe"
        samples := samples.push ((← IO.monoNanosNow) - start)
        let start ← IO.monoNanosNow
        replaySelected search warm
        replaySamples := replaySamples.push ((← IO.monoNanosNow) - start)
      pure (Except.ok (samples, replaySamples))
    match result with
    | .ok (samples, replaySamples) =>
      logInfo m!"S4 projection benchmark {if sparse then "sparse" else "one"}-{n}: search median/p90={percentile samples 50}/{percentile samples 90}ns; immutable-replay median/p90={percentile replaySamples 50}/{percentile replaySamples 90}ns"
    | .error failures =>
      logInfo m!"S4 projection benchmark {if sparse then "sparse" else "one"}-{n}: explicitly unsupported, failures={repr failures}"

run_meta do
  let db ← getCompiledRules
  for n in #[16, 32] do
    withOptions (fun options => maxRecDepth.set options 10000) do
      benchmarkProjection db n false
      benchmarkProjection db n true

end NumLean.Tactic.FwdDerivSym.S4bBenchmark
