import NumLeanAD.Tactic.FwdDerivSym.Reflect
import NumLeanAD.Tactic.FwdDerivSym.Realize

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

/-- Run all expression-bearing phases in one Sym owner and return only pointer-free data. -/
def runPipeline (goal : MVarId) (config : Config) : MetaM ReflectionReport := do
  let saved ← saveState
  try
    let result ← Lean.Meta.Sym.SymM.run do
      let start ← if config.profile then IO.monoNanosNow else pure 0
      let p ← preprocess goal config
      let preprocessingNs ← if config.profile then (· - start) <$> IO.monoNanosNow else pure 0
      let lineage ← registerContext p.localContext
      -- Reflection diagnostics are profile-only; production search owns its required target data.
      let report ← if config.profile then reflectReport p config else pure .empty
      let target ← Lean.Meta.Sym.shareCommon p.target
      let search ← match ← prepareProductionSearch target lineage config.profile
          config.debugProjectionLeafMemo config.debugCoarseCaptureGuard with
        | .ok search => pure search
        | .error reason => throwError "fwd_deriv_sym: invalid production target: {repr reason}"
      let db ← getCompiledRules
      let selection ← selectProductionRecipe db search config.maxDepth config.maxSteps
      selection.ensureSupported config.maxDepth config.maxSteps
      -- Checked commands report the collision-prone diagnostic fingerprint even without profiling.
      let realization ← validateAndRealize search selection config.profile true
      let some recipe := selection.recipe?
        | throwError "fwd_deriv_sym: unsupported: no bounded production recipe"
      let ydy := (← ppExpr recipe.output).pretty
      let recipeSummary := if config.profile then
        s!"production {recipe.ruleName} ({recipe.arguments.size} arguments)" else ""
      let recipeFingerprint := realization.2.2.recipeFingerprint
      let selectedRecipeDag? := if config.profile then selection.recipeDag? else none
      let rejectionSummary := if config.profile then selection.rejectionSummary else ""
      let totals := if config.profile then
        selection.attempts.foldl (init := ({} : ProductionPhaseStats)) fun total attempt =>
          { total with
            setupNs := total.setupNs + attempt.stats.setupNs
            patternNs := total.patternNs + attempt.stats.patternNs
            coarseCaptureSkips := total.coarseCaptureSkips + attempt.stats.coarseCaptureSkips
            recursiveDispatchNs := total.recursiveDispatchNs + attempt.stats.recursiveDispatchNs
            structuralDispatchNs := total.structuralDispatchNs + attempt.stats.structuralDispatchNs
            projectionExactStructureNs := total.projectionExactStructureNs + attempt.stats.projectionExactStructureNs
            projectionParallelDescriptorNs := total.projectionParallelDescriptorNs + attempt.stats.projectionParallelDescriptorNs
            projectionSourceStructureDecompositionNs := total.projectionSourceStructureDecompositionNs + attempt.stats.projectionSourceStructureDecompositionNs
            projectionProductProgramNs := total.projectionProductProgramNs + attempt.stats.projectionProductProgramNs
            projectionReplacementNs := total.projectionReplacementNs + attempt.stats.projectionReplacementNs
            projectionChildTargetNs := total.projectionChildTargetNs + attempt.stats.projectionChildTargetNs
            projectionChildSearchNs := total.projectionChildSearchNs + attempt.stats.projectionChildSearchNs
            projectionCompatibilityNs := total.projectionCompatibilityNs + attempt.stats.projectionCompatibilityNs
            argumentsNs := total.argumentsNs + attempt.stats.argumentsNs
            outputNs := total.outputNs + attempt.stats.outputNs
            stabilityNs := total.stabilityNs + attempt.stats.stabilityNs
            rollbackNs := total.rollbackNs + attempt.stats.rollbackNs
            resharingNs := total.resharingNs + attempt.stats.resharingNs }
        else {}
      let timingSummary ← if config.profile then
        let dimensions := selection.attempts.map fun attempt =>
          (attempt.rule, attempt.stats.termDimensions, attempt.stats.universeDimensions,
            attempt.stats.pendingArguments, attempt.depth, attempt.targetDagSize, attempt.rejection?)
        pure s!"total={selection.elapsedNs}ns setup={totals.setupNs} pattern={totals.patternNs} coarseCaptureSkips={totals.coarseCaptureSkips} recursiveDispatch={totals.recursiveDispatchNs} structuralDispatch={totals.structuralDispatchNs} coarseLookup={selection.coarseLookupNs} targetPreparation={selection.targetPreparationNs} cache={selection.cacheNs} arguments={totals.argumentsNs} output={totals.outputNs} stabilityCertificates={totals.stabilityNs} recipeTree={selection.recipeTreeNs} finalAudit={selection.finalAuditNs} rollback={totals.rollbackNs} resharing={totals.resharingNs} uninstrumented={selection.uninstrumentedNs} stabilityCache={selection.stabilityCacheHits}/{selection.stabilityCacheMisses} candidates={repr dimensions}"
        else pure ""
      let stats := report.stats.map fun stats =>
        let stats := { stats with preprocessingNs := preprocessingNs }
        let stats := { stats with candidatesAttempted := selection.candidatesAttempted }
        let stats := { stats with successCacheHits := selection.successCacheHits }
        let stats := { stats with failureCacheHits := selection.failureCacheHits }
        let stats := { stats with maxRecursionDepth := selection.maxRecursionDepth }
        let stats := { stats with stepsUsed := selection.stepsUsed }
        let stats := { stats with productionSetupNs := totals.setupNs }
        let stats := { stats with productionPatternNs := totals.patternNs }
        let stats := { stats with productionCoarseCaptureSkips := totals.coarseCaptureSkips }
        let stats := { stats with productionRecursiveDispatchNs := totals.recursiveDispatchNs }
        let stats := { stats with productionStructuralDispatchNs := totals.structuralDispatchNs }
        let stats := { stats with productionProjectionExactStructureNs := totals.projectionExactStructureNs }
        let stats := { stats with productionProjectionParallelDescriptorNs := totals.projectionParallelDescriptorNs }
        let stats := { stats with productionProjectionSourceStructureDecompositionNs := totals.projectionSourceStructureDecompositionNs }
        let stats := { stats with productionProjectionProductProgramNs := totals.projectionProductProgramNs }
        let stats := { stats with productionProjectionReplacementNs := totals.projectionReplacementNs }
        let stats := { stats with productionProjectionChildTargetNs := totals.projectionChildTargetNs }
        let stats := { stats with productionProjectionChildSearchNs := totals.projectionChildSearchNs }
        let stats := { stats with productionProjectionCompatibilityNs := totals.projectionCompatibilityNs }
        let stats := { stats with productionProjectionPromotionAuditNs := selection.projectionPromotionAuditNs }
        let stats := { stats with productionCoarseLookupNs := selection.coarseLookupNs }
        let stats := { stats with productionTargetPreparationNs := selection.targetPreparationNs }
        let stats := { stats with productionCacheNs := selection.cacheNs }
        let stats := { stats with productionRecipeTreeNs := selection.recipeTreeNs }
        let stats := { stats with productionFinalAuditNs := selection.finalAuditNs }
        let stats := { stats with productionUninstrumentedNs := selection.uninstrumentedNs }
        let stats := { stats with productionArgumentsNs := totals.argumentsNs }
        let stats := { stats with productionOutputNs := totals.outputNs }
        let stats := { stats with productionStabilityNs := totals.stabilityNs }
        let stats := { stats with productionRollbackNs := totals.rollbackNs }
        let stats := { stats with productionResharingNs := totals.resharingNs }
        let stats := { stats with productionTotalNs := selection.elapsedNs }
        { stats with
          realizationNs := realization.2.2.realizationNs
          rootClosureNs := realization.2.2.rootClosureNs
          rootTypeCheckNs := realization.2.2.rootTypeCheckNs
          realizedProofDagNodes := realization.2.2.proofDagNodes
          realizedProofRepeatedEdges := realization.2.2.proofRepeatedEdges
          checkedProofs := 1
          fingerprintDagNs := realization.2.2.fingerprintDagNs }
      let report := { report with ydy := ydy }
      let report := { report with recipeSummary := recipeSummary }
      let report := { report with recipeFingerprint := recipeFingerprint }
      let report := { report with selectedRecipeDag? := selectedRecipeDag? }
      let report := { report with productionRejections := rejectionSummary }
      let report := { report with productionTimings := timingSummary }
      pure { report with stats := stats }
    restoreState saved
    pure result
  catch ex =>
    restoreState saved
    throw ex

end NumLean.Tactic.FwdDerivSym
