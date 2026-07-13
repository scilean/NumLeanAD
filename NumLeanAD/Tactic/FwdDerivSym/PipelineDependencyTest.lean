import NumLeanAD.Tactic.FwdDerivSym.ProductionMatch

namespace NumLean.Tactic.FwdDerivSym.PipelineDependencyTest

open Lean Meta

private def right (xs : Array Expr) : MetaM Expr := do
  let mut result := xs.back!
  for i in [0:xs.size - 1] do
    result ← mkAppM ``Prod.mk #[xs[xs.size - 2 - i]!, result]
  pure result

private def project (root : Expr) (size index : Nat) : MetaM Expr := do
  let mut value := root
  for _ in [:index] do value ← mkAppM ``Prod.snd #[value]
  if index + 1 < size then mkAppM ``Prod.fst #[value] else pure value

private def fixtureType (size : Nat) : Expr :=
  (Array.range (2 * size)).foldr
    (fun _ body => mkForall `v .default (mkConst ``Real) body) (mkConst ``True)

private def checkPipelineCase (size : Nat) (selected : Array Nat) : MetaM Unit :=
    withOptions (fun options => maxRecDepth.set options 10000) do
  forallTelescope (fixtureType size) fun vars _ => do
    let xs := vars[:size]
    let dxs := vars[size:2 * size]
    let x ← right xs
    let dx ← right dxs
    let y ← right (selected.map (xs[·]!))
    let xType ← inferType x
    let fn ← withLocalDeclD `z xType fun z => do
      mkLambdaFVars #[z] (← right (← selected.mapM (project z size)))
    let xdx ← mkAppM ``Prod.mk #[x, dx]
    let yType ← inferType y
    let outputType ← mkAppM ``Prod #[yType, yType]
    let output ← mkFreshExprMVar (some outputType)
    let target ← mkAppM ``NumLean.HasFwdDeriv
      #[mkConst ``Real, fn, x, y, xdx, output]
    let db ← getCompiledRules
    Lean.Meta.Sym.SymM.run do
      let target ← Lean.Meta.Sym.shareCommon target
      let args := target.getAppArgs
      let lineage ← registerContext (← getLCtx)
      let .ok search ← prepareProductionSearch target lineage
        | throwError "pipeline fixture target was rejected"
      let some structures := CalculusStructures.ofHasFwdDerivArgs args
        | throwError "missing exact calculus structures"
      let context ← reflectProductContextExact args[15]! args[0]! args[1]! args[3]! structures
      let cacheBefore ← Internal.dependencyCacheCounters
      let analysis ← analyzeDependencyDAG lineage context args[16]!
      let cacheAfterS2 ← Internal.dependencyCacheCounters
      unless cacheAfterS2.entries == cacheBefore.entries + 1 &&
          cacheAfterS2.misses == cacheBefore.misses + 1 &&
          cacheAfterS2.traversals == cacheBefore.traversals + 1 do
        throwError "pipeline dependency analysis did not populate exactly one cache entry"
      let expectedMask := (Array.range size).map selected.contains
      unless analysis.bits.toBools == expectedMask do
        throwError "pipeline {size}/{selected}: mask {analysis.bits.toBools}, expected {expectedMask}"
      let descriptor ← buildProjectionRecipe context analysis.bits args[17]! args[16]!
      unless descriptor.selectedSlots == selected do
        throwError "pipeline {size}/{selected}: selected order {descriptor.selectedSlots}"
      let selection ← selectProductionRecipe db search 100 20000
      let cacheAfterS4 ← Internal.dependencyCacheCounters
      if selected.size < size then
        unless cacheAfterS4.entries == cacheAfterS2.entries &&
            cacheAfterS4.hits == cacheAfterS2.hits + 1 &&
            cacheAfterS4.misses == cacheAfterS2.misses &&
            cacheAfterS4.traversals == cacheAfterS2.traversals do
          throwError "S4 projection dispatch did not reuse the exact S2 dependency entry: before={repr cacheAfterS2}, after={repr cacheAfterS4}"
      else unless cacheAfterS4 == cacheAfterS2 do
        throwError "all-dependent S4 dispatch unexpectedly repeated dependency analysis"
      let differentY ← Lean.Meta.Sym.shareCommon
        (← mkAppM ``HAdd.hAdd #[args[16]!, args[16]!])
      discard <| analyzeDependencyDAG lineage context differentY
      let differentContextId ← withLocalDeclD `unused (mkConst ``Real) fun _ => do
        registerChildContext lineage (← getLCtx)
      discard <| analyzeDependencyDAG differentContextId context args[16]!
      let cacheAfterMisses ← Internal.dependencyCacheCounters
      unless cacheAfterMisses.entries == cacheAfterS4.entries + 2 &&
          cacheAfterMisses.misses == cacheAfterS4.misses + 2 &&
          cacheAfterMisses.traversals == cacheAfterS4.traversals + 2 do
        throwError "different dependency output/context did not miss independently: before={repr cacheAfterS4}, after={repr cacheAfterMisses}"
      if selected.size == size then
        if let some recipe := selection.recipe? then
          if recipe.productProjection?.isSome then
            throwError "all-dependent pipeline unexpectedly compressed its input"
      else
        let some root := selection.recipe?
          | throwError "pipeline {size}/{selected}: no production recipe"
        let some payload := root.productProjection?
          | throwError "pipeline {size}/{selected}: ProductProjection was not selected"
        let exactRoots := #[payload.scalar, payload.structures.field,
          payload.structures.sourceNormedAddCommGroup, payload.structures.sourceNormedSpace,
          payload.structures.targetNormedAddCommGroup, payload.structures.targetNormedSpace,
          payload.structures.sourceTopology, payload.structures.targetTopology,
          payload.structures.sourceFiberedAddTorsor, payload.structures.targetFiberedAddTorsor]
        let targetRoots := #[args[0]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!,
          args[10]!, args[11]!, args[12]!, args[13]!]
        unless (Array.range exactRoots.size).all fun i => exactRoots[i]! == targetRoots[i]! do
          throwError "pipeline {size}/{selected}: exact calculus roots changed in the payload"
        let primal ← mkAppM ``NumLean.ProductProjection.primal #[payload.projection]
        let projected ← mkAppM' primal #[payload.parentX]
        unless ← isDefEq payload.compressedX projected do
          throwError "pipeline {size}/{selected}: projection primal does not equal compressed point"
        let parentType ← inferType payload.parentX
        let factor ← withLocalDeclD `z parentType fun z => do
          let projected ← mkAppM' primal #[z]
          mkLambdaFVars #[z] (← mkAppM' payload.restrictedFn #[projected])
        unless ← isDefEq payload.parentFn factor do
          throwError "pipeline {size}/{selected}: restricted function does not factor parent function"
        unless payload.descriptor.selectedSlots == selected do
          throwError "pipeline handoff changed selected order to {payload.descriptor.selectedSlots}"
        let expectedX ← Lean.Meta.Sym.shareCommon (← right (selected.map (xs[·]!)))
        unless Lean.Meta.Sym.isSameExpr payload.compressedX expectedX do
          throwError "pipeline {size}/{selected}: compressed point identity mismatch"
        let tangentRoot ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.snd #[args[17]!])
        let mut selectedTangents := #[]
        for slot in selected do
          let mut tangent := tangentRoot
          for _ in [:slot] do
            tangent ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.snd #[tangent])
          if slot + 1 < size then
            tangent ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.fst #[tangent])
          selectedTangents := selectedTangents.push tangent
        let expectedDx ← Lean.Meta.Sym.shareCommon (← right selectedTangents)
        let expectedXdx ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.mk #[expectedX, expectedDx])
        unless Lean.Meta.Sym.isSameExpr payload.descriptor.compressedXdx.get! expectedXdx do
          throwError "pipeline {size}/{selected}: compressed dual input identity mismatch"
        let compressedType ← inferType expectedX
        let expectedFn ← withLocalDeclD `u compressedType fun u => do
          let mut outputs := #[]
          for i in [:selected.size] do
            let mut value := u
            for _ in [:i] do value ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.snd #[value])
            if i + 1 < selected.size then
              value ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.fst #[value])
            outputs := outputs.push value
          Lean.Meta.Sym.shareCommon (← mkLambdaFVars #[u] (← right outputs))
        unless Lean.Meta.Sym.isSameExpr payload.restrictedFn expectedFn do
          throwError "pipeline {size}/{selected}: restricted child function is not identity"

run_meta do
  for (size, selected) in #[(2, #[0, 1]), (3, #[0, 2]), (3, #[1, 2]),
      (3, #[2]), (8, #[0, 7]), (8, #[2, 5, 7]), (8, #[3, 4, 5]),
      (8, Array.range 8), (16, #[0, 15]), (16, #[2, 7, 15]), (16, #[5, 6, 7]),
      (32, #[0, 31]), (32, #[15, 31]), (32, #[3, 17, 31]),
      (32, Array.range 32)] do
    try checkPipelineCase size selected
    catch ex => throwError "pipeline fixture {size}/{selected} failed: {ex.toMessageData}"
end NumLean.Tactic.FwdDerivSym.PipelineDependencyTest
