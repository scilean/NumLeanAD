import NumLeanAD.Tactic.FwdDerivSym

namespace NumLean.Tactic.FwdDerivSym.S5Test

open Lean Meta Elab Command
open NumLean

abbrev DeepProduct := ℝ × (ℝ × (ℝ × (ℝ × ℝ)))

example (a b c d e da db dc dd de : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : DeepProduct => z.2.1) (a, b, c, d, e) b
      ((a, b, c, d, e), (da, db, dc, dd, de)) ?_ := by
    fwd_deriv_sym
  trivial

private abbrev alternateTopology : TopologicalSpace ℝ :=
  TopologicalSpace.coinduced (fun x : ℝ => -x) inferInstance

private theorem alternateTopology_eq : alternateTopology = (inferInstance : TopologicalSpace ℝ) := by
  apply TopologicalSpace.ext
  funext s
  exact propext (Homeomorph.neg ℝ).isOpen_preimage

private theorem exactAlternateId (x dx : ℝ) :
    @HasFwdDeriv ℝ ℝ ℝ ℝ ℝ inferInstance Real.normedAddCommGroup inferInstance
      Real.normedAddCommGroup inferInstance inferInstance alternateTopology inferInstance
      inferInstance (fun z => z) x x (x, dx) (x, dx) := by
  rw [alternateTopology_eq]
  exact hasFwdDeriv_id (𝕜 := ℝ) x (x, dx)

private abbrev alternateTopologicalTorsor :
    @FiberedAddTorsor.TopologicalFiberedAddTorsor ℝ ℝ Real.instAddGroup
      Real.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
      alternateTopology := by
  rw [alternateTopology_eq]
  infer_instance

section CompetingInstances

local instance : TopologicalSpace ℝ := alternateTopology
local instance : @FiberedAddTorsor.TopologicalFiberedAddTorsor ℝ ℝ Real.instAddGroup
    Real.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    alternateTopology := alternateTopologicalTorsor

example (a b da db : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) (a, b) a ((a, b), (da, db)) ?_ := by
    fwd_deriv_sym
  trivial

end CompetingInstances

opaque twistedProductTorsor : FiberedAddTorsor (ℝ × ℝ) (ℝ × ℝ) := inferInstance
private abbrev reducibleTwistedProductTorsor := twistedProductTorsor

/-- error: fwd_deriv_sym: unsupported
primary reason: product calculus coherence failed
attempted rules: [NumLean.hasFwdDeriv_productProjection_compatibleSource,
 NumLean.hasFwdDeriv_fst,
 NumLean.hasFwdDeriv_apply,
 NumLean.hasFwdDeriv_comp]
limits: maxDepth=100, maxSteps=10000, depthReached=0, stepsUsed=1
rejections: product calculus coherence failed=1, pattern mismatch=2, data binder 2 is undetermined=1
coherence failures: [FiberedAddTorsor is neither the componentwise NumLean.FiberedAddTorsor.instProd constructor nor the standard homogeneous NumLean.instFiberedAddTorsor constructor; found some (NumLean.Tactic.FwdDerivSym.S5Test.twistedProductTorsor)]
---
error: Tactic `assumption` failed

case refine_1
a b da db : ℝ
⊢ ℝ × ℝ -/
#guard_msgs in
example (a b da db : ℝ) : True := by
  have : @HasFwdDeriv ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance reducibleTwistedProductTorsor inferInstance
      (fun z => z.1) (a, b) a ((a, b), (da, db)) ?_ := by
    fwd_deriv_sym
  trivial

private abbrev customExactLeafTorsor : FiberedAddTorsor ℝ ℝ := inferInstance
private abbrev customExactProductTorsor : FiberedAddTorsor (ℝ × ℝ) (ℝ × ℝ) :=
  @FiberedAddTorsor.instProd ℝ ℝ _ _ ℝ ℝ customExactLeafTorsor customExactLeafTorsor

example (a b da db : ℝ) : True := by
  have : @HasFwdDeriv ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance customExactProductTorsor inferInstance
      (fun z => z.1) (a, b) a ((a, b), (da, db)) ?_ := by
    fwd_deriv_sym
  trivial

example (x dx c : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) ?_ := by fwd_deriv_sym
  have : HasFwdDeriv ℝ (fun _ : ℝ => c) x c (x, dx) ?_ := by fwd_deriv_sym
  have : HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) ?_ := by fwd_deriv_sym
  have : HasFwdDeriv ℝ (fun z : ℝ => z * z) x (x * x) (x, dx) ?_ := by fwd_deriv_sym
  have : HasFwdDeriv ℝ (fun z : ℝ => z • c) x (x • c) (x, dx) ?_ := by fwd_deriv_sym
  trivial

example (x dx : ℝ × ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) x x.1 (x, dx) ?_ := by fwd_deriv_sym
  have : HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.2) x x.2 (x, dx) ?_ := by fwd_deriv_sym
  have : HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1 + z.1) x (x.1 + x.1) (x, dx) ?_ := by
    fwd_deriv_sym
  trivial

example (x dx : Fin 3 → ℝ) (i : Fin 3) : True := by
  have : HasFwdDeriv ℝ (fun z : Fin 3 → ℝ => z i) x (x i) (x, dx) ?_ := by
    fwd_deriv_sym
  trivial

example (a b c d da db dc dd : ℝ) : True := by
  have : HasFwdDeriv ℝ
      (fun z : ℝ × (ℝ × (ℝ × ℝ)) => z.2.1)
      (a, (b, (c, d))) b ((a, (b, (c, d))), (da, (db, (dc, dd)))) ?_ := by
    fwd_deriv_sym
  have : HasFwdDeriv ℝ
      (fun z : ℝ × (ℝ × (ℝ × ℝ)) => (z.1, z.2.2.2))
      (a, (b, (c, d))) (a, d) ((a, (b, (c, d))), (da, (db, (dc, dd)))) ?_ := by
    fwd_deriv_sym
  trivial

universe u vX vY vTX vTY
example {𝕜 : Type u} {X : Type vX} {Y : Type vY} {TX : Type vTX} {TY : Type vTY}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY]
    [TopologicalSpace X] [NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor TX X]
    [TopologicalSpace Y] [NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor TY Y]
    (x : X) (y : Y) (dx : TX) (dy : TY) : True := by
  have : HasFwdDeriv 𝕜 (fun z : X × Y => z.2) (x, y) y ((x, y), (dx, dy)) ?_ := by
    fwd_deriv_sym
  trivial

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) ?_ := by
    fail_if_success fwd_deriv_sym (proof := synthetic)
    fwd_deriv_sym
  trivial

elab "#check_fwd_deriv_sym_s5_equivalence" type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let runData (profile : Bool) := do
      let goal ← mkFreshExprSyntheticOpaqueMVar target
      let report ← runDiagnostic goal.mvarId! { profile }
      if ← goal.mvarId!.isAssigned then throwError "data command semantics assigned its goal"
      if ← target.getAppArgs[18]!.mvarId!.isAssigned then
        throwError "data command semantics assigned its output"
      pure report
    let plain ← runData false
    let first ← runData true
    let second ← runData true
    unless plain.ydy == first.ydy && first.ydy == second.ydy &&
        first.recipeFingerprint == second.recipeFingerprint && first.recipeFingerprint != 0 &&
        first.selectedRecipeDag? == second.selectedRecipeDag? do
      throwError "profile/data recipe output, fingerprint, or structural report differs"
    let some stats := second.stats | throwError "profile omitted realization statistics"
    unless stats.checkedProofs == 1 && stats.realizedProofDagNodes > 0 do
      throwError "checked-data proof/DAG statistics are invalid"
    unless plain.stats.isNone do throwError "profile=false unexpectedly returned timings"
    unless plain.selectedRecipeDag?.isNone && plain.productionRejections.isEmpty &&
        plain.productionTimings.isEmpty && plain.recipeSummary.isEmpty && plain.scalar.isEmpty &&
        plain.function.isEmpty && plain.dependencies.isEmpty do
      throwError "profile=false command constructed optional profile report fields"
    unless second.selectedRecipeDag?.isSome do
      throwError "profiled command omitted the structural recipe DAG"

variable (x dx : ℝ)
#check_fwd_deriv_sym_s5_equivalence
  HasFwdDeriv ℝ (fun z : ℝ => (z + z) * (z + z)) x ((x + x) * (x + x)) (x, dx) _

elab "#check_fwd_deriv_sym_shared_recipe_dag " type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    let report ← runDiagnostic goal.mvarId! { profile := true }
    let some dag := report.selectedRecipeDag?
      | throwError "profile omitted selected recipe DAG"
    let some root := dag.nodes[dag.rootId]?
      | throwError "recipe DAG root ID is invalid"
    unless root.children.size == 2 && root.children[0]! == root.children[1]! do
      throwError "repeated subexpression did not reuse one ordered child ID: {repr root.children}"
    let child := dag.nodes[root.children[0]!]!
    unless child.incomingReferences == 2 && dag.reusedChildReferences >= 1 do
      throwError "shared child multiplicity/reference reuse was not reported"

#check_fwd_deriv_sym_shared_recipe_dag
  HasFwdDeriv ℝ (fun z : ℝ => (z + z) * (z + z)) x ((x + x) * (x + x)) (x, dx) _

elab "#check_fwd_deriv_sym_fingerprints " one:term " versus " sparse:term : command =>
  runTermElabM fun _ => do
    let run (input : Term) := do
      let target ← Term.elabType input
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      let goal ← mkFreshExprSyntheticOpaqueMVar target
      let report ← runDiagnostic goal.mvarId! { profile := true }
      unless !report.ydy.isEmpty && report.recipeFingerprint != 0 &&
          report.selectedRecipeDag?.isSome do
        throwError "fingerprint fixture did not realize a closed recipe"
      pure (report.recipeFingerprint, report.selectedRecipeDag?, report.ydy)
    let first ← run one
    let repeated ← run one
    let other ← run sparse
    unless first == repeated do
      throwError "equivalent repeated searches differ in fingerprint/structure/output"
    unless first.1 != other.1 do
      throwError "one-leaf and sparse projection recipes produced the same fingerprint"

variable (fa fb fc fd fda fdb fdc fdd : ℝ)
#check_fwd_deriv_sym_fingerprints
  HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × ℝ)) => z.2.1)
    (fa, fb, fc, fd) fb ((fa, fb, fc, fd), (fda, fdb, fdc, fdd)) _
  versus
  HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × ℝ)) => (z.1, z.2.2.2))
    (fa, fb, fc, fd) (fa, fd) ((fa, fb, fc, fd), (fda, fdb, fdc, fdd)) _

elab "#check_fwd_deriv_sym_closed_fingerprint " type:term : command =>
  runTermElabM fun _ => do
    let run := do
      let target ← Term.elabType type
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      forallTelescope target fun _ body => do
        let args := body.getAppArgs
        unless body.getAppFn.constName? == some ``NumLean.HasFwdDeriv && args.size == 19 do
          throwError "fresh-context fingerprint fixture is not a HasFwdDeriv target"
        let output ← mkFreshExprMVar (some (← inferType args[18]!))
        let target := mkAppN body.getAppFn (args.set! 18 output)
        let goal ← mkFreshExprSyntheticOpaqueMVar target
        let report ← runDiagnostic goal.mvarId! { profile := true }
        return (report.recipeFingerprint, report.selectedRecipeDag?, report.ydy)
    let first ← run
    let second ← run
    unless first.1 != 0 && first == second do
      throwError "equivalent fresh local contexts differ in fingerprint/structure/output"

#check_fwd_deriv_sym_closed_fingerprint
  ∀ a b c d da db dc dd : ℝ,
    HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × ℝ)) => (z.1, z.2.2.2))
      (a, b, c, d) (a, d) ((a, b, c, d), (da, db, dc, dd)) _

elab "#check_fwd_deriv_sym_context_canonical_fingerprint " left:term " versus " right:term : command =>
  runTermElabM fun _ => do
    let run (input : Term) := do
      let target ← Term.elabType input
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      forallTelescope target fun _ body => do
        let args := body.getAppArgs
        let output ← mkFreshExprMVar (some (← inferType args[18]!))
        let goal ← mkFreshExprSyntheticOpaqueMVar (mkAppN body.getAppFn (args.set! 18 output))
        return (← runDiagnostic goal.mvarId! { profile := true }).recipeFingerprint
    let leftFingerprint ← run left
    let rightFingerprint ← run right
    unless leftFingerprint != 0 && leftFingerprint == rightFingerprint do
      throwError "unused preceding locals or alpha-renamed locals changed the recipe fingerprint"

#check_fwd_deriv_sym_context_canonical_fingerprint
  (∀ _unused a da : ℝ,
    HasFwdDeriv ℝ (fun z : ℝ => z + z) a (a + a) (a, da) _)
  versus
  (∀ renamed renamedTangent : ℝ,
    HasFwdDeriv ℝ (fun input : ℝ => input + input) renamed (renamed + renamed)
      (renamed, renamedTangent) _)

run_meta do
  withLocalDeclD `fingerprintLocal (mkConst ``Real) fun localExpr => do
    let fingerprints ← Sym.SymM.run do
      let owner ← registerContext (← getLCtx)
      let leaf := localExpr
      let marker := mkConst ``id
      let sharedChild := mkApp marker leaf
      let shared := mkApp (mkApp marker sharedChild) sharedChild
      let copied := mkApp (mkApp marker (mkApp marker leaf)) (mkApp marker leaf)
      let metadata : Expr := .mdata {} shared
      let alphaA : Expr := .lam `displayA (mkConst ``Real) (.bvar 0) .default
      let alphaB : Expr := .lam `displayB (mkConst ``Real) (.bvar 0) .default
      let recipe (output : Expr) (extra : Expr) : RuleRecipe := {
        structural? := some .identity
        ruleName := ``NumLean.hasFwdDeriv_id
        universes := []
        arguments := #[.expression extra]
        output
        owner
        generation := 1
        arenaIndex := 0 }
      let hash (output extra : Expr) := recipeFingerprint #[recipe output extra] (recipe output extra)
      pure (← hash shared alphaA, ← hash copied alphaB, ← hash metadata alphaA,
        ← hash (mkApp marker leaf) alphaA)
    unless fingerprints.1 == fingerprints.2.1 && fingerprints.1 == fingerprints.2.2.1 do
      throwError "metadata, binder names, or expression sharing topology changed the fingerprint"
    unless fingerprints.1 != fingerprints.2.2.2 do
      throwError "semantically different recipe expressions produced the same test fingerprint"

elab "#check_fwd_deriv_sym_s5_full_data" type:term : command =>
  runTermElabM fun _ => do
    let runFull := do
      let target ← Term.elabType type
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      let output := target.getAppArgs[18]!.mvarId!
      let goal ← mkFreshExprSyntheticOpaqueMVar target
      let stats ← synthesizeAndCommit goal.mvarId! { profile := true }
      let some proof ← getExprMVarAssignment? goal.mvarId! | throwError "full tactic did not commit its goal"
      let some ydy ← getExprMVarAssignment? output | throwError "full tactic did not commit its output"
      if proof.hasExprMVar || proof.hasLevelMVar || ydy.hasExprMVar || ydy.hasLevelMVar then
        throwError "full tactic commit retained metavariables"
      unless ← isDefEq (← inferType proof) (mkAppN target.getAppFn (target.getAppArgs.set! 18 ydy)) do
        throwError "full tactic committed a proof with the wrong exact root type"
      pure ((← ppExpr ydy).pretty, stats)
    let dataTarget ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let dataGoal ← mkFreshExprSyntheticOpaqueMVar dataTarget
    let data ← runDiagnostic dataGoal.mvarId! { profile := true }
    let (fullYdy, full) ← runFull
    unless fullYdy == data.ydy && full.recipeFingerprint == data.recipeFingerprint &&
        full.selectedRecipeDag? == data.selectedRecipeDag? do
      throwError "full tactic and checked data output/fingerprint/structure differ"
    let some dataStats := data.stats | throwError "checked data omitted profile"
    unless full.committed && full.proofDagNodes == dataStats.realizedProofDagNodes &&
        full.proofRepeatedEdges == dataStats.realizedProofRepeatedEdges do
      throwError "full/data proof DAG statistics differ"
    unless full.realizationNs > 0 && full.rootTypeCheckNs > 0 && full.commitNs > 0 do
      throwError "profiled full tactic omitted an S5 phase timing"

#check_fwd_deriv_sym_s5_full_data
  HasFwdDeriv ℝ (fun z : ℝ => (z + z) * (z + z)) x ((x + x) * (x + x)) (x, dx) _

opaque realizationX : ℝ
opaque realizationDx : ℝ
opaque realizationC : ℝ
axiom realizationFixture : HasFwdDeriv ℝ (fun z : ℝ => z + realizationC)
  realizationX (realizationX + realizationC) (realizationX, realizationDx)
  (realizationX + realizationC, realizationDx + 0)

private def realizationTarget : MetaM Expr := do
  let conclusion ← whnf (← inferType (mkConst ``realizationFixture))
  let args := conclusion.getAppArgs
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN conclusion.getAppFn (args.set! 18 output))

private def realizationMctxSignature : MetaM (Nat × Nat × Nat × Nat × Nat) := do
  let m ← getMCtx
  pure (m.mvarCounter, m.decls.toList.length, m.eAssignment.toList.length,
    m.lAssignment.toList.length, m.dAssignment.toList.length)

run_meta do
  let target ← realizationTarget
  Sym.SymM.run do
    let lineage ← registerContext (← getLCtx)
    let .ok search ← prepareProductionSearch target lineage
      | throwError "realization mutation fixture failed sanitation"
    let selection ← selectProductionRecipe (← getCompiledRules) search
    let some root := selection.recipe? | throwError "realization mutation fixture did not match"
    let expectRollback (label : String) (action : Sym.SymM Unit) := do
      let before ← realizationMctxSignature
      let domainBefore ← getDomainState
      let result ← runOwnerLocalTransaction false action
      match result with
      | .ok _ => throwError "{label} mutation was accepted"
      | .error _ => pure ()
      unless (← realizationMctxSignature) == before do
        throwError "{label} mutation leaked Meta state after rollback"
      let domainAfter ← getDomainState
      unless domainAfter.contexts.size == domainBefore.contexts.size &&
          domainAfter.sharingChecks.uniqueDagNodes == domainBefore.sharingChecks.uniqueDagNodes do
        throwError "{label} mutation leaked Sym state after rollback"
    let replaceRoot (recipe : RuleRecipe) :=
      selection.recipes.set! root.arenaIndex { recipe with arenaIndex := root.arenaIndex }
    expectRollback "wrong universes" do
      let bad := { root with universes := [.succ .zero] }
      discard <| realizeRecipeArena search (replaceRoot bad) bad
    expectRollback "binder arity" do
      let bad := { root with arguments := root.arguments.pop }
      discard <| realizeRecipeArena search (replaceRoot bad) bad
    expectRollback "binder order" do
      let bad := { root with arguments := root.arguments.reverse }
      let badSelection := { selection with recipe? := some bad, recipes := replaceRoot bad }
      discard <| validateAndRealize search badSelection false false
    let childPositions := (Array.range root.arguments.size).filter fun i =>
      match root.arguments[i]! with | .child _ => true | _ => false
    unless childPositions.size >= 2 do throwError "fixture did not produce two child recipes"
    expectRollback "child proof type" do
      let .child ref := root.arguments[childPositions[0]!]! | unreachable!
      let child := selection.recipes[ref.id]!
      let badChild := { child with arguments := child.arguments.set! 0 (.expression (mkNatLit 0)) }
      let badArena := selection.recipes.set! ref.id badChild
      discard <| realizeRecipeArena search badArena root
    expectRollback "wrong output unification" do
      let bad := { root with output := mkNatLit 0 }
      let badSelection := { selection with recipe? := some bad, recipes := replaceRoot bad }
      discard <| validateAndRealize search badSelection false false
    expectRollback "wrong root type" do
      let idFn ← withLocalDeclD `z (mkConst ``Real) fun z => mkLambdaFVars #[z] z
      let badSearch := { search with targetArgs := search.targetArgs.set! 14 idFn }
      discard <| validateAndRealize badSearch selection false false
    let (proof, output, _) ← validateAndRealize search selection false false
    if proof.hasExprMVar || proof.hasLevelMVar || output.hasExprMVar || output.hasLevelMVar then
      throwError "successful realization retained expression or universe metavariables"
    let expected := mkAppN search.target.getAppFn (search.targetArgs.set! 18 output)
    unless (← inferType proof) == expected || (← isDefEq (← inferType proof) expected) do
      throwError "successful realization did not have the exact root type"
    let fatal ← runOwnerLocalTransaction false
      (throw (Exception.internal Lean.Meta.isDefEqStuckExceptionId) : Sym.SymM Unit)
    match fatal with
    | .error (.internal id _, _) =>
      unless id == Lean.Meta.isDefEqStuckExceptionId do throwError "wrong fatal exception survived rollback"
    | _ => throwError "fatal realization exception was swallowed"

run_meta do
  let before ← realizationMctxSignature
  let failed ← try
      Internal.withSynthesisRollback do
        let leaked ← mkFreshExprMVar (mkConst ``Nat)
        leaked.mvarId!.assign (mkNatLit 1)
        throw (Exception.internal Lean.Meta.isDefEqStuckExceptionId)
      pure false
    catch ex =>
      match ex with
      | .internal id _ => pure (id == Lean.Meta.isDefEqStuckExceptionId)
      | _ => pure false
  unless failed && (← realizationMctxSignature) == before do
    throwError "fatal synthesis exception was not propagated after exact rollback"

variable (a5 b5 c5 d5 e5 da5 db5 dc5 dd5 de5 : ℝ)
#check_fwd_deriv_sym_s5_full_data
  HasFwdDeriv ℝ (fun z : DeepProduct => z.2.1) (a5, b5, c5, d5, e5) b5
    ((a5, b5, c5, d5, e5), (da5, db5, dc5, dd5, de5)) _

elab "#check_fwd_deriv_sym_homogeneous_full_data " depth:num : command =>
  runTermElabM fun _ => do
    let size := depth.getNat
    unless size >= 2 do throwError "homogeneous depth must be at least two"
    let right (xs : Array Expr) := do
      let mut result := xs.back!
      for i in [0:xs.size - 1] do
        result ← mkAppM ``Prod.mk #[xs[xs.size - 2 - i]!, result]
      pure result
    let project (root : Expr) (index : Nat) := do
      let mut value := root
      for _ in [:index] do value ← mkAppM ``Prod.snd #[value]
      if index + 1 < size then mkAppM ``Prod.fst #[value] else pure value
    let fixture := (Array.range (2 * size)).foldr
      (fun _ body => mkForall `v .default (mkConst ``Real) body) (mkConst ``True)
    forallTelescope fixture fun vars _ => do
      let makeTarget := do
        let x ← right vars[:size]
        let dx ← right vars[size:2 * size]
        let xType ← inferType x
        let fn ← withLocalDeclD `z xType fun z => do
          mkLambdaFVars #[z] (← right #[← project z 0, ← project z (size - 1)])
        let y ← right #[vars[0]!, vars[size - 1]!]
        let xdx ← mkAppM ``Prod.mk #[x, dx]
        let ydyType ← mkAppM ``Prod #[← inferType y, ← inferType y]
        let output ← mkFreshExprMVar (some ydyType)
        let target ← mkAppM ``NumLean.HasFwdDeriv #[mkConst ``Real, fn, x, y, xdx, output]
        pure (target, output)
      let (dataTarget, dataOutput) ← withOptions
        (fun options => maxRecDepth.set options 10000) makeTarget
      let dataGoal ← mkFreshExprSyntheticOpaqueMVar dataTarget
      let data ← runDiagnostic dataGoal.mvarId! { profile := true }
      if ← dataGoal.mvarId!.isAssigned then throwError "deep data run assigned its goal"
      if ← dataOutput.mvarId!.isAssigned then throwError "deep data run assigned its output"
      let (fullTarget, fullOutput) ← withOptions
        (fun options => maxRecDepth.set options 10000) makeTarget
      let fullGoal ← mkFreshExprSyntheticOpaqueMVar fullTarget
      let full ← synthesizeAndCommit fullGoal.mvarId! { profile := true }
      let some fullYdy ← getExprMVarAssignment? fullOutput.mvarId!
        | throwError "deep full run did not assign its output"
      unless (← ppExpr fullYdy).pretty == data.ydy &&
          full.recipeFingerprint == data.recipeFingerprint &&
          full.selectedRecipeDag? == data.selectedRecipeDag? do
        throwError "deep homogeneous full/data results differ"
      let some dataStats := data.stats | throwError "deep data run omitted timings"
      unless full.committed && full.proofDagNodes == dataStats.realizedProofDagNodes &&
          full.proofRepeatedEdges == dataStats.realizedProofRepeatedEdges do
        throwError "deep homogeneous full/data proof DAGs differ"
      logInfo m!"homogeneous depth {size}: preprocessing={dataStats.preprocessingNs}ns, realization={full.realizationNs}ns, typecheck={full.rootTypeCheckNs}ns, commit={full.commitNs}ns"

#check_fwd_deriv_sym_homogeneous_full_data 16
#check_fwd_deriv_sym_homogeneous_full_data 32

end NumLean.Tactic.FwdDerivSym.S5Test
