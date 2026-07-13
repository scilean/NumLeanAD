import NumLeanAD.Tactic.FwdDerivSym

namespace NumLean.Tactic.FwdDerivSym.S5CoverageTest

open Lean Meta Elab Command
open NumLean

private def freshTarget (input : Term) : TermElabM (Expr × MVarId) := do
  let target ← Term.elabType input
  Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
  let target ← instantiateMVars target
  let args := target.getAppArgs
  unless target.getAppFn.constName? == some ``NumLean.HasFwdDeriv && args.size == 19 do
    throwError "coverage fixture is not a HasFwdDeriv target"
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN target.getAppFn (args.set! 18 output), output.mvarId!)

/-- Assert selected rule identity, full realization/commit, closure, and exact root type. -/
elab "#check_fwd_deriv_sym_rule " expected:ident type:term : command =>
  runTermElabM fun _ => do
    let (target, output) ← freshTarget type
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    let saved ← saveState
    let selected ← goal.mvarId!.withContext do
      Sym.SymM.run do
        let p ← preprocess goal.mvarId! {}
        let lineage ← registerContext p.localContext
        let target ← Sym.shareCommon p.target
        let .ok search ← prepareProductionSearch target lineage
          | throwError "coverage fixture failed production sanitation"
        let selection ← selectProductionRecipe (← getCompiledRules) search
        let some root := selection.recipe? | throwError "coverage fixture selected no recipe"
        pure root.ruleName
    restoreState saved
    unless selected == expected.getId do
      throwError "coverage fixture selected {selected}, expected {expected.getId}"
    let stats ← synthesizeAndCommit goal.mvarId! {}
    unless stats.committed do throwError "coverage fixture did not commit"
    let some proof ← getExprMVarAssignment? goal.mvarId!
      | throwError "coverage fixture committed no proof"
    let some result ← getExprMVarAssignment? output
      | throwError "coverage fixture committed no output"
    if proof.hasExprMVar || proof.hasLevelMVar || result.hasExprMVar || result.hasLevelMVar then
      throwError "coverage fixture retained expression or level metavariables"
    let expectedType := mkAppN target.getAppFn (target.getAppArgs.set! 18 result)
    unless (← inferType proof) == expectedType || (← isDefEq (← inferType proof) expectedType) do
      throwError "coverage fixture proof does not have the exact closed root type"

private def expectedRejection (tag : Name) : Option ProductionRejection :=
  if tag == `patternMismatch then some .patternMismatch
  else if tag == `normData14 then some (.undeterminedData 14)
  else if tag == `sumForall18 then some (.forallRecursivePremise 18)
  else if tag == `compData2 then some (.undeterminedData 2)
  else none

/-- Assert an unsupported family remains unsupported for the precise audited reason. -/
elab "#check_fwd_deriv_sym_rejects " tag:ident type:term : command =>
  runTermElabM fun _ => do
    let some expected := expectedRejection tag.getId
      | throwError "unknown coverage rejection tag {tag.getId}"
    let (target, _) ← freshTarget type
    let selection ← Sym.SymM.run do
      let lineage ← registerContext (← getLCtx)
      let .ok search ← prepareProductionSearch target lineage
        | throwError "coverage rejection fixture failed sanitation"
      selectProductionRecipe (← getCompiledRules) search
    let precise := if tag.getId == `compData2 then selection.orderedFailures.contains expected
      else selection.primaryFailure? == some expected
    unless selection.recipe?.isNone && precise do
      throwError "coverage rejection changed: expected {repr expected}, got recipe={selection.recipe?.isSome}, primary={repr selection.primaryFailure?}, ordered={repr selection.orderedFailures}"

variable (x dx c : ℝ)

theorem realizesProd (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => (z, z)) x (x, x) (x, dx) ?_ := by fwd_deriv_sym
  trivial

theorem realizesAdd (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) ?_ := by fwd_deriv_sym
  trivial

theorem realizesSub (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z - z) x (x - x) (x, dx) ?_ := by fwd_deriv_sym
  trivial

theorem realizesMul (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z * z) x (x * x) (x, dx) ?_ := by fwd_deriv_sym
  trivial

theorem realizesInner (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => inner (𝕜 := ℝ) z z)
      x (inner (𝕜 := ℝ) x x) (x, dx) ?_ := by fwd_deriv_sym
  trivial

theorem realizesNormSq (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => ‖z‖ ^ 2) x (‖x‖ ^ 2) (x, dx) ?_ := by
    fwd_deriv_sym
  trivial

theorem realizesSmulConst (x dx c : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z • c) x (x • c) (x, dx) ?_ := by fwd_deriv_sym
  trivial

theorem realizesSmulSearch (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z • z) x (x • x) (x, dx) ?_ := by fwd_deriv_sym
  trivial

theorem realizesSmulViaSearch (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z • z) x (x • x) (x, dx) ?_ := by fwd_deriv_sym
  trivial

theorem realizesSmulProdSearch (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z • (z, z)) x (x • (x, x)) (x, dx) ?_ := by
    fwd_deriv_sym
  trivial

#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_id
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_const
  HasFwdDeriv ℝ (fun _ : ℝ => c) x c (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_prod
  HasFwdDeriv ℝ (fun z : ℝ => (z, z)) x (x, x) (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_add
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_sub
  HasFwdDeriv ℝ (fun z : ℝ => z - z) x (x - x) (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_mul
  HasFwdDeriv ℝ (fun z : ℝ => z * z) x (x * x) (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_inner
  HasFwdDeriv ℝ (fun z : ℝ => inner (𝕜 := ℝ) z z) x (inner (𝕜 := ℝ) x x) (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_norm_sq
  HasFwdDeriv ℝ (fun z : ℝ => ‖z‖ ^ 2) x (‖x‖ ^ 2) (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_smul_const
  HasFwdDeriv ℝ (fun z : ℝ => z • c) x (x • c) (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_smul_search
  HasFwdDeriv ℝ (fun z : ℝ => z • z) x (x • x) (x, dx) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_smul_prod_search
  HasFwdDeriv ℝ (fun z : ℝ => z • (z, z)) x (x • (x, x)) (x, dx) _

variable (p dp : ℝ × ℝ)

theorem realizesFst (p dp : ℝ × ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) p p.1 (p, dp) ?_ := by fwd_deriv_sym
  trivial

theorem realizesSnd (p dp : ℝ × ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.2) p p.2 (p, dp) ?_ := by fwd_deriv_sym
  trivial

#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_fst
  HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) p p.1 (p, dp) _
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_snd
  HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.2) p p.2 (p, dp) _

variable (a b da db : ℝ)
#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_productProjection_compatibleSource
  HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) (a, b) a ((a, b), (da, db)) _

variable (v dv : Fin 3 → ℝ) (i : Fin 3)

theorem realizesApply (v dv : Fin 3 → ℝ) (i : Fin 3) : True := by
  have : HasFwdDeriv ℝ (fun z : Fin 3 → ℝ => z i) v (v i) (v, dv) ?_ := by fwd_deriv_sym
  trivial

#check_fwd_deriv_sym_rule NumLean.hasFwdDeriv_apply
  HasFwdDeriv ℝ (fun z : Fin 3 → ℝ => z i) v (v i) (v, dv) _

#check_fwd_deriv_sym_rejects patternMismatch
  HasFwdDeriv ℝ (fun z : ℝ => -z) x (-x) (x, dx) _
#check_fwd_deriv_sym_rejects patternMismatch
  HasFwdDeriv ℝ (fun z : ℝ => c • z) x (c • x) (x, dx) _
#check_fwd_deriv_sym_rejects normData14
  HasFwdDeriv ℝ (fun z : ℝ => ‖z‖) x ‖x‖ (x, dx) _
#check_fwd_deriv_sym_rejects sumForall18
  HasFwdDeriv ℝ (fun z : ℝ => ∑ _i : Fin 2, z) x (∑ _i : Fin 2, x) (x, dx) _

opaque compositionOuter : ℝ → ℝ
opaque compositionInner : ℝ → ℝ
#check_fwd_deriv_sym_rejects compData2
  HasFwdDeriv ℝ (fun z : ℝ => compositionOuter (compositionInner z)) x
    (compositionOuter (compositionInner x)) (x, dx) _

inductive CoverageClass where
  | realized
  | redirected (selected : Name)
  | unsupported (rejection : ProductionRejection)
  deriving Inhabited, Repr

structure CoverageRow where
  rule : Name
  family : String
  classification : CoverageClass
  declaration? : Option Name
  deriving Inhabited, Repr

private def coverage : Array CoverageRow := #[
  ⟨``NumLean.hasFwdDeriv_prod, "prod", .realized, some ``realizesProd⟩,
  ⟨``NumLean.hasFwdDeriv_fst, "fst", .realized, some ``realizesFst⟩,
  ⟨``NumLean.hasFwdDeriv_snd, "snd", .realized, some ``realizesSnd⟩,
  ⟨``NumLean.hasFwdDeriv_add, "add", .realized, some ``realizesAdd⟩,
  ⟨``NumLean.hasFwdDeriv_sub, "sub", .realized, some ``realizesSub⟩,
  ⟨``NumLean.hasFwdDeriv_neg, "neg", .unsupported .patternMismatch, none⟩,
  ⟨``NumLean.hasFwdDeriv_smul, "smul", .redirected ``NumLean.hasFwdDeriv_smul_search,
    some ``realizesSmulViaSearch⟩,
  ⟨``NumLean.hasFwdDeriv_sum, "sum", .unsupported (.forallRecursivePremise 18), none⟩,
  ⟨``NumLean.hasFwdDeriv_mul, "mul", .realized, some ``realizesMul⟩,
  ⟨``NumLean.hasFwdDeriv_norm, "norm", .unsupported (.undeterminedData 14), none⟩,
  ⟨``NumLean.hasFwdDeriv_inner, "inner", .realized, some ``realizesInner⟩,
  ⟨``NumLean.hasFwdDeriv_norm_sq, "norm_sq", .realized, some ``realizesNormSq⟩,
  ⟨``NumLean.hasFwdDeriv_const_smul, "const_smul", .unsupported .patternMismatch, none⟩,
  ⟨``NumLean.hasFwdDeriv_smul_const, "smul_const", .realized, some ``realizesSmulConst⟩,
  ⟨``NumLean.hasFwdDeriv_smul_prod_search, "smul_prod_search", .realized,
    some ``realizesSmulProdSearch⟩,
  ⟨``NumLean.hasFwdDeriv_smul_search, "smul_search", .realized, some ``realizesSmulSearch⟩,
  ⟨``NumLean.hasFwdDeriv_sum_search, "sum_search", .unsupported (.forallRecursivePremise 18), none⟩,
  ⟨``NumLean.hasFwdDeriv_apply, "apply", .realized, some ``realizesApply⟩,
  ⟨``NumLean.hasFwdDeriv_comp, "comp", .unsupported (.undeterminedData 2), none⟩]

run_meta do
  let registered := NumLean.Tactic.FwdDeriv.registeredTheorems (← getEnv)
  let registeredNames := registered.map (·.name)
  let coveredNames := coverage.map (·.rule)
  unless registeredNames.size == coveredNames.size && registeredNames.all coveredNames.contains &&
      coveredNames.all registeredNames.contains do
    throwError "S5 registered-rule coverage is not exhaustive\nregistered={registeredNames}\ncovered={coveredNames}"
  let db ← getCompiledRules
  for row in coverage do
    let some rule := db.rules.find? (·.name == row.rule)
      | throwError "coverage row has no compiled rule: {row.rule}"
    match row.classification, row.declaration? with
    | .realized, some declaration | .redirected _, some declaration =>
      unless ((← getEnv).find? declaration).isSome do
        throwError "supported coverage declaration does not exist: {declaration}"
    | .unsupported _, none => pure ()
    | _, _ => throwError "coverage declaration mapping is incomplete for {row.rule}"
    match row.classification with
    | .realized =>
      unless rule.productionEligibility.recursiveEligible do
        throwError "realized coverage row became statically ineligible: {row.rule}"
    | .redirected selected =>
      let some selectedRule := db.rules.find? (·.name == selected)
        | throwError "redirect target is not registered: {selected}"
      unless selectedRule.priority > rule.priority do
        throwError "redirect target no longer precedes {row.rule}"
    | .unsupported (.forallRecursivePremise binder) =>
      unless rule.productionEligibility.forallRecursiveBinders.contains binder do
        throwError "forall-recursive rejection binder changed for {row.rule}"
    | .unsupported (.undeterminedData binder) =>
      unless rule.productionEligibility.unresolvedFlatBinders.contains binder do
        throwError "undetermined-data rejection binder changed for {row.rule}"
    | .unsupported .patternMismatch => pure ()
    | .unsupported rejection =>
      throwError "coverage table uses an unaudited rejection for {row.rule}: {repr rejection}"
    logInfo m!"S5 coverage {row.family}: {row.rule} => {repr row.classification}, declaration={repr row.declaration?}"

end NumLean.Tactic.FwdDerivSym.S5CoverageTest
