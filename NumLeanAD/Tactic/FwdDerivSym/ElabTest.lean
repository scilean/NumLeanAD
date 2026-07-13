import NumLeanAD.Tactic.FwdDerivSym

namespace NumLean.Tactic.FwdDerivSym.ElabTest

open Lean Meta Elab Command

variable (x dx : ℝ)

-- Normal reflection, including profile counters.
#fwd_deriv_sym (profile := true)
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _

-- Literal lets remain in imported fields and repeated bodies exercise DAG sharing.
#fwd_deriv_sym (profile := true)
  HasFwdDeriv ℝ
    (fun z : ℝ => let shared := z + z; shared * shared)
    x (let shared := x + x; shared * shared) (x, dx) _

opaque opaqueDouble (x : ℝ) : ℝ := x + x

-- Opaque applications are imported as atoms, but a command without a complete proof is rejected.
/-- error: fwd_deriv_sym: unsupported
primary reason: pattern mismatch
attempted rules: [NumLean.hasFwdDeriv_apply, NumLean.hasFwdDeriv_comp]
limits: maxDepth=100, maxSteps=10000, depthReached=0, stepsUsed=1
rejections: pattern mismatch=1, data binder 2 is undetermined=1 -/
#guard_msgs in
#fwd_deriv_sym (profile := true)
  HasFwdDeriv ℝ opaqueDouble x (opaqueDouble x) (x, dx) _

-- A failed tactic diagnostic must leave the goal and output hole available.
example : HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) (x, dx) := by
  fail_if_success fwd_deriv_sym
  exact NumLean.hasFwdDeriv_id x (x, dx)

/-- error: fwd_deriv_sym: expected a goal headed by NumLean.HasFwdDeriv, got
  True -/
#guard_msgs in
example : True := by
  fwd_deriv_sym

/-- error: fwd_deriv_sym: the HasFwdDeriv output must be a generated metavariable -/
#guard_msgs in
#fwd_deriv_sym
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) (x, dx)

/-- error: Structure `Config` does not have a field named `bogus` -/
#guard_msgs in
#fwd_deriv_sym (bogus := true)
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _

-- Exercise real parent/child/sibling contexts and hole compaction.
elab "#check_fwd_deriv_sym_lineage" : command =>
  runTermElabM fun _ => do
    withLocalDeclD `root (mkSort .zero) fun rootVar => do
      let rootCtx ← getLCtx
      let childCtx ← withLocalDeclD `child (mkSort .zero) fun _ => getLCtx
      let siblingCtx ← withLocalDeclD `sibling (mkSort .zero) fun _ => getLCtx
      let holeCtx := childCtx.erase rootVar.fvarId!
      let dependentCtx ← withLocalDeclD `dependent rootVar fun _ => getLCtx
      let dependentHoleCtx := dependentCtx.erase rootVar.fvarId!
      let changedRootDecl := rootCtx.lastDecl.get!.setType (mkSort (.succ .zero)) |>.setIndex 0
      let changedChildDecl := childCtx.lastDecl.get!.setIndex 1
      let changedCtx := ({} : LocalContext).addDecl changedRootDecl |>.addDecl changedChildDecl
      Lean.Meta.Sym.SymM.run do
        let root ← registerContext rootCtx
        let rootAgain ← registerContext rootCtx
        let child ← registerContext childCtx
        let childAgain ← registerContext childCtx
        let sibling ← registerContext siblingCtx
        let hole ← registerContext holeCtx
        let changed ← registerContext changedCtx
        unless root == rootAgain && child == childAgain do
          throwError "identical context snapshots did not reuse their ContextId"
        unless ← isAncestor root child do throwError "root was not an ancestor"
        if ← isAncestor child sibling then throwError "sibling context was accepted"
        if ← isAncestor root changed then
          throwError "same fvar IDs with changed declaration metadata formed an ancestry edge"
        if ← isAncestor root hole then throwError "erased context was accepted as a descendant"
        let dependentRejected ← try
          let _ ← registerContext dependentHoleCtx
          pure false
        catch _ => pure true
        unless dependentRejected do throwError "dependent-hole context was accepted"
        let contexts := (← getDomainState).contexts
        unless contexts[child.index]!.slots.size == contexts[root.index]!.slots.size + 1 &&
            contexts[hole.index]!.slots.size + 1 == contexts[child.index]!.slots.size do
          throwError "context slots were not compacted consistently"

-- One Sym run owns all pointer comparisons; no shared expression escapes it.
elab "#check_fwd_deriv_sym_cross_root_sharing" : command =>
  runTermElabM fun _ => Lean.Meta.Sym.SymM.run do
    let repeated := mkApp2 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
    let left := mkApp repeated (mkNatLit 1)
    let right := mkApp repeated (mkNatLit 1)
    let left ← Lean.Meta.Sym.shareCommon left
    let right ← Lean.Meta.Sym.shareCommon right
    left.checkMaxShared "left"
    right.checkMaxShared "right"
    unless Lean.Meta.Sym.isSameExpr left right do
      throwError "equal cross-root terms did not share a pointer"

#check_fwd_deriv_sym_lineage
#check_fwd_deriv_sym_cross_root_sharing

/-- error: Unknown identifier `ReflectedGoal` -/
#guard_msgs in
#check ReflectedGoal

/-- error: Unknown identifier `SharedTerm` -/
#guard_msgs in
#check SharedTerm

-- Successful and failed diagnostics restore caller metavariable assignments.
elab "#check_fwd_deriv_sym_restoration" type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    let outputId := target.getAppArgs[18]!.mvarId!
    let _ ← runDiagnostic goal.mvarId! {}
    if ← goal.mvarId!.isAssigned then throwError "successful diagnostic assigned its goal"
    if ← outputId.isAssigned then throwError "successful diagnostic assigned its output"
    let badGoal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
    try
      let _ ← runDiagnostic badGoal.mvarId! {}
      throwError "malformed diagnostic unexpectedly succeeded"
    catch _ => pure ()
    if ← badGoal.mvarId!.isAssigned then throwError "failed diagnostic assigned its goal"

#check_fwd_deriv_sym_restoration
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _

-- Disabled profiling returns no counters; this also enforces no timing path is taken.
elab "#check_fwd_deriv_sym_profile_disabled" type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    let report ← runDiagnostic goal.mvarId! { profile := false }
    unless report.stats.isNone do throwError "disabled profiling produced counters"

#check_fwd_deriv_sym_profile_disabled
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _

-- Each diagnostic owns a fresh SymM.run, so cache reuse is intentionally not cross-command.
elab "#check_fwd_deriv_sym_diagnostic_cache_scope" type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    for _ in [:2] do
      let goal ← mkFreshExprSyntheticOpaqueMVar target
      let report ← runDiagnostic goal.mvarId! { profile := true }
      let some stats := report.stats | throwError "profile unexpectedly omitted cache statistics"
      unless stats.dependencyCacheHits == 0 && stats.dependencyCacheMisses == 1 do
        throwError "independent diagnostic reused a dependency cache across SymM.run boundaries"

#check_fwd_deriv_sym_diagnostic_cache_scope
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _

-- Universe metavariables in stable fields are rejected before reflection.
elab "#check_fwd_deriv_sym_universe_rejection" type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let args := target.getAppArgs
    let unstable := mkAppN target.getAppFn (args.set! 0 (.sort (← mkFreshLevelMVar)))
    let goal ← mkFreshExprSyntheticOpaqueMVar unstable
    let rejected ← try
      let _ ← preprocess goal.mvarId! {}
      pure false
    catch _ => pure true
    unless rejected do throwError "unresolved universe metavariable was accepted"
    if ← goal.mvarId!.isAssigned then throwError "universe rejection assigned its goal"

#check_fwd_deriv_sym_universe_rejection
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _

-- A level metavariable only in the HasFwdDeriv head is also rejected.
elab "#check_fwd_deriv_sym_head_universe_rejection" type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let .const name levels := target.getAppFn | throwError "expected constant target head"
    let _ :: rest := levels | throwError "expected universe-polymorphic target head"
    let unstableHead := Expr.const name ((← mkFreshLevelMVar) :: rest)
    let unstable := mkAppN unstableHead target.getAppArgs
    let goal ← mkFreshExprSyntheticOpaqueMVar unstable
    let rejected ← try
      let _ ← preprocess goal.mvarId! {}
      pure false
    catch _ => pure true
    unless rejected do throwError "head-only universe metavariable was accepted"

#check_fwd_deriv_sym_head_universe_rejection
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _

-- Only a standalone output hole is accepted, never an application headed by one.
elab "#check_fwd_deriv_sym_exact_output_hole" type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let args := target.getAppArgs
    let appliedOutput := mkApp args[18]! (mkNatLit 0)
    let malformed := mkAppN target.getAppFn (args.set! 18 appliedOutput)
    let goal ← mkFreshExprSyntheticOpaqueMVar malformed
    let rejected ← try
      let _ ← preprocess goal.mvarId! {}
      pure false
    catch _ => pure true
    unless rejected do throwError "application-headed output hole was accepted"

#check_fwd_deriv_sym_exact_output_hole
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _

end NumLean.Tactic.FwdDerivSym.ElabTest
