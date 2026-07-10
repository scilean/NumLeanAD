import NumLeanAD.Tactic.FwdDeriv.Core

namespace NumLean.Tactic.FwdDeriv

open Lean Meta Elab Tactic Command Parser.Tactic

/-- Elaborate the user-facing configuration shared by `fwd_deriv` and `#fwd_deriv`. -/
declare_config_elab elabConfig Config

macro "full" : term => `(ProofMode.full)
macro "synthetic" : term => `(ProofMode.synthetic)

private def ensureGeneratedOutput (decl : Decl) : MetaM Unit := do
  let .mvar outputId := decl.output.getAppFn
    | throwError "fwd_deriv expects the final HasFwdDeriv output to be a generated metavariable, got{indentExpr decl.output}"
  if ← outputId.isAssigned then
    throwError "fwd_deriv expects an unassigned generated output metavariable"

private def statisticsMessage (statistics : Statistics) : MessageData :=
  m!"fwd_deriv profile: goals={statistics.goalsEntered}, candidates={statistics.candidatesAttempted}, depth={statistics.maxRecursionDepth}, projections={statistics.projectionCount}, lookups={statistics.discrTreeLookups}"

private def run (mvarId : MVarId) (config : Config) (commit : Bool) : MetaM (Result × State) := do
  let decl ← recognize mvarId
  ensureGeneratedOutput decl
  let (result, state) ← ((synthesize decl.goal).run { config }).run {}
  if commit then decl.commit result config.proof
  pure (result, state)

/-- Synthesize and commit a forward derivative. Synthetic mode is profiling-only and unsound. -/
syntax (name := fwdDeriv) "fwd_deriv" optConfig : tactic

elab_rules : tactic
  | `(tactic| fwd_deriv $cfg:optConfig) => do
      let config ← elabConfig cfg
      let goals ← getUnsolvedGoals
      unless goals.length == 1 do
        throwError "fwd_deriv expects exactly one goal, but found {goals.length}"
      if config.proof == .synthetic then
        logWarning "fwd_deriv (proof := synthetic) is profiling-only and closes the goal with synthetic sorry after validated synthesis"
      let (_, state) ← goals[0]!.withContext <| run goals[0]! config true
      if config.profile then logInfo (statisticsMessage state.statistics)
      replaceMainGoal []

private def runCommand (cfg : TSyntax ``Parser.Tactic.optConfig) (type : Term) : CommandElabM Unit :=
  withoutModifyingEnv <| runTermElabM fun _ => do
      let (config, _) ← ((elabConfig cfg) { elaborator := `fwdDerivCommand, recover := false }).run
        { goals := [] }
      let target ← Term.elabType type
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar target
      let (result, state) ← run proofGoal.mvarId! config false
      logInfo m!"fwd_deriv output: {result.ydy}"
      if config.profile then logInfo (statisticsMessage state.statistics)

/--
Compute a validated forward-derivative output without declaring or committing a proof.
Both proof modes run the same validated search. `synthetic` only avoids retaining the final nested
proof expression; unlike synthetic tactic closure, this command never inserts a `sorry`.
-/
elab "#fwd_deriv" cfg:optConfig type:term : command => do
  runCommand cfg type

end NumLean.Tactic.FwdDeriv
