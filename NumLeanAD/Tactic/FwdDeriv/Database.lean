import NumLeanAD.Tactic.FwdDeriv.Registration
import NumLeanAD.Tactic.FwdDeriv.Types

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta Elab

/-- Runtime lookup wrapper which, unlike `lookup`, updates search statistics. -/
def lookupM (goal : Goal) : FwdDerivM (Array TheoremInfo) := do
  let cacheKey ← instantiateMVars goal.abstractedTarget
  if !cacheKey.hasExprMVar then
    if let some names := (← get).candidateCache[cacheKey]? then
      let db := registrationDatabase (← getEnv)
      let results := names.filterMap fun name => db.entries.get? name
      modify fun s => { s with statistics := {
        s.statistics with
          candidateCacheHits := s.statistics.candidateCacheHits + 1
          candidatesReturned := s.statistics.candidatesReturned + results.size } }
      return results
  let targetType ← whnf (← inferType goal.abstractedTarget)
  let .forallE _ outputType _ _ := targetType
    | throwError "invalid abstracted HasFwdDeriv target{indentExpr goal.abstractedTarget}"
  let ydy ← mkFreshExprMVar (some outputType) .natural `ydy
  let target := mkApp goal.abstractedTarget ydy
  let db := registrationDatabase (← getEnv)
  let tree := (← get).runtimeTree.getD db.tree
  let (matchResult, tree) ← tree.getMatch target (unify := false) (matchRootStar := true)
  let results := sortTheorems (matchResult.flatten.flatten.filterMap fun name => db.entries.get? name)
  modify fun s => { s with
    runtimeTree := some tree
    candidateCache := if cacheKey.hasExprMVar then s.candidateCache else
      s.candidateCache.insert cacheKey (results.map (·.name))
    statistics := { s.statistics with
      discrTreeLookups := s.statistics.discrTreeLookups + 1
      candidatesReturned := s.statistics.candidatesReturned + results.size } }
  return results

end NumLean.Tactic.FwdDeriv
