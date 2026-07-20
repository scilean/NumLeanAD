import NumLeanAD.Tactic.FwdDeriv.Registration
import NumLeanAD.Tactic.FwdDeriv.Types

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta Elab

/-- Runtime lookup wrapper which, unlike `lookup`, updates search statistics. -/
def lookupM (goal : Goal) : FwdDerivM (Array TheoremInfo) := do
  let head? := goal.y.consumeMData.getAppFn.constName?
  if let some head := head? then
    if let some results := (← get).candidateCache[head]? then
      modify fun s => { s with statistics := {
        s.statistics with
          candidateCacheHits := s.statistics.candidateCacheHits + 1
          candidatesReturned := s.statistics.candidatesReturned + results.size } }
      return results
  let target := goal.y
  let db := registrationDatabase (← getEnv)
  let (results, runtimeTree?) ← if head?.isSome then
    pure (coarseCandidates db target, none)
  else
    let tree := (← get).runtimeTree.getD db.tree
    let (matchResult, tree) ← tree.getMatch target (unify := false) (matchRootStar := true)
    pure (sortTheorems (matchResult.flatten.flatten.filterMap fun name => db.entries.get? name),
      some tree)
  modify fun s => { s with
    runtimeTree := match runtimeTree? with | some tree => some tree | none => s.runtimeTree
    candidateCache := match head? with
      | some head => s.candidateCache.insert head results
      | none => s.candidateCache
    statistics := { s.statistics with
      discrTreeLookups := s.statistics.discrTreeLookups + 1
      candidatesReturned := s.statistics.candidatesReturned + results.size } }
  return results

end NumLean.Tactic.FwdDeriv
