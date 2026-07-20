import NumLeanAD.Tactic.FwdDeriv2.Normalize

meta section

namespace NumLean.Tactic.FwdDeriv2

open Lean Meta

private def ruleRelationAndBody (name : Name) : MetaM (Name × Expr) := do
  withConfig (fun config => { config with zeta := false, zetaDelta := false }) do
    let info ← getConstInfo name
    let (_, _, conclusion) ← forallMetaTelescopeReducing info.type
    let conclusion ← whnf conclusion
    let some relationName := conclusion.getAppFn.constName?
      | throwError "fwd_deriv2: rule {name} has no constant-headed derivative relation"
    let args := conclusion.getAppArgs
    if args.size < 3 then
      throwError "fwd_deriv2: rule {name} has no final function/input/output triple"
    let f := args[args.size - 3]!
    let .forallE _ sourceType _ _ ← whnf (← inferType f)
      | throwError "fwd_deriv2: rule {name} does not differentiate a unary function"
    let x ← mkFreshExprMVar (some sourceType) .natural `x
    pure (relationName, ← functionBody f x)

/-- Build independent discrimination trees for every registered derivative relation. -/
def buildRuleDatabase : MetaM RuleDatabase := do
  let infos := NumLean.Tactic.FwdDeriv.registeredTheorems (← getEnv)
  let mut database : RuleDatabase := {}
  for info in infos do
    let (relationName, body) ← ruleRelationAndBody info.name
    let keys ← withConfig (fun config => { config with zeta := false, zetaDelta := false }) <|
      RefinedDiscrTree.initializeLazyEntryWithEta body
    let relation := (database.relations.get? relationName).getD {}
    let tree := keys.foldl (fun tree (key, entry) => tree.insert key (entry, info.name)) relation.tree
    database := {
      relations := database.relations.insert relationName { tree }
      rules := database.rules.insert info.name info }
  pure database

private def before (a b : NumLean.Tactic.FwdDeriv.TheoremInfo) : Bool :=
  a.priority > b.priority || (a.priority == b.priority && a.order < b.order)

/-- Retrieve rules solely from the relation-specific tree and the symbolic body `f ?x`. -/
def getCandidates (input : DerivInput) : DerivM (Array NumLean.Tactic.FwdDeriv.TheoremInfo) := do
  let some relation := (← get).relationTrees.get? input.derivName | return #[]
  let body ← withPhaseTiming `keyConstruction <|
    withConfig (fun config => { config with zeta := false, zetaDelta := false }) <|
      input.keyBody
  let (matchResult, tree) ← withPhaseTiming `discriminationTree <|
    withConfig (fun config => { config with zeta := false, zetaDelta := false }) <|
      relation.tree.getMatch body (unify := false) (matchRootStar := true)
  modify fun state => { state with
    relationTrees := state.relationTrees.insert input.derivName { tree } }
  let mut seen : Std.HashSet Name := {}
  let mut result := #[]
  for name in matchResult.flatten.flatten do
    unless seen.contains name do
      seen := seen.insert name
      if let some info := (← read).database.rules.get? name then
        result := result.push info
  pure <| result.qsort before

end NumLean.Tactic.FwdDeriv2
