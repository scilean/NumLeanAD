import NumLeanAD.Tactic.FwdDeriv.Types
import NumLeanAD.AD.HasFwdDeriv

syntax (name := fwdDerivAttr) "fwd_deriv" (prio)? : attr

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta Elab

/-- Information fixed when a forward-derivative theorem is registered. -/
structure TheoremInfo where
  name : Name
  priority : Nat
  order : Nat
  numBinders : Nat
  yArgIndex : Nat := 16
  ydyArgIndex : Nat := 18
deriving Inhabited, BEq, Repr

private structure Database where
  tree : RefinedDiscrTree Name := {}
  entries : Std.HashMap Name TheoremInfo := {}
  nextOrder : Nat := 0
deriving Inhabited

private structure Entry where
  info : TheoremInfo
  keys : List (RefinedDiscrTree.Key × RefinedDiscrTree.LazyEntry)
deriving Inhabited

initialize databaseExt : SimpleScopedEnvExtension Entry Database ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := {}
    addEntry := fun db entry =>
      { tree := entry.keys.foldl (fun tree (key, lazyEntry) =>
          tree.insert key (lazyEntry, entry.info.name)) db.tree
        entries := db.entries.insert entry.info.name entry.info
        nextOrder := db.nextOrder + 1 }
  }

private def theoremEntry (declName : Name) (priority order : Nat) : MetaM Entry := do
  let info ← getConstInfo declName
  let (xs, _, conclusion) ← forallMetaTelescopeReducing info.type
  let conclusion ← whnf conclusion
  let args := conclusion.getAppArgs
  unless conclusion.getAppFn.constName? == some ``NumLean.HasFwdDeriv && args.size == 19 do
    throwError "@[fwd_deriv] requires a theorem whose conclusion is a fully applied NumLean.HasFwdDeriv, got{indentExpr conclusion}"
  let ydy ← mkFreshExprMVar (some (← inferType args[18]!)) .natural `ydy
  let erasedConclusion := mkAppN conclusion.getAppFn (args.set! 18 ydy)
  let keys ← RefinedDiscrTree.initializeLazyEntryWithEta erasedConclusion
  return {
    info := {
      name := declName
      priority
      order
      numBinders := xs.size
    }
    keys
  }

/-- Validate and register one theorem. This is public mainly for tooling and tests. -/
def addTheorem (declName : Name) (kind : AttributeKind := .global)
    (priority : Nat := eval_prio default) : MetaM Unit := do
  let db := databaseExt.getState (← getEnv)
  databaseExt.add (← theoremEntry declName priority db.nextOrder) kind

initialize registerBuiltinAttribute {
  name := `fwdDerivAttr
  descr := "register a theorem in NumLeanAD's symbolic forward-derivative database"
  applicationTime := .afterCompilation
  add := fun declName stx kind => MetaM.run' do
    addTheorem declName kind (← getAttrParamOptPrio stx[1])
  erase := fun _ => throwError "fwd_deriv attribute erasure is not supported"
}

private def before (a b : TheoremInfo) : Bool :=
  a.priority > b.priority || (a.priority == b.priority && a.order < b.order)

/-- Return rules matching a fully applied, output-erased `HasFwdDeriv` target. -/
def lookup (target : Expr) : MetaM (Array TheoremInfo) := do
  let db := databaseExt.getState (← getEnv)
  let (matchResult, _) ← db.tree.getMatch target (unify := false) (matchRootStar := true)
  let results := matchResult.flatten.flatten.filterMap fun name => db.entries.get? name
  return results.qsort before

/-- Runtime lookup wrapper which, unlike `lookup`, updates search statistics. -/
def lookupM (goal : Goal) : FwdDerivM (Array TheoremInfo) := do
  let cacheKey ← instantiateMVars goal.abstractedTarget
  if !cacheKey.hasExprMVar then
    if let some names := (← get).candidateCache[cacheKey]? then
      let db := databaseExt.getState (← getEnv)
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
  let db := databaseExt.getState (← getEnv)
  let tree := (← get).runtimeTree.getD db.tree
  let (matchResult, tree) ← tree.getMatch target (unify := false) (matchRootStar := true)
  let results := (matchResult.flatten.flatten.filterMap fun name => db.entries.get? name).qsort before
  modify fun s => { s with
    runtimeTree := some tree
    candidateCache := if cacheKey.hasExprMVar then s.candidateCache else
      s.candidateCache.insert cacheKey (results.map (·.name))
    statistics := { s.statistics with
      discrTreeLookups := s.statistics.discrTreeLookups + 1
      candidatesReturned := s.statistics.candidatesReturned + results.size } }
  return results

end NumLean.Tactic.FwdDeriv
