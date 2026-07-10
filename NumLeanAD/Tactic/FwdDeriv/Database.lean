import NumLeanAD.Tactic.FwdDeriv.Types
import NumLeanAD.AD.HasFwdDeriv
import Lean.Meta.DiscrTree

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
  tree : DiscrTree TheoremInfo := {}
  entries : Std.HashMap Name TheoremInfo := {}
  nextOrder : Nat := 0
deriving Inhabited

private structure Entry where
  info : TheoremInfo
  key : Array DiscrTree.Key
deriving Inhabited

initialize databaseExt : SimpleScopedEnvExtension Entry Database ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := {}
    addEntry := fun db entry =>
      { tree := db.tree.insertKeyValue entry.key entry.info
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
  let key ← withReducible <| DiscrTree.mkPath args[16]!
  return {
    info := {
      name := declName
      priority
      order
      numBinders := xs.size
    }
    key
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

/-- Return rules matching a symbolic `y`, in stable tactic order. -/
def lookup (y : Expr) : MetaM (Array TheoremInfo) := do
  let db := databaseExt.getState (← getEnv)
  let mut results ← db.tree.getMatch y
  let fallbackNames :=
    if y.getAppFn.isConstOf ``HSMul.hSMul || y.getAppFn.isConstOf ``SMul.smul then
      #[``NumLean.hasFwdDeriv_const_smul, ``NumLean.hasFwdDeriv_smul_const,
        `NumLean.hasFwdDeriv_smul_search, ``NumLean.hasFwdDeriv_smul]
    else if y.getAppFn.isConstOf ``Finset.sum then
      #[`NumLean.hasFwdDeriv_sum_search, ``NumLean.hasFwdDeriv_sum]
    else #[]
  for name in fallbackNames do
    if !results.any (·.name == name) then
      if let some info := db.entries.get? name then results := results.push info
  return results.qsort before

/-- Runtime lookup wrapper which, unlike `lookup`, updates search statistics. -/
def lookupM (y : Expr) : FwdDerivM (Array TheoremInfo) := do
  let y ← instantiateMVars y
  if !y.hasExprMVar then
    if let some names := (← get).candidateCache[y]? then
      let db := databaseExt.getState (← getEnv)
      let results := names.filterMap fun name => db.entries.get? name
      modify fun s => { s with statistics := {
        s.statistics with
          candidateCacheHits := s.statistics.candidateCacheHits + 1
          candidatesReturned := s.statistics.candidatesReturned + results.size } }
      return results
  let results ← lookup y
  modify fun s => { s with
    candidateCache := if y.hasExprMVar then s.candidateCache else
      s.candidateCache.insert y (results.map (·.name))
    statistics := { s.statistics with
      discrTreeLookups := s.statistics.discrTreeLookups + 1
      candidatesReturned := s.statistics.candidatesReturned + results.size } }
  return results

end NumLean.Tactic.FwdDeriv
