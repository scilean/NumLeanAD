import Mathlib.Lean.Meta.RefinedDiscrTree
import NumLeanAD.AD.HasFwdDeriv
import NumLeanAD.Tactic.FwdDeriv.Types

syntax (name := fwdDerivAttr) "fwd_deriv" (prio)? : attr

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta Elab

structure RegistrationDatabase where
  tree : RefinedDiscrTree Name := {}
  entries : Std.HashMap Name TheoremInfo := {}
  headEntries : Std.HashMap Name (Array Name) := {}
  fallbackEntries : Array Name := #[]
  nextOrder : Nat := 0
deriving Inhabited

private structure Entry where
  info : TheoremInfo
  keys : List (RefinedDiscrTree.Key × RefinedDiscrTree.LazyEntry)
  head? : Option Name
deriving Inhabited

initialize databaseExt : SimpleScopedEnvExtension Entry RegistrationDatabase ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := {}
    addEntry := fun db entry =>
      { tree := entry.keys.foldl (fun tree (key, lazyEntry) =>
          tree.insert key (lazyEntry, entry.info.name)) db.tree
        entries := db.entries.insert entry.info.name entry.info
        headEntries := match entry.head? with
          | some head => db.headEntries.insert head
              ((db.headEntries.get? head).getD #[] |>.push entry.info.name)
          | none => db.headEntries
        fallbackEntries := if entry.head?.isNone then
          db.fallbackEntries.push entry.info.name else db.fallbackEntries
        nextOrder := db.nextOrder + 1 }
  }

private def theoremEntry (declName : Name) (priority order : Nat) : MetaM Entry := do
  let info ← getConstInfo declName
  let (xs, _, conclusion) ← forallMetaTelescopeReducing info.type
  let conclusion ← whnf conclusion
  let relationName? := conclusion.getAppFn.constName?
  unless relationName? == some ``NumLean.HasFwdDeriv ||
      relationName? == some `NumLean.HasRevDeriv do
    throwError "@[fwd_deriv] requires a theorem whose conclusion is a supported derivative relation, got{indentExpr conclusion}"
  let args := conclusion.getAppArgs
  if args.size < 3 then
    throwError "@[fwd_deriv] derivative relation has no final function/input/output triple"
  let functionIndex := args.size - 3
  let inputIndex := args.size - 2
  let outputIndex := args.size - 1
  let f := args[functionIndex]!
  let fType ← whnf (← inferType f)
  let .forallE _ sourceType _ _ := fType
    | throwError "@[fwd_deriv] conclusion function is not unary{indentExpr f}"
  let x ← mkFreshExprMVar (some sourceType) .natural `x
  let body ← RelationLayout.body f x
  let keys ← RefinedDiscrTree.initializeLazyEntryWithEta body
  return {
    info := {
      name := declName
      priority
      order
      numBinders := xs.size
      xdxArgIndex := inputIndex
      ydyArgIndex := outputIndex }
    keys
    head? := body.consumeMData.getAppFn.constName?
  }

def addTheorem (declName : Name) (kind : AttributeKind := .global)
    (priority : Nat := eval_prio default) : MetaM Unit := do
  let db := databaseExt.getState (← getEnv)
  databaseExt.add (← theoremEntry declName priority db.nextOrder) kind

initialize registerBuiltinAttribute {
  name := `fwdDerivAttr
  descr := "register a theorem in NumLeanAD's symbolic derivative database"
  applicationTime := .afterCompilation
  add := fun declName stx kind => MetaM.run' do
    addTheorem declName kind (← getAttrParamOptPrio stx[1])
  erase := fun _ => throwError "fwd_deriv attribute erasure is not supported"
}

private def before (a b : TheoremInfo) : Bool :=
  a.priority > b.priority || (a.priority == b.priority && a.order < b.order)

def coarseCandidates (db : RegistrationDatabase) (body : Expr) : Array TheoremInfo :=
  let names := match body.consumeMData.getAppFn.constName? with
    | some head => (db.headEntries.get? head).getD #[] ++ db.fallbackEntries
    | none => db.fallbackEntries
  names.filterMap (db.entries.get? ·) |>.qsort before

/-- Read-only registration snapshot for tooling and independent tactic implementations. -/
def registeredTheorems (env : Environment) : Array TheoremInfo :=
  (databaseExt.getState env).entries.toArray.map (·.2) |>.qsort before

/-- Return rules matching a differentiated expression body. -/
def lookup (target : Expr) : MetaM (Array TheoremInfo) := do
  let db := databaseExt.getState (← getEnv)
  if target.consumeMData.getAppFn.constName?.isSome then
    return coarseCandidates db target
  let (matchResult, _) ← db.tree.getMatch target (unify := false) (matchRootStar := true)
  return (matchResult.flatten.flatten.filterMap fun name => db.entries.get? name).qsort before

def registrationDatabase (env : Environment) : RegistrationDatabase :=
  databaseExt.getState env

def sortTheorems (rules : Array TheoremInfo) : Array TheoremInfo :=
  rules.qsort before

end NumLean.Tactic.FwdDeriv
