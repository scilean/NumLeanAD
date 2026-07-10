import NumLeanAD.Tactic.FwdDeriv.Types

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta

/-- The syntactic input context together with its ordered free-variable leaves. -/
structure ContextDescriptor where
  expression : Expr
  leaves : Array Expr
deriving Inhabited

/-- The three cases needed by constant and projection dispatch. -/
inductive DependencyKind where
  | none
  | all
  | proper
deriving Inhabited, BEq, Repr

/-- Exact dependency bits and their coarse classification. -/
structure DependencyAnalysis where
  dependencies : Dependencies
  kind : DependencyKind
deriving Inhabited, BEq, Repr

private def throwMalformedContext (x : Expr) (detail : MessageData) : MetaM α :=
  throwError "unsupported forward-derivative context: {detail}\ncontext:{indentExpr x}"

private partial def flattenContextAux
    (root current : Expr) (seen : ExprSet) (leaves : Array Expr) : MetaM (ExprSet × Array Expr) := do
  let current := current.consumeMData
  if current.isAppOfArity ``Prod.mk 4 then
    let args := current.getAppArgs
    let left := args[2]!.consumeMData
    let right := args[3]!
    let .fvar leftId := left
      | throwMalformedContext root "each non-final left component must be a free variable"
    if seen.contains left then
      throwMalformedContext root m!"the free variable {leftId.name} occurs more than once"
    flattenContextAux root right (seen.insert left) (leaves.push left)
  else
    let .fvar leafId := current
      | throwMalformedContext root "the final component must be a free variable"
    if seen.contains current then
      throwMalformedContext root m!"the free variable {leafId.name} occurs more than once"
    pure (seen.insert current, leaves.push current)

/--
Extract the free-variable leaves of a singleton or right-associated `Prod.mk` context.
Product-valued free variables remain single leaves; only explicit `Prod.mk` nodes are flattened.
-/
def flattenContext (x : Expr) : MetaM ContextDescriptor := do
  let x ← instantiateMVars x
  if x.hasExprMVar then
    throwMalformedContext x "the context contains unresolved metavariables"
  discard <| inferType x
  let (_, leaves) ← flattenContextAux x x {} #[]
  return { expression := x, leaves }

/-- Classify an exact, nonempty context dependency bitset. -/
def Dependencies.kind (dependencies : Dependencies) : DependencyKind :=
  if dependencies.all (· == false) then
    .none
  else if dependencies.all (· == true) then
    .all
  else
    .proper

private partial def markDependencies
    (leafIndices : Std.HashMap FVarId Nat) (e : Expr)
    (dependencies : Dependencies) : MetaM Dependencies := do
  match e with
  | .fvar fvarId =>
    match leafIndices[fvarId]? with
    | some index => pure <| dependencies.set! index true
    | none => pure dependencies
  | .mvar mvarId =>
    throwError "cannot analyze dependencies of an expression containing unresolved metavariable ?{mvarId.name}"
  | .app fn arg =>
    markDependencies leafIndices arg (← markDependencies leafIndices fn dependencies)
  | .lam _ type body _ | .forallE _ type body _ =>
    markDependencies leafIndices body (← markDependencies leafIndices type dependencies)
  | .letE _ type value body _ =>
    let dependencies ← markDependencies leafIndices type dependencies
    let dependencies ← markDependencies leafIndices value dependencies
    markDependencies leafIndices body dependencies
  | .mdata _ body =>
    markDependencies leafIndices body dependencies
  | .proj _ _ struct =>
    markDependencies leafIndices struct dependencies
  | .bvar _ | .sort _ | .const _ _ | .lit _ =>
    pure dependencies

/--
Compute and cache the exact occurrences of `context.leaves` in `y`.

The cache key contains both the original context expression and `y`; this prevents a result from one
compressed recursive context being reused for another. Free parameters not listed in the context
are deliberately ignored.
-/
def analyzeDependencies (context : ContextDescriptor) (y : Expr) : FwdDerivM DependencyAnalysis := do
  let y ← instantiateMVars y
  let cacheKey := mkApp context.expression y
  if let some dependencies := (← get).dependencyCache[cacheKey]? then
    modify fun state =>
      { state with statistics :=
          { state.statistics with
            dependencyCacheHits := state.statistics.dependencyCacheHits + 1 } }
    return { dependencies, kind := dependencies.kind }

  let mut leafIndices : Std.HashMap FVarId Nat := {}
  for index in [:context.leaves.size] do
    let .fvar fvarId := context.leaves[index]!.consumeMData
      | throwError "invalid forward-derivative context descriptor: leaf {index} is not a free variable"
    if leafIndices.contains fvarId then
      throwError "invalid forward-derivative context descriptor: duplicate leaf at index {index}"
    leafIndices := leafIndices.insert fvarId index
  if context.leaves.isEmpty then
    throwError "invalid forward-derivative context descriptor: no leaves"

  let dependencies ← markDependencies leafIndices y (Array.replicate context.leaves.size false)
  modify fun state => { state with dependencyCache := state.dependencyCache.insert cacheKey dependencies }
  return { dependencies, kind := dependencies.kind }

/-- Flatten `x` and analyze `y` in one call. -/
def analyzeContextDependencies (x y : Expr) : FwdDerivM DependencyAnalysis := do
  analyzeDependencies (← flattenContext x) y

end NumLean.Tactic.FwdDeriv
