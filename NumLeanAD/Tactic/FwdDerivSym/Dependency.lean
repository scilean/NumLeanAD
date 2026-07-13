import NumLeanAD.Tactic.FwdDerivSym.Types

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

/-- Validated legacy-compatible right-spine context. Construction is private. -/
structure ProductContext where
  private mk ::
  root : Expr
  scalar? : Option Expr
  sourceTangent? : Option Expr
  sourcePoint? : Option Expr
  structures? : Option CalculusStructures
  leaves : Array Expr
  leafIds : Array FVarId
  slots : Std.HashMap FVarId Nat
  deriving Inhabited

private def malformedContext (root : Expr) (detail : MessageData) : Lean.Meta.Sym.SymM α :=
  throwError "unsupported forward-derivative context: {detail}\ncontext:{indentExpr root}"

private partial def flattenContextAux (root : Expr) (scalar sourceTangent sourcePoint : Option Expr)
    (structures : Option CalculusStructures) (current : Expr) (leaves : Array Expr)
    (slots : Std.HashMap FVarId Nat) : Lean.Meta.Sym.SymM ProductContext := do
  let current := current.consumeMData
  if current.isAppOfArity ``Prod.mk 4 then
    let args := current.getAppArgs
    let left := args[2]!.consumeMData
    let .fvar id := left
      | malformedContext root "each non-final left component must be a free variable"
    if slots.contains id then
      malformedContext root m!"the free variable {id.name} occurs more than once"
    flattenContextAux root scalar sourceTangent sourcePoint structures args[3]! (leaves.push left)
      (slots.insert id leaves.size)
  else
    let .fvar id := current | malformedContext root "the final component must be a free variable"
    if slots.contains id then
      malformedContext root m!"the free variable {id.name} occurs more than once"
    let leaves := leaves.push current
    pure ⟨root, scalar, sourceTangent, sourcePoint, structures, leaves, leaves.map (·.fvarId!),
      slots.insert id (leaves.size - 1)⟩

/-- Legacy-compatible flattening: only an explicit right spine is structural. -/
def reflectProductContextExact (root scalar sourceTangent sourcePoint : Expr)
    (structures : CalculusStructures) : Lean.Meta.Sym.SymM ProductContext := do
  let root ← Lean.Meta.Sym.shareCommon root
  flattenContextAux root (some scalar) (some sourceTangent) (some sourcePoint) (some structures)
    root #[] {}

/-- Dependency-only context reflection. Projection construction requires the exact variant. -/
def reflectProductContext (root : Expr) : Lean.Meta.Sym.SymM ProductContext := do
  let root ← Lean.Meta.Sym.shareCommon root
  flattenContextAux root none none none none root #[] {}

private def validateProductContext (context : ProductContext) : Lean.Meta.Sym.SymM Unit := do
  unless context.leaves.size == context.leafIds.size &&
      context.slots.size == context.leafIds.size do
    throwError "fwd_deriv_sym: invalid product context leaf-map cardinality"
  for i in [:context.leaves.size] do
    let .fvar id := context.leaves[i]!.consumeMData
      | throwError "fwd_deriv_sym: invalid product context leaf at slot {i}"
    unless context.leafIds[i]! == id && context.slots[id]? == some i do
      throwError "fwd_deriv_sym: product context leaf-map does not exactly match its ordered leaves"

/-- Compact dependency storage; one machine word represents 64 context leaves. -/
structure DependencyBits where
  private mk ::
  words : Array UInt64
  size : Nat
  deriving Inhabited, BEq

inductive DependencyKind where
  | none | all | proper
  deriving Inhabited, BEq, Repr

structure DependencyStats where
  uniqueNodes : Nat := 0
  memoHits : Nat := 0
  bitsetUnions : Nat := 0
  cacheHits : Nat := 0
  cacheMisses : Nat := 0
  deriving Inhabited

structure DependencyResult where
  bits : DependencyBits
  kind : DependencyKind
  stats : DependencyStats
  deriving Inhabited

private def DependencyBits.empty (size : Nat) : DependencyBits :=
  { words := Array.replicate ((size + 63) / 64) 0, size }

private def DependencyBits.singleton (size index : Nat) : DependencyBits :=
  let result := empty size
  let word := (result.words[index / 64]!) |||
    UInt64.shiftLeft 1 (UInt64.ofNat (index % 64))
  { result with words := result.words.set! (index / 64) word }

def DependencyBits.contains (bits : DependencyBits) (index : Nat) : Bool :=
  index < bits.size && (bits.words[index / 64]! &&& UInt64.shiftLeft 1 (UInt64.ofNat (index % 64))) != 0

def DependencyBits.count (bits : DependencyBits) : Nat :=
  (Array.range bits.size).countP bits.contains

def DependencyBits.toBools (bits : DependencyBits) : Array Bool :=
  (Array.range bits.size).map bits.contains

private def union (left right : DependencyBits) : DependencyBits :=
  { left with words := Array.zipWith (· ||| ·) left.words right.words }

private def children : Expr → Array Expr
  | .app f a => #[f, a]
  | .lam _ t b _ | .forallE _ t b _ => #[t, b]
  | .letE _ t v b _ => #[t, v, b]
  | .mdata _ b | .proj _ _ b => #[b]
  | _ => #[]

private partial def visit (leafSlots : Std.HashMap FVarId Nat) (size : Nat) (e : Expr)
    (memo : Std.HashMap Lean.Meta.Sym.ExprPtr DependencyBits) (stats : DependencyStats) :
    Lean.Meta.Sym.SymM
      (DependencyBits × Std.HashMap Lean.Meta.Sym.ExprPtr DependencyBits × DependencyStats) := do
    let ptr : Lean.Meta.Sym.ExprPtr := { expr := e }
    if let some bits := memo[ptr]? then
      return (bits, memo, { stats with memoHits := stats.memoHits + 1 })
    if let .mvar id := e then
      throwError "fwd_deriv_sym: unresolved metavariable in dependency DAG ?{id.name}"
    let mut bits := match e with
      | .fvar id => leafSlots[id]?.map (DependencyBits.singleton size) |>.getD (.empty size)
      | _ => .empty size
    let mut memo := memo
    let mut stats := { stats with uniqueNodes := stats.uniqueNodes + 1 }
    for child in children e do
      let (childBits, nextMemo, nextStats) ← visit leafSlots size child memo stats
      memo := nextMemo
      stats := nextStats
      bits := union bits childBits
      stats := { stats with bitsetUnions := stats.bitsetUnions + 1 }
    return (bits, memo.insert ptr bits, stats)

private structure DependencyCacheKey where
  context : ContextId
  contextRoot : Lean.Meta.Sym.ExprPtr
  leaves : Array FVarId
  leafSlots : Array (FVarId × Nat)
  outputRoot : Lean.Meta.Sym.ExprPtr
  deriving BEq, Hashable

private structure DependencyCacheState where
  entries : Std.HashMap DependencyCacheKey DependencyBits := {}
  hits : Nat := 0
  misses : Nat := 0
  traversals : Nat := 0
  deriving Inhabited

initialize dependencyCacheExt : Lean.Meta.Sym.SymExtension DependencyCacheState ←
  Lean.Meta.Sym.registerSymExtension (pure {})

/- The extension is deliberately scoped to one `SymM.run`: future reflection, S2, and search phases
can reuse an analysis inside one pipeline, while independent diagnostics start with an empty cache. -/

private def classify (bits : DependencyBits) : DependencyKind :=
  let selected := bits.count
  if selected == 0 then .none else if selected == bits.size then .all else .proper

/-- Pointer-memoized bottom-up dependency analysis of a shared expression DAG. -/
def analyzeDependencyDAG (contextId : ContextId) (context : ProductContext) (root : Expr) :
    Lean.Meta.Sym.SymM DependencyResult := do
  validateProductContext context
  let contextRoot := context.root
  let leaves := context.leafIds
  let leafSlots := context.slots
  if root.hasExprMVar || root.hasLevelMVar || contextRoot.hasExprMVar || contextRoot.hasLevelMVar then
    throwError "fwd_deriv_sym: dependency cache requires stable shared roots"
  root.checkMaxShared "fwd_deriv_sym dependency root"
  contextRoot.checkMaxShared "fwd_deriv_sym product-context root"
  let key : DependencyCacheKey :=
    { context := contextId, contextRoot := { expr := contextRoot }, leaves,
      leafSlots := leaves.mapIdx fun index id => (id, leafSlots[id]?.getD (index + leaves.size)),
      outputRoot := { expr := root } }
  let state ← dependencyCacheExt.getState
  if let some bits := state.entries[key]? then
    dependencyCacheExt.modifyState fun state => { state with hits := state.hits + 1 }
    return { bits, kind := classify bits, stats := { cacheHits := 1 } }
  let (bits, _, stats) ← visit leafSlots leaves.size root {} {}
  dependencyCacheExt.modifyState fun state =>
    let state := { state with entries := state.entries.insert key bits }
    let state := { state with misses := state.misses + 1 }
    { state with traversals := state.traversals + 1 }
  pure { bits, kind := classify bits, stats := { stats with cacheMisses := 1 } }

namespace Internal

structure DependencyCacheCounters where
  entries : Nat
  hits : Nat
  misses : Nat
  traversals : Nat
  deriving Inhabited, BEq, Repr

def dependencyCacheCounters : Lean.Meta.Sym.SymM DependencyCacheCounters := do
  let state ← dependencyCacheExt.getState
  pure (DependencyCacheCounters.mk state.entries.size state.hits state.misses state.traversals)

def recordDependencyCacheHitAfterRollback : Lean.Meta.Sym.SymM Unit :=
  dependencyCacheExt.modifyState fun state => { state with hits := state.hits + 1 }

/-- Bounds-checked test access without exposing representation constructors. -/
def singletonBitsForTest (size index : Nat) : Except String DependencyBits :=
  if index < size then .ok (.singleton size index)
  else .error s!"dependency bit index {index} is outside size {size}"

end Internal

end NumLean.Tactic.FwdDerivSym
