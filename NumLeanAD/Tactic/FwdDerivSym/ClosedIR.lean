import Lean.Meta.Sym
import NumLeanAD.Tactic.FwdDerivSym.Types

namespace NumLean.Tactic.FwdDerivSym.S4a

open Lean NumLean.Tactic.FwdDerivSym

structure RuleVarId where index : Nat deriving Inhabited, BEq, Hashable, Repr
structure UniverseVarId where index : Nat deriving Inhabited, BEq, Hashable, Repr

/-- A context identity plus an audit fingerprint of its unique ordered slots. -/
structure ContextKey where
  id : ContextId
  fingerprint : UInt64
  deriving BEq, Hashable, Repr

inductive ClosedLevel where
  | zero | succ (level : ClosedLevel) | max (left right : ClosedLevel)
  | imax (left right : ClosedLevel) | targetParam (index : Nat) | ruleVar (id : UniverseVarId)
  deriving Inhabited, BEq, Repr

inductive ClosedExpr where
  | bvar (index : Nat) | ruleVar (id : RuleVarId) | contextSlot (index : Nat)
  | sort (level : ClosedLevel) | const (name : Name) (levels : List ClosedLevel)
  | app (fn arg : ClosedExpr)
  | lam (name : Name) (type body : ClosedExpr) (info : BinderInfo)
  | forallE (name : Name) (type body : ClosedExpr) (info : BinderInfo)
  | letE (name : Name) (type value body : ClosedExpr) (nondep : Bool)
  | lit (literal : Literal) | proj (typeName : Name) (index : Nat) (struct : ClosedExpr)
  deriving Inhabited, BEq, Repr

structure ScopedTerm where
  expr : ClosedExpr
  sourceDepth : Nat
  deriving Inhabited, BEq, Repr

structure Assignment where
  context : ContextKey
  terms : Array (Option ScopedTerm)
  universes : Array (Option ClosedLevel)
  deriving BEq, Repr

def Assignment.empty (context : ContextKey) (termCount universeCount : Nat) : Assignment :=
  { context, terms := Array.replicate termCount none, universes := Array.replicate universeCount none }

private def uniqueSlots (slots : Array FVarId) : Bool :=
  (Array.range slots.size).all fun i => (Array.range i).all fun j => slots[i]! != slots[j]!

def contextKey (id : ContextId) (slots : Array FVarId) : Except String ContextKey := do
  unless uniqueSlots slots do throw "context slots must be unique"
  pure { id, fingerprint := hash slots.toList }

private def closeLevel (ruleParams targetParams : List Name) (u : Level) : Except String ClosedLevel :=
  let rec go : Level → Except String ClosedLevel
    | .zero => pure .zero
    | .succ u => .succ <$> go u
    | .max u v => .max <$> go u <*> go v
    | .imax u v => .imax <$> go u <*> go v
    | .param name =>
      match ruleParams.idxOf? name with
      | some i => pure (.ruleVar { index := i })
      | none => match targetParams.idxOf? name with
        | some i => pure (.targetParam i)
        | none => throw s!"unlisted universe parameter {name}"
    | .mvar _ => throw "universe metavariables are not supported"
  go u.normalize

partial def wellScoped (depth : Nat) : ClosedExpr → Bool
  | .bvar i => i < depth
  | .app f a => wellScoped depth f && wellScoped depth a
  | .lam _ t b _ | .forallE _ t b _ => wellScoped depth t && wellScoped (depth + 1) b
  | .letE _ t v b _ => wellScoped depth t && wellScoped depth v && wellScoped (depth + 1) b
  | .proj _ _ s => wellScoped depth s
  | _ => true

private partial def close (ruleVars : Array FVarId) (ruleParams targetParams : List Name)
    (slots : Array FVarId) (depth : Nat) : Expr → Except String ClosedExpr
  | .bvar i => if i < depth then pure (.bvar i) else throw s!"dangling de Bruijn index {i} at depth {depth}"
  | .fvar id =>
    match ruleVars.findIdx? (· == id) with
    | some i => pure (.ruleVar { index := i })
    | none => match slots.findIdx? (· == id) with
      | some i => pure (.contextSlot i)
      | none => throw "free variable is neither a rule variable nor a context slot"
  | .mvar _ => throw "expression metavariables are not supported"
  | .sort u => .sort <$> closeLevel ruleParams targetParams u
  | .const n us => .const n <$> us.mapM (closeLevel ruleParams targetParams)
  | .app f a => .app <$> close ruleVars ruleParams targetParams slots depth f
      <*> close ruleVars ruleParams targetParams slots depth a
  | .lam n t b bi => .lam n <$> close ruleVars ruleParams targetParams slots depth t
      <*> close ruleVars ruleParams targetParams slots (depth + 1) b <*> pure bi
  | .forallE n t b bi => .forallE n <$> close ruleVars ruleParams targetParams slots depth t
      <*> close ruleVars ruleParams targetParams slots (depth + 1) b <*> pure bi
  | .letE n t v b nd => .letE n <$> close ruleVars ruleParams targetParams slots depth t
      <*> close ruleVars ruleParams targetParams slots depth v
      <*> close ruleVars ruleParams targetParams slots (depth + 1) b <*> pure nd
  | .lit l => pure (.lit l)
  | .mdata _ b => close ruleVars ruleParams targetParams slots depth b
  | .proj n i s => .proj n i <$> close ruleVars ruleParams targetParams slots depth s

/-- Target parameters are indexed by the supplied policy; raw unlisted params are rejected. -/
def closeTarget (id : ContextId) (slots : Array FVarId) (targetParams : List Name)
    (expr : Expr) : Except String (ContextKey × ClosedExpr) := do
  let key ← contextKey id slots
  let result ← close #[] [] targetParams slots 0 expr
  unless wellScoped 0 result do throw "closed target is not well scoped"
  pure (key, result)

def closeRuleFragment (vars : Array FVarId) (uvars : List Name) (expr : Expr) : Except String ClosedExpr := do
  let result ← close vars uvars [] #[] 0 expr
  unless wellScoped 0 result do throw "closed rule fragment is not well scoped"
  pure result

/-- Convert Sym de-Bruijn pattern variables while rejecting all unlisted raw level parameters. -/
partial def closeSymPattern (termCount : Nat) (uvars : List Name) (depth : Nat) :
    Expr → Except String ClosedExpr
  | .bvar i =>
    if i < depth then pure (.bvar i)
    else if i - depth < termCount then pure (.ruleVar { index := termCount - (i - depth) - 1 })
    else throw "out-of-range Sym pattern variable"
  | .fvar _ => throw "free variables are unsupported in stored rule patterns"
  | .mvar _ => throw "metavariables are unsupported in stored rule patterns"
  | .sort u => .sort <$> closeLevel uvars [] u
  | .const n us => .const n <$> us.mapM (closeLevel uvars [])
  | .app f a => .app <$> closeSymPattern termCount uvars depth f <*> closeSymPattern termCount uvars depth a
  | .lam n t b bi => .lam n <$> closeSymPattern termCount uvars depth t
      <*> closeSymPattern termCount uvars (depth + 1) b <*> pure bi
  | .forallE n t b bi => .forallE n <$> closeSymPattern termCount uvars depth t
      <*> closeSymPattern termCount uvars (depth + 1) b <*> pure bi
  | .letE n t v b nd => .letE n <$> closeSymPattern termCount uvars depth t
      <*> closeSymPattern termCount uvars depth v
      <*> closeSymPattern termCount uvars (depth + 1) b <*> pure nd
  | .lit l => pure (.lit l)
  | .mdata _ b => closeSymPattern termCount uvars depth b
  | .proj n i s => .proj n i <$> closeSymPattern termCount uvars depth s

/-- Translate references to surrounding binders between scopes without capture. -/
partial def translateScope (sourceDepth destinationDepth : Nat) (expr : ClosedExpr) : Except String ClosedExpr := do
  let rec go (localDepth : Nat) : ClosedExpr → Except String ClosedExpr
    | .bvar i =>
      if i < localDepth then pure (.bvar i)
      else do
        let sourceIndex := i - localDepth
        if sourceIndex >= sourceDepth then
          throw "assignment contains a dangling de Bruijn index"
        let binderLevel := sourceDepth - sourceIndex - 1
        if binderLevel >= destinationDepth then
          throw "assignment references a binder unavailable at destination"
        pure (.bvar (localDepth + destinationDepth - binderLevel - 1))
    | .app f a => .app <$> go localDepth f <*> go localDepth a
    | .lam n t b bi => .lam n <$> go localDepth t <*> go (localDepth + 1) b <*> pure bi
    | .forallE n t b bi => .forallE n <$> go localDepth t <*> go (localDepth + 1) b <*> pure bi
    | .letE n t v b nd => .letE n <$> go localDepth t <*> go localDepth v
        <*> go (localDepth + 1) b <*> pure nd
    | .proj n i s => .proj n i <$> go localDepth s
    | e => pure e
  let result ← go 0 expr
  unless wellScoped destinationDepth result do throw "scope translation produced an ill-scoped term"
  pure result

end NumLean.Tactic.FwdDerivSym.S4a
