module

public import Lean

/-!
# Closing a mixed lambda/let telescope in one pass

`closeTelescope bs body` is `fun`/`let` over the declarations `bs` (free variables that need not be
in the local context) applied to `body`. `Sym.mkLambdaFVarsS` turns lets into lambdas and fails on
dependent domains, and abstracting the suffix once per binder is quadratic. Here an
`FVarId → position` map is built once, and every type, value and the body is traversed once: the
binders that occur in a term `e` under the first `i` binders are collected (`collectFVars`),
abstracted (`Expr.abstract` over these few) and instantiated with the bound variables
`i - 1 - j`. The passes are the compiled ones of Lean, so the cost per term does not depend on the
interpreter; a term has to be free of loose bound variables unless it has no free variables. The
result is maximally shared.
-/

public section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

/-- A declaration to close over: lambda-bound if `value? = none`, else let-bound (`have` if
`nondep`). -/
structure Binder where
  fvarId : FVarId
  name : Name
  type : Expr
  value? : Option Expr := none
  nondep : Bool := false
  bi : BinderInfo := .default
  deriving Inhabited

/-- The `fun`/`let` telescope of `body` over `bs[start:]`, in order; the binders before `start`
are only abstracted (the result is a term under them). One traversal of every type, value and the
body. -/
def closeTelescope (bs : Array Binder) (body : Expr) (start : Nat := 0) : SymM Expr := do
  let mut pos : Std.HashMap FVarId Nat := {}
  for h : i in [0:bs.size] do pos := pos.insert bs[i].fvarId i
  -- `e` as it appears under the first `i` binders
  let close (e : Expr) (i : Nat) : SymM Expr := do
    if !e.hasFVar then return e
    let mut xs := #[]
    let mut vs := #[]
    for x in (collectFVars {} e).fvarIds do
      if let some j := pos[x]? then
        if j < i then
          xs := xs.push (.fvar x)
          vs := vs.push (.bvar (i - 1 - j))
    if xs.isEmpty then return e
    shareCommonWithoutChecks ((e.abstract xs).instantiateRev vs)
  let mut r ← close body bs.size
  for k in [0:bs.size - start] do
    let i := bs.size - 1 - k
    let b := bs[i]!
    let type ← close b.type i
    r ← match b.value? with
      | none => mkLambdaS b.name b.bi type r
      | some v => do mkLetS b.name type (← close v i) r b.nondep
  return r

end NumLeanAD.DataSynth
