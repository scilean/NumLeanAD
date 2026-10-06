module

public import Lean

/-!
# Closing a mixed lambda/let telescope in one pass

`closeTelescope bs body` is `fun`/`let` over the declarations `bs` (free variables that need not be
in the local context) applied to `body`. `Sym.mkLambdaFVarsS` turns lets into lambdas and fails on
dependent domains, and abstracting the suffix once per binder is quadratic. Here an
`FVarId → position` map is built once; the type and value of binder `i` are traversed once with
`Sym.replaceS`, replacing an earlier binder `j < i` by the bound variable `i - 1 - j + offset`, and
so is the body (with all binders). The inputs must be maximally shared; so is the result.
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

/-- The `fun`/`let` telescope of `body` over `bs`, in order; one traversal of every type, value and
the body. -/
def closeTelescope (bs : Array Binder) (body : Expr) : SymM Expr := do
  let mut pos : Std.HashMap FVarId Nat := {}
  for h : i in [0:bs.size] do pos := pos.insert bs[i].fvarId i
  -- `e` as it appears under the first `i` binders
  let close (e : Expr) (i : Nat) : SymM Expr :=
    if !e.hasFVar then pure e else
    replaceS e fun e offset => do
      match e with
      | .fvar id =>
        match pos[id]? with
        | some j => if j < i then some <$> mkBVarS (i - 1 - j + offset) else pure (some e)
        | none => pure (some e)
      | _ => pure (if e.hasFVar then none else some e)
  let mut r ← close body bs.size
  for k in [0:bs.size] do
    let i := bs.size - 1 - k
    let b := bs[i]!
    let type ← close b.type i
    r ← match b.value? with
      | none => mkLambdaS b.name b.bi type r
      | some v => do mkLetS b.name type (← close v i) r b.nondep
  return r

end NumLeanAD.DataSynth
