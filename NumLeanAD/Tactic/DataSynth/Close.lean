module

public import Lean

/-!
# Closing a mixed lambda/let telescope in one pass

`closeTelescope bs body` is `fun`/`let` over the declarations `bs` (free variables that need not be
in the local context) applied to `body`. `Sym.mkLambdaFVarsS` turns lets into lambdas and fails on
dependent domains, and abstracting the suffix once per binder is quadratic. Here an
`FVarId → position` map is built once, and every binder (type and value as one term) and the body
is traversed once: the binders that occur in a term `e` under the first `i` binders are collected
(`collectFVars`), abstracted (`Expr.abstract` over these few) and instantiated with the bound
variables `i - 1 - j`. The passes are the compiled ones of Lean, so the cost per term does not
depend on the interpreter; a term has to be free of loose bound variables unless it has no free
variables. The telescope is built with the plain constructors and hash-consed once at the end
(`shareCommonWithoutChecks`, one pass over the new nodes), so the result is maximally shared.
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
are only abstracted (the result is a term under them). One traversal of every binder and the
body, one hash-consing pass at the end. -/
def closeTelescope (bs : Array Binder) (body : Expr) (start : Nat := 0) : SymM Expr := do
  let pos : Std.HashMap FVarId Nat := Std.HashMap.insertMany {} (bs.map (·.fvarId) |>.zipIdx)
  -- `e` as it appears under the first `i` binders
  let close (e : Expr) (i : Nat) : Expr := Id.run do
    if !e.hasFVar then return e
    let mut xs := #[]
    let mut vs := #[]
    for x in (collectFVars {} e).fvarIds do
      if let some j := pos[x]? then
        if j < i then
          xs := xs.push (.fvar x)
          vs := vs.push (.bvar (i - 1 - j))
    if xs.isEmpty then return e
    (e.abstract xs).instantiateRev vs
  let mut r := close body bs.size
  for k in [0:bs.size - start] do
    let i := bs.size - 1 - k
    let b := bs[i]!
    r := match b.value? with
      | none => .lam b.name (close b.type i) r b.bi
      | some v =>
        -- the type and the value in one traversal
        match close (.app b.type v) i with
        | .app type v => .letE b.name type v r b.nondep
        | _ => unreachable!
  shareCommonWithoutChecks r

end NumLeanAD.DataSynth
