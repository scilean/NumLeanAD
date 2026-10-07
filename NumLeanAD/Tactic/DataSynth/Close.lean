module

public import Lean

/-!
# Closing a mixed lambda/let telescope in one pass

`closeTelescope bs body` is `fun`/`let` over the declarations `bs` (free variables that need not be
in the local context) applied to `body`. `Sym.mkLambdaFVarsS` turns lets into lambdas and fails on
dependent domains, and abstracting the suffix once per binder is quadratic. Here an
`FVarId → position` map is built once (an array indexed by the serial when all the variables are
named `p.k` with one `p` and dense `k`, as the engine's are: a hash map lookup costs about 70
small allocations interpreted, the array one a few), and every binder (type and value as one
term) and the body is traversed once: the binders that occur in a term `e` under the first `i`
binders are collected (`collectFVars`), abstracted (`Expr.abstract` over these few) and
instantiated with the bound variables `i - 1 - j`. The passes are the compiled ones of Lean, so the cost per term does not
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
body, one hash-consing pass at the end unless `share` is off (a term that only the kernel
consumes). -/
def closeTelescope (bs : Array Binder) (body : Expr) (start : Nat := 0) (share := true) :
    SymM Expr := do
  let n := bs.size
  -- the position of a binder by its variable: an array indexed by the serial if the variables
  -- are all named `base.k` with dense `k` (the engine's), else a hash map; `n` means not a binder
  let base := match bs[0]? with | some b => b.fvarId.name.getPrefix | none => .anonymous
  let serial? (x : FVarId) : Option Nat := match x.name with
    | .num p k => if p == base then some k else none
    | _ => none
  let serials := bs.map (serial? ·.fvarId)
  let dense := serials.all (·.any (· < 8 * n + 1024))
  let byIdx : Array Nat := if dense then
      serials.zipIdx.foldl (init := Array.replicate (serials.foldl (fun m k => max m (k.getD 0)) 0 + 1) n)
        fun a (k, i) => a.set! (k.getD 0) i
    else #[]
  let byMap : Std.HashMap FVarId Nat := if dense then {} else
    Std.HashMap.insertMany {} (bs.map (·.fvarId) |>.zipIdx)
  let posOf (x : FVarId) : Nat :=
    if dense then (serial? x).elim n (byIdx.getD · n) else byMap.getD x n
  -- `e` as it appears under the first `i` binders
  let close (e : Expr) (i : Nat) : Expr := Id.run do
    if !e.hasFVar then return e
    let mut xs := #[]
    let mut vs := #[]
    for x in (collectFVars {} e).fvarIds do
      let j := posOf x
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
  if share then shareCommonWithoutChecks r else return r

end NumLeanAD.DataSynth
