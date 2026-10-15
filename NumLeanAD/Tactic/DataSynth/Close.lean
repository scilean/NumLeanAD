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
variables. With `dropUnused`, one backward pass over the binders first computes liveness (the
variables of the body are marked; a let binder at or after `start` that is not marked is dead, any
other binder is live and marks the variables of its type and value), keeping each binder's
collected variables for the forward pass, so that every term is still traversed once; the bound
variables of the kept binders are numbered by rank among the kept ones. An opaque binder
(`Binder.opaqueLvl`, the reverse engine's continuations) is closed in the same pass together with
the lambda-bound hypothesis that follows it, as `(fun F dF => rest) v (Eq.refl v)`: its type and
value are abstracted at its position like a let's, the hypothesis as the lambda it is. The telescope is built with the plain constructors and hash-consed once at the end
(`shareCommonWithoutChecks`, one pass over the new nodes), so the result is maximally shared.
-/

public section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

/-- A declaration to close over: lambda-bound if `value? = none`, else let-bound (`have` if
`nondep`), or, with `opaqueLvl := some u` (`u` the universe level of `type`), an *opaque* binder: it is
closed together with the next binder `dF` (lambda-bound, its type the equality `F = value`) as
`(fun F dF => rest) value (Eq.refl value)`, so that the kernel never unfolds `F` and compares it
syntactically (the reverse engine's continuations). -/
structure Binder where
  fvarId : FVarId
  name : Name
  type : Expr
  value? : Option Expr := none
  nondep : Bool := false
  bi : BinderInfo := .default
  opaqueLvl : Option Level := none
  deriving Inhabited

/-- The `fun`/`let` telescope of `body` over `bs[start:]`, in order; the binders before `start`
are only abstracted (the result is a term under them). One traversal of every binder and the
body, one hash-consing pass at the end unless `share` is off (a term that only the kernel
consumes). With `dropUnused`, the let binders at or after `start` that `body` does not reach
through the values and types of the kept binders are omitted; an opaque binder and its hypothesis
are kept and mark the variables of the value live. -/
def closeTelescope (bs : Array Binder) (body : Expr) (start : Nat := 0) (share := true)
    (dropUnused := false) : SymM Expr := do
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
  let fvarsOf (e : Expr) : Array FVarId := if e.hasFVar then (collectFVars {} e).fvarIds else #[]
  -- a binder's type and value as one term
  let termOf (b : Binder) : Expr := match b.value? with | none => b.type | some v => .app b.type v
  let terms := if dropUnused then bs.map termOf else #[]
  let fvs := if dropUnused then terms.map fvarsOf else #[]
  let bodyFvs := fvarsOf body
  let live : Array Bool := if !dropUnused then #[] else Id.run do
    let mut marked := Array.replicate n false
    for x in bodyFvs do
      if posOf x < n then marked := marked.set! (posOf x) true
    let mut live := Array.replicate n true
    for k in [0:n] do
      let i := n - 1 - k
      if i < start || bs[i]!.value?.isNone || bs[i]!.opaqueLvl.isSome || marked[i]! then
        for x in fvs[i]! do
          if posOf x < i then marked := marked.set! (posOf x) true
      else live := live.set! i false
    return live
  -- the number of kept binders before position `j`
  let rank : Array Nat :=
    live.foldl (init := #[0]) fun a l => a.push (a.back! + if l then 1 else 0)
  let rk (j : Nat) : Nat := if dropUnused then rank[j]! else j
  -- `e`, with the variables `fvs`, as it appears under the first `i` binders
  let close (e : Expr) (fvs : Array FVarId) (i : Nat) : Expr := Id.run do
    let mut xs := #[]
    let mut vs := #[]
    for x in fvs do
      let j := posOf x
      if j < i then
        xs := xs.push (.fvar x)
        vs := vs.push (.bvar (rk i - 1 - rk j))
    if xs.isEmpty then return e
    (e.abstract xs).instantiateRev vs
  let mut r := close body bodyFvs n
  for k in [0:n - start] do
    let i := n - 1 - k
    if dropUnused && !live[i]! then continue
    let b := bs[i]!
    let t := if dropUnused then terms[i]! else termOf b
    let c := close t (if dropUnused then fvs[i]! else fvarsOf t) i
    r := match b.value?, c with
      | none, _ => .lam b.name c r b.bi
      -- the type and the value in one traversal; `r` is already `fun dF => …` for an opaque binder
      | some _, .app type v =>
        match b.opaqueLvl with
        | some u => mkApp2 (.lam b.name type r b.bi) v (mkApp2 (mkConst ``Eq.refl [u]) type v)
        | none => .letE b.name type v r b.nondep
      | some _, _ => unreachable!
  if share then shareCommonWithoutChecks r else return r

end NumLeanAD.DataSynth
