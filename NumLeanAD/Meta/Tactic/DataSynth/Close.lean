/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
variables of the kept binders are numbered by rank among the kept ones. The telescope is built with
the plain constructors and hash-consed once at the end (`shareCommonWithoutChecks`, one pass over
the new nodes), so the result is maximally shared.

## A proof telescope is split (`split := true`)

The kernel infers the type of `let x₁ := v₁; …; let xₙ := vₙ; b` as the type `T` of `b` under the
lets `T` depends on, and it removes a let that `T` does not depend on by lowering the loose bound
variables of the whole type built so far (`local_ctx::mk_binding`, `lower_loose_bvars`): a traversal
of every subterm that mentions an earlier binding, once per dead let. A proof telescope
interleaves the data its statement mentions with proofs and kernel-only data, all dead in the type,
and the statement of the engine's last equation `F' x = (y, fun dy dx => tape)` mentions the data
everywhere: the check was quadratic in the number of bindings (2026-11-10: about `69·n²`
heartbeats of the `114·n²` of a reverse let chain).

With `split`, for a body that is one of the telescope's own let-bound variables (the last
equation, of type `T`), the let binders `T` depends on (through the kept ones' types and values)
come first, in their order, and all the others follow inside `@id T (let …; body)`: the inner
telescope's type has no loose bound variable (its binders are dead and the outer ones are free
variables of the kernel's inner pass), so removing a dead let costs nothing, and the outer
telescope has no dead let. The type of the whole is the one it had (`∀ x, let <the live data>; T`).
The reordering is sound: a live binder depends on live binders only, and the others keep their
order after all the live ones.
-/

public section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

/-- A declaration to close over: lambda-bound if `value? = none`, else let-bound (`have` if
`nondep`). `sealed` marks a let whose value is an opaque alias (`(sealed v).1`, the reverse engine's
continuations): its value is not the term the variable stands for and is never put in its place
(`Fwd.unfoldDecls`). -/
structure Binder where
  fvarId : FVarId
  name : Name
  type : Expr
  value? : Option Expr := none
  nondep : Bool := false
  bi : BinderInfo := .default
  sealed : Bool := false
  deriving Inhabited

/-- The `fun`/`let` telescope of `body` over `bs[start:]`, in order; the binders before `start`
are only abstracted (the result is a term under them). One traversal of every binder and the
body, one hash-consing pass at the end unless `share` is off (a term that only the kernel
consumes). With `dropUnused`, the let binders at or after `start` that `body` does not reach
through the values and types of the kept binders are omitted. With `split` (a proof telescope,
module doc), for a `body` that is a let-bound variable of `bs[start:]`, of type `T`, the let binders
`T` does not depend on are closed in an inner block `@id T …` after the others (the body's own
binder among them); nothing is split if `body` is no such variable, `T` is no equation (the engine's
proofs are; the block is `id` at a proposition), or a lambda binder follows a let (it could not be
moved in front of it). -/
def closeTelescope (bs : Array Binder) (body : Expr) (start : Nat := 0) (share := true)
    (dropUnused := false) (split := false) : SymM Expr := do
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
  -- the statement of a split telescope
  let T? : Option Expr := Id.run do
    unless split && !dropUnused do return none
    let .fvar x := body | return none
    let ib := posOf x
    unless start ≤ ib && ib < n && bs[ib]!.value?.isSome && bs[ib]!.type.isAppOf ``Eq do
      return none
    let mut seenLet := false
    for i in [start:n] do
      if bs[i]!.value?.isSome then seenLet := true
      else if seenLet then return none
    return some bs[ib]!.type
  -- liveness, from the body (`dropUnused`) or from the statement (`split`): the binders are
  -- reordered or dropped
  let analyze := dropUnused || T?.isSome
  let terms := if analyze then bs.map termOf else #[]
  let fvs := if analyze then terms.map fvarsOf else #[]
  let bodyFvs := fvarsOf body
  let TFvs := match T? with | some T => fvarsOf T | none => #[]
  let live : Array Bool := if !analyze then #[] else Id.run do
    let mut marked := Array.replicate n false
    for x in (if dropUnused then bodyFvs else TFvs) do
      if posOf x < n then marked := marked.set! (posOf x) true
    let mut live := Array.replicate n true
    for k in [0:n] do
      let i := n - 1 - k
      if i < start || bs[i]!.value?.isNone || marked[i]! then
        for x in fvs[i]! do
          if posOf x < i then marked := marked.set! (posOf x) true
      else live := live.set! i false
    return live
  -- the binders of the result from `start`, in its order (indices into `bs`): the live ones, then
  -- in a split telescope the others, from `boundary`
  let (kept, boundary) : Array Nat × Nat := if !analyze then (#[], n - start) else Id.run do
    let mut kept := #[]
    for i in [start:n] do
      if live[i]! then kept := kept.push i
    let boundary := kept.size
    if T?.isSome then
      for i in [start:n] do
        unless live[i]! do kept := kept.push i
    return (kept, boundary)
  let m := if analyze then kept.size else n - start
  -- the position of a binder in the result (a dropped one is in no kept term)
  let np : Array Nat := if !analyze then #[] else
    kept.zipIdx.foldl (init := Array.range n) fun a (i, q) => a.set! i (start + q)
  -- `e`, with the variables `fvs`, as it appears under the first `p` binders of the result
  let close (e : Expr) (fvs : Array FVarId) (p : Nat) : Expr := Id.run do
    let mut xs := #[]
    let mut vs := #[]
    for x in fvs do
      let j := posOf x
      if j < n then
        let q := if analyze then np[j]! else j
        if q < p then
          xs := xs.push (.fvar x)
          vs := vs.push (.bvar (p - 1 - q))
    if xs.isEmpty then return e
    (e.abstract xs).instantiateRev vs
  let mut r := close body bodyFvs (start + m)
  for k in [0:m] do
    let q := m - 1 - k
    let i := if analyze then kept[q]! else start + q
    let b := bs[i]!
    let t := if analyze then terms[i]! else termOf b
    let c := close t (if analyze then fvs[i]! else fvarsOf t) (start + q)
    r := match b.value?, c with
      | none, _ => .lam b.name c r b.bi
      -- the type and the value in one traversal
      | some _, .app type v => .letE b.name type v r b.nondep
      | some _, _ => unreachable!
    -- the inner block of a split telescope starts at this binder
    if let some T := T? then
      if q == boundary then
        r := mkApp2 (mkConst ``id [Level.zero]) (close T TFvs (start + boundary)) r
  if share then shareCommonWithoutChecks r else return r

end NumLeanAD.DataSynth
