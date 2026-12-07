/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean

/-!
# Projections of a tuple first: no shared component at an in-place update

A pullback that accumulates into one component of a tuple cotangent is emitted in evaluation
order, e.g. from `restrict.Prod.fst`'s `(dg dz dxy.1, dxy.2)`:

```
let a := dxy.1; let a' := a.set i (a[i] + dz); let b := dxy.2; (a', b)
```

While `dxy` is alive (its projection `dxy.2` comes after the update) the compiled `a` has two
references, so `set` copies the whole tensor: once per call or per step of a fold, a copy of a
cotangent per update (`gmm`: the `R^[k+1, d]` cotangent copied at every step of `compTerm`'s
pullback, the cause of the Jacobian's cost growing with `k`; `docs/performance/primals.md`,
2026-11-17, F3).

`hoistProjections` moves, in every straight-line `let` telescope, the projections `let b := s.i`
of a variable `s` that is used only through such projections to right after the binding of `s`
(after the parameters for a parameter), in their order. `s` then dies before any update of its
components, which are unshared. Pure lets reordered: the result is definitionally equal (the
programs' theorems are unchanged). Projections under a binder (a closure, a fold's body) are
hoisted within that binder's own telescope, never out of it.
-/

public section

namespace NumLeanAD.HoistProj

open Lean Meta

/-- The source of a projection chain value: `Prod.fst`, `Prod.snd`, `MProd.fst`, `MProd.snd` or a
primitive projection `·.i`, applied any number of times to a free variable `s`. -/
partial def projSource? (v : Expr) : Option FVarId :=
  go v false
where
  go (v : Expr) (under : Bool) : Option FVarId :=
    match v with
    | .fvar s => if under then some s else none
    | .proj _ _ e => go e true
    | .mdata _ e => go e under
    | _ =>
      if (v.isAppOfArity ``Prod.fst 3 || v.isAppOfArity ``Prod.snd 3 ||
          v.isAppOfArity ``MProd.fst 3 || v.isAppOfArity ``MProd.snd 3) then
        go v.appArg! true
      else none

/-- The number of occurrences of the free variable `x` in `e`. -/
def countFVar (x : FVarId) (e : Expr) : Nat :=
  go e
where
  go : Expr → Nat
    | .fvar y => if y == x then 1 else 0
    | .app f a => go f + go a
    | .lam _ t b _ => go t + go b
    | .forallE _ t b _ => go t + go b
    | .letE _ t v b _ => go t + go v + go b
    | .mdata _ e => go e
    | .proj _ _ e => go e
    | _ => 0

mutual

/-- `e` with the projections of every telescope in it hoisted (`hoistProjections`). -/
partial def hoist (e : Expr) : MetaM Expr := do
  match e with
  | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← hoistTele xs b)
  | .letE .. => hoistTele #[] e
  | .app f a => return .app (← hoist f) (← hoist a)
  | .mdata d b => return .mdata d (← hoist b)
  | .proj s i b => return .proj s i (← hoist b)
  | _ => return e

/-- The `let` telescope `b` under the parameters `ps` (free variables), its values and body hoisted,
its projection lets reordered. -/
partial def hoistTele (ps : Array Expr) (b : Expr) : MetaM Expr := do
  letTelescope b fun lets body => do
    -- the declarations, values hoisted recursively (closures, folds)
    let mut decls : Array (Expr × Name × Expr × Expr × Bool) := #[]
    for l in lets do
      let d ← l.fvarId!.getDecl
      decls := decls.push (l, d.userName, d.type, ← hoist ((d.value? (allowNondep := true)).getD l), d.isNondep)
    let body ← hoist body
    -- the sources used only by projection lets
    let srcOf : Array (Option FVarId) := decls.map fun (_, _, _, v, _) => projSource? v
    let total (x : FVarId) : Nat :=
      decls.foldl (fun n (_, _, t, v, _) => n + countFVar x t + countFVar x v) (countFVar x body)
    let projUses (x : FVarId) : Nat := srcOf.foldl (fun n s => if s == some x then n + 1 else n) 0
    let movable (x : FVarId) : Bool := projUses x > 0 && projUses x == total x
    -- the new order: each source followed at once by its projections (recursively)
    let isMoved (i : Nat) : Bool := match srcOf[i]! with
      | some s => movable s && (ps.any (·.fvarId! == s) || decls.any (·.1.fvarId! == s))
      | none => false
    let rec after (x : FVarId) (fuel : Nat) : Array Nat := Id.run do
      let mut out := #[]
      if fuel = 0 then return out
      for i in [0:decls.size] do
        if isMoved i && srcOf[i]! == some x then
          out := out.push i
          out := out ++ after decls[i]!.1.fvarId! (fuel - 1)
      return out
    let mut order : Array Nat := #[]
    for p in ps do order := order ++ after p.fvarId! decls.size
    for i in [0:decls.size] do
      unless isMoved i do
        order := order.push i
        order := order ++ after decls[i]!.1.fvarId! decls.size
    if order.size != decls.size then
      -- a projection of a source bound later than itself, or a cycle: keep the original order
      order := (List.range decls.size).toArray
    -- rebuild from the inside out
    let mut r := body
    for i in order.reverse do
      let (x, n, t, v, nd) := decls[i]!
      r := .letE n t v (r.abstract #[x]) nd
    return r

end

/-- `e` with the projections of a tuple used only through them moved to right after its binding,
in every `let` telescope of `e`. Definitionally equal to `e`. -/
def hoistProjections (e : Expr) : MetaM Expr := hoist e

end NumLeanAD.HoistProj
