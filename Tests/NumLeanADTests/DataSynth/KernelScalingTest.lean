/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Bench.Harness

/-!
# The kernel's cost of the engine's proofs grows linearly

A proof of the engine is checked by the kernel in time linear in the number of nodes only if every
comparison the kernel makes is between terms that are syntactically equal after its top-level beta
and zeta, and no telescope's type has to be rebuilt per binding (`Rev.lean`'s invariant,
`Close.lean`'s split telescopes). Nothing fails when the invariant is broken: the proof still
checks, more slowly, and the three breaches found on 2026-11-10 (`docs/performance/engine.md`) had
cost a factor of 5 to 30 at 512 nodes unnoticed. These tests make a breach an error. They count
the kernel's heartbeats (small allocations), which are the same on every run and machine, so they
do not depend on the load.

* The total at `2n` nodes is at most `2.15` times the total at `n` (a term `a·n²` passes only
  while `a·n` is under a seventh of the cost per node).
* Every equation and every kernel-only datum of the proof's telescopes, checked on its own, costs
  the same at depth 24 and at depth 96, the last equation of a telescope apart (the root's, linear
  in `n`). The rules' instances (`h`, `F'`) are not checked one by one: each pays the first use of
  its type class instances again, which takes most of the time and says nothing about a junction.

Left superlinear, with a looser bound: a body under a binder (`sum chain`), whose root equation
has a term of about `14·n²` in the size of the body.

The last test is about the width of the context, not the depth of the proof: a telescope whose
bindings all stay live has a context of `k + 1` entries at level `k`, and an entry is reached
through the context's bracketing (`Rev.Layout`). Synthesis and check together at 32 bindings are
under 3.5 times those at 16 (2.8 when written; the right-nested context of 2026-11-10 gave 8.3,
and 64 bindings did not fit the default heartbeats).
-/

open Lean Meta NumLeanADTests NumLeanADTests.Bench

meta section

/-- The proof of the engine for the family `name` at `n` and the relation `rel`. -/
def proofOf (name : String) (n : Nat) (rel : Name) : MetaM Expr := do
  let some fam := families.find? (·.name == name) | throwError "no family {name}"
  let goal ← mkPre rel (mkConst ``Real) (← fam.gen n)
  let r ← if rel == ``NumLeanAD.HasFwdFDeriv then NumLeanAD.DataSynth.synthFwd goal
    else NumLeanAD.DataSynth.synthRev goal
  return r.proof

/-- Heartbeats of the kernel's check of the closed term `e`. -/
def kernelHeartbeats (e : Expr) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  match Kernel.check (← getEnv) {} e with
  | .ok _ => pure ()
  | .error _ => throwError "kernel check failed"
  return (← IO.getNumHeartbeats) - h0

/-- Per let binding of the telescope `e` that is no rule instance (`h`, `F'`), through the inner
block `@id T …` of a split telescope and into the two telescopes of the `revTransport`/
`fwdTransport` root: its name, the heartbeats of the kernel's check of its value and of the
comparison of the value's type with the declared one, and whether it is the last binding of its
telescope. Each binding is checked by a fresh type checker: the numbers are compared across
depths, never added. -/
partial def bindingCosts (e : Expr) (acc : Array (Name × Nat × Bool) := #[]) :
    MetaM (Array (Name × Nat × Bool)) :=
  lambdaLetTelescope e fun ys body => do
    let env ← getEnv
    let lctx ← getLCtx
    let mut acc := acc
    let inner? := if body.isAppOfArity ``id 2 then some body.appArg! else none
    let mut k := 0
    for y in ys do
      k := k + 1
      let d ← y.fvarId!.getDecl
      if d.userName == `h || d.userName == `F' then continue
      if let some v := d.value? (allowNondep := true) then
        let h0 ← IO.getNumHeartbeats
        let ty ← match Kernel.check env lctx v with
          | .ok t => pure t
          | .error _ => throwError "kernel check failed at {d.userName}"
        match Kernel.isDefEq env lctx ty d.type with
          | .ok true => pure ()
          | _ => throwError "the kernel does not identify the type of {d.userName} with its value's"
        acc := acc.push (d.userName, (← IO.getNumHeartbeats) - h0, k == ys.size && inner?.isNone)
    if let some inner := inner? then return ← bindingCosts inner acc
    if body.isAppOfArity ``NumLeanAD.DataSynth.revTransport 11
        || body.isAppOfArity ``NumLeanAD.DataSynth.fwdTransport 13 then
      let args := body.getAppArgs
      acc ← bindingCosts args[args.size - 2]! acc
      acc ← bindingCosts args[args.size - 1]! acc
    return acc

/-- The dearest binding that is not the last of its telescope. -/
def dearest (cs : Array (Name × Nat × Bool)) : Name × Nat :=
  cs.foldl (init := (.anonymous, 0)) fun (m, c) (n, h, last) =>
    if !last && h > c then (n, h) else (m, c)

/-- The families whose proofs are linear. -/
def narrow : List String :=
  ["let chain", "diamond", "repeated squaring", "composition chain", "let chain const",
    "diamond const", "repeated squaring const", "zero chain"]

-- the total doubles with the size; `sum chain` with its looser bound
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
#eval show MetaM Unit from do
  for rel in [``NumLeanAD.HasFwdFDeriv, ``NumLeanAD.HasRevFDeriv] do
    for (name, bound) in narrow.map (·, 215) ++ [("sum chain", 230)] do
      let h₁ ← kernelHeartbeats (← proofOf name 64 rel)
      let h₂ ← kernelHeartbeats (← proofOf name 128 rel)
      unless 100 * h₂ ≤ bound * h₁ do
        throwError "{name}, {rel}: the kernel's check costs {h₁} heartbeats at 64 and {h₂} at 128"

-- no equation costs more at depth 96 than at depth 24 (5 % for the size of the indices)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
#eval show MetaM Unit from do
  for name in ["let chain", "diamond", "repeated squaring", "composition chain"] do
    let rel := ``NumLeanAD.HasRevFDeriv
    let (_, c₁) := dearest (← bindingCosts (← proofOf name 24 rel))
    let (b, c₂) := dearest (← bindingCosts (← proofOf name 96 rel))
    unless 100 * c₂ ≤ 105 * c₁ do
      throwError "{name}, {rel}: the dearest binding costs {c₁} heartbeats at depth 24, {c₂} \
        (`{b}`) at depth 96"

/-- `fun x => let y₁ := x * x; let yᵢ := yᵢ₋₁ * x; …; y₁ + (y₂ + … + yₙ)`: every binding is live
to the end. -/
def allLive (n : Nat) : MetaM Expr := do
  let r := mkConst ``Real
  let mul ← mkAppOptM ``HMul.hMul #[r, r, r, none]
  let add ← mkAppOptM ``HAdd.hAdd #[r, r, r, none]
  -- under `x` and `k` lets: `x = #k`, `y_k = #0`
  let vals := (Array.range n).map fun k =>
    if k == 0 then mkApp2 mul (.bvar 0) (.bvar 0) else mkApp2 mul (.bvar 0) (.bvar k)
  let mut e : Expr := .bvar 0
  for i in [1:n] do
    e := mkApp2 add (.bvar i) e
  for k in [0:n] do
    let i := n - 1 - k
    e := .letE (Name.mkSimple s!"y{i + 1}") r vals[i]! e false
  return .lam `x r e .default

-- a wide context: the cost of a level grows with the logarithm of the live variables
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
#eval show MetaM Unit from do
  let cost (n : Nat) : MetaM Nat := do
    let goal ← mkPre ``NumLeanAD.HasRevFDeriv (mkConst ``Real) (← allLive n)
    let h0 ← IO.getNumHeartbeats
    let r ← NumLeanAD.DataSynth.synthRev goal
    match Kernel.check (← getEnv) {} r.proof with
    | .ok _ => pure ()
    | .error _ => throwError "kernel check failed"
    return (← IO.getNumHeartbeats) - h0
  let (c₁, c₂) := (← cost 16, ← cost 32)
  unless 10 * c₂ ≤ 35 * c₁ do
    throwError "all live: synthesis and check cost {c₁} heartbeats at 16 bindings, {c₂} at 32"
