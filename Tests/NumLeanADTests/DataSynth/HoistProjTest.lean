/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanAD.Meta.Tactic.DataSynth.HoistProj

/-!
# `hoistProjections`: the projections of a tuple first

The pass every `autodiff` program goes through (`Autodiff.addDefinition`): in each `let` telescope,
the projections (and projection chains) of a variable used only through them move to right after its
binding, so that the variable dies before an update of a component, which is then unshared at run
time (`docs/performance/primals.md`, 2026-11-17, F3). A variable also used whole keeps its order; under a
binder the telescope is the binder's own. The result is definitionally equal to the input.
-/

open Lean Meta NumLeanAD.HoistProj

/-- `hoistProjections` of the value of `n`, printed, and checked definitionally equal to it. -/
meta def showHoisted (n : Name) : MetaM Unit := do
  let v := (← getConstInfo n).value!
  let w ← hoistProjections v
  unless ← isDefEq v w do throwError "not definitionally equal"
  logInfo m!"{w}"

/-- The update of `dxy.1` before the sibling projection `dxy.2`, as `restrict.Prod.fst` emits it. -/
def updateFirst : Nat × (Nat × Nat) → Nat × (Nat × Nat) := fun dx =>
  let dxy := dx.2
  let a := dxy.1
  let a' := a + 1
  let b := dxy.2
  let c := dx.1
  (c, a', b)

/--
info: fun dx =>
  have dxy := dx.2;
  have a := dxy.1;
  have b := dxy.2;
  have c := dx.1;
  have a' := a + 1;
  (c, a', b)
-/
#guard_msgs in
#eval showHoisted ``updateFirst

/-- `p` is also used whole (`f p`): its projections keep their place. The same holds for a projection
inside a larger expression (`p.1 + 1`): only `let`s whose value is a projection (chain) count. -/
def usedWhole (f : Nat × Nat → Nat) : Nat × Nat → Nat × Nat := fun p =>
  let a := p.1
  let a' := a + f p
  let b := p.2
  (a', b)

/--
info: fun f p =>
  have a := p.1;
  have a' := a + f p;
  have b := p.2;
  (a', b)
-/
#guard_msgs in
#eval showHoisted ``usedWhole

/-- A projection chain `dx.1.2` moves with the other projections of `dx` (every use of `dx` is a
projection `let`, as the engine emits them). -/
def chain : (Nat × Nat) × Nat → Nat × Nat × Nat := fun dx =>
  let u₀ := dx.2
  let u := u₀ + 1
  let w := dx.1.2
  let v := dx.1.1
  (u, v, w)

/--
info: fun dx =>
  have u₀ := dx.2;
  have w := dx.1.2;
  have v := dx.1.1;
  have u := u₀ + 1;
  (u, v, w)
-/
#guard_msgs in
#eval showHoisted ``chain

/-- A fold's body: the accumulator's projections move within the body, not out of it. -/
def inFold (n : Nat) : Nat × Nat :=
  Nat.fold n (fun i _ acc =>
    let a := acc.1
    let x := a + i
    let y := acc.2
    (x, y)) (0, 0)

/--
info: fun n =>
  n.fold
    (fun i x acc =>
      have a := acc.1;
      have y := acc.2;
      have x := a + i;
      (x, y))
    (0, 0)
-/
#guard_msgs in
#eval showHoisted ``inFold
