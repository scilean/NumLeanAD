/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD

/-!
# Differentiable references (`NumLeanAD/AD/Monad/Ref.lean`)

A program over the interface `MonadRefOf`, its derivative proved in the model (the store a function
in `StateT`), the derivative program run in `IO` on `Float` with a tangent reference beside each
value reference (`DiffRefs`).
-/

namespace NumLeanADTests.MonadRef

open NumLeanAD

/-- `y := a * x`, `a` read from reference 0, `y` written to reference 1. -/
def prog {α : Type} [Mul α] {m : Type → Type} [Monad m] [MonadRefOf (Fin 2) α m] (x : α) :
    m PUnit := do
  let a ← getRef (0 : Fin 2)
  setRef (1 : Fin 2) (a * x)

/-- Its tangent program, over references of `(value, tangent)`. -/
def progFwd {α : Type} [Mul α] [Add α] {m : Type → Type} [Monad m] [MonadRefOf (Fin 2) (α × α) m]
    (x dx : α) : m (PUnit × PUnit) := do
  let a ← getRef (0 : Fin 2)
  setRef (1 : Fin 2) (a.1 * x, a.1 * dx + x * a.2)
  pure (PUnit.unit, PUnit.unit)

/-- The tangent program is the derivative of the program in the model, at `ℝ`. -/
theorem prog_hasFwdFDerivM :
    HasFwdFDerivM ℝ (fun x : ℝ => (prog x : StateT (Fin 2 → ℝ) Id PUnit))
      (fun x dx => (progFwd x dx : StateT ((Fin 2 → ℝ) × (Fin 2 → ℝ)) Id (PUnit × PUnit))) := by
  have hg := getRef_rule (K := ℝ) (m := Id) (m' := Id) (α := ℝ) (X := ℝ) (0 : Fin 2)
  have hf := setRef_rule (K := ℝ) (m := Id) (m' := Id) (X := ℝ × ℝ) (1 : Fin 2)
    (f := fun xy : ℝ × ℝ => xy.2 * xy.1) (by data_synth)
  exact FwdFDerivMonad.bind_rule hg hf

/-- In `IO`: the value and tangent references, `a = 3`, `da = 1`, at `x = 2`, `dx = 0.5`. -/
def runFwd (x dx a da : Float) : IO (Float × Float) := do
  let refs : DiffRefs Float 2 :=
    { vals := #v[← IO.mkRef a, ← IO.mkRef 0], tans := #v[← IO.mkRef da, ← IO.mkRef 0] }
  let _ ← (progFwd x dx : ReaderT (DiffRefs Float 2) IO (PUnit × PUnit)).run refs
  return (← refs.vals[1].get, ← refs.tans[1].get)

-- `y = a x = 6`, `dy = a dx + x da = 1.5 + 2`
/-- info: (6.000000, 3.500000) -/
#guard_msgs in
#eval runFwd 2 0.5 3 1

/-! ### Reverse mode: cotangent references -/

/-- The reverse program: the forward pass on the value references, the pullback on the cotangent
references. The pullback of `setRef 1` reads the cotangent of reference 1 and resets it to `0`; the
pullback of `getRef 0` adds into the cotangent of reference 0. -/
def progRev {α : Type} [Mul α] [Add α] [Zero α] {m : Type → Type} [Monad m] [MonadRefOf (Fin 2) α m]
    (x : α) : m (Unit × (Unit → m α)) := do
  let a ← getRef (0 : Fin 2)
  setRef (1 : Fin 2) (a * x)
  pure (PUnit.unit, fun _ => do
    let dy ← getRef (1 : Fin 2)
    setRef (1 : Fin 2) 0
    let d ← getRef (0 : Fin 2)
    setRef (0 : Fin 2) (x * dy + d)
    pure (a * dy))

theorem prog_hasRevFDerivM :
    HasRevFDerivM ℝ (fun x : ℝ => (prog x : StateT (Fin 2 → ℝ) Id PUnit))
      (fun x => (progRev x : StateT (Fin 2 → ℝ) Id (Unit × (Unit → StateT (Fin 2 → ℝ) Id ℝ)))) := by
  have hg := getRef_rev_rule (K := ℝ) (m := Id) (m' := Id) (α := ℝ) (X := ℝ) (0 : Fin 2)
  have hf := setRef_rev_rule (K := ℝ) (m := Id) (m' := Id) (X := ℝ × ℝ) (1 : Fin 2)
    (f := fun xy : ℝ × ℝ => xy.2 * xy.1) (by data_synth)
  have h := RevFDerivMonad.bind_rule hg hf
  convert h using 2
  · rfl
  · apply StateT.ext
    intro s
    simp [progRev]

/-- In `IO`: the forward pass with the value references, the pullback with the cotangent
references (cotangent of reference 1 seeded with `1`). -/
def runRev (x a : Float) : IO (Float × Float × Float) := do
  let vals : Refs Float 2 := { vals := #v[← IO.mkRef a, ← IO.mkRef 0] }
  let cots : Refs Float 2 := { vals := #v[← IO.mkRef 0, ← IO.mkRef 1] }
  let (_, pb) ← (progRev x : ReaderT (Refs Float 2) IO _).run vals
  let dx ← (pb PUnit.unit).run cots
  return (dx, ← cots.vals[0].get, ← cots.vals[1].get)

-- `y = a x`: `dx = a = 3`, `da = x = 2`, the cotangent of `y` consumed
/-- info: (3.000000, 2.000000, 0.000000) -/
#guard_msgs in
#eval runRev 2 3

end NumLeanADTests.MonadRef
