/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Rev.PatternBroadcast
import NumLeanADKernel.Rev.PatternExample

/-!
# A scalar input next to a pattern input

`diffuse`: `a (uᵢ₋₁ - 2 uᵢ + uᵢ₊₁)` with the stencil input `u` and the scalar coefficient `a`, both
differentiated: `a` is an input `R^[1]` that every item reads (the broadcast pattern,
`Rev/PatternBroadcast.lean`). Its cotangent is the sum over the items, computed by launch B over its one entry.
`diffuseLoss` takes the coefficient as a scalar `a : R`: the engine composes the launch with `a ↦ ⊞ _ => a`.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel
open NumLeanADKernel.PatternExample

namespace NumLeanADKernel.PatternBroadcastExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] {n : Nat}

/-- `a₀ (u₀ - 2 u₁ + u₂)`: the three slot values of `u` and the one slot value of `a`. -/
def diffFn : ElemKernel .real := kernel% (u : real[3]) (a : real[1]) (n : int) [] =>
  return a[0] * (u[0] - 2.0 * u[1] + u[2])

/-- `a (uᵢ₋₁ - 2 uᵢ + uᵢ₊₁)`: `u` is read through the stencil on a line, the scalar `a` by every item. -/
def diffK : PatternKernel :=
  .ofReal [.int] [] [line3 [], AccessPattern.broadcast _ (fun {_} => .param .here)] diffFn.body

/-- The forward launch: the coefficient is a tensor with one entry. -/
def diffuse (u : R^[n]) (a : R^[1]) : R^[n] := diffK.run ((n : Int), ()) () (↑u, ↑a, ()) (Fin n) (Fin n)

kernel_rev diffuse in u a
  (computes := fun _ _ => line3_computes [] n _ rfl,
    fun _ _ => AccessPattern.Lemmas.broadcast_computes_toFin _ (Fin n) _ (fun _ => rfl))

/--
info: NumLeanADKernel.PatternBroadcastExample.diffuse.arg_ua.HasRevFDeriv_uncurried {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] :
  HasRevFDeriv R (fun p => diffuse p.1 p.2) fun p => diffuse.revDeriv p.1 p.2
-/
#guard_msgs in
#check diffuse.arg_ua.HasRevFDeriv_uncurried

-- the pullback in the scalar is `∑ᵢ wᵢ (uᵢ₋₁ - 2 uᵢ + uᵢ₊₁)`: at `u = (1, 4, 9, 16)`, `a = 2`, `w = 1`:
-- `(-2 + 4) + (1 - 8 + 9) + (4 - 18 + 16) + (9 - 32) = -17`
/-- info: [-17.000000] -/
#guard_msgs in
#eval ((diffuse.revDeriv (⊞ i => ((i.val.toFloat + 1) * (i.val.toFloat + 1) : Float) : Float64^[4])
  (⊞ _ => (2 : Float))).2 (⊞ _ => (1 : Float))).2

-- against central finite differences in both inputs at once, and the dot-product test against the tangent
/-- info: (true, true) -/
#guard_msgs in
#eval
  let u := data 3 (Fin 31)
  let a : Float64^[1] := ⊞ _ => (0.7 : Float)
  let du := data 7 (Fin 31)
  let da : Float64^[1] := ⊞ _ => (-0.3 : Float)
  let w := data 13 (Fin 31)
  let h : Float64 := 1e-4
  let (gu, ga) := (diffuse.revDeriv u a).2 w
  let fd := (dotF (diffuse (Tensor.ofFn fun i => u[i] + h * du[i]) (Tensor.ofFn fun i => a[i] + h * da[i])) w
    - dotF (diffuse (Tensor.ofFn fun i => u[i] - h * du[i]) (Tensor.ofFn fun i => a[i] - h * da[i])) w) / (2 * h)
  let rhs := dotF du gu + dotF da ga
  (decide (Float.abs (fd - rhs) < 1e-9), decide (Float.abs (dotF (diffuse.fwdDeriv u a du da).2 w - rhs) < 1e-12))

/-- `⟪a Δu, y⟫` with the coefficient a scalar. -/
def diffuseLoss (y : R^[n]) (a : R) (u : R^[n]) : R := (diffuse u (⊞ _ => a)).dot y

autodiff diffuseLoss in a u (rules := rev)

-- the value, and the gradient in the scalar and in `u` through the engine: at `u = (1, 4, 9, 16)`, `a = 2`, `y = 1`
/-- info: (-34.000000, (-17.000000, [-2.000000,0.000000,0.000000,-2.000000])) -/
#guard_msgs in
#eval
  let r := diffuseLoss.revDeriv (⊞ _ => (1 : Float) : Float64^[4]) 2
    (⊞ i => ((i.val.toFloat + 1) * (i.val.toFloat + 1) : Float) : Float64^[4])
  (r.1, r.2 1)

end NumLeanADKernel.PatternBroadcastExample
