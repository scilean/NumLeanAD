/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Rev.PatternTapeExample
import NumLeanADKernel.Rev.PatternBroadcast

/-!
# End to end: a step of nonlinear diffusion on a grid, in the state and in a parameter

`u ↦ u + 0.1 κ ∑ₙ (1 + ((u + uₙ) / 2)²) (uₙ - u)` over the four neighbours `n` of every point of a matrix
`R^[ny, nx]` (zero beyond the boundary): a five-point stencil with a nonlinear conductivity on every face, and a
scalar parameter `κ`.

* **The kernel** (`stepK`): the state is read through the five-point pattern, the parameter through the broadcast
  pattern (an input `R^[1]` that every item reads, `Rev/PatternBroadcast.lean`). The local function is a chain of
  `let`s: `kernel_rev` takes launch A by the tape (`step.revTape`).
* **The parameter as a scalar** (`stepS`, `κ : R`): the function calls the launch with `↑(⊞ _ => κ)`; `autodiff`
  composes the rule of the launch with the broadcast (its pullback is the entry of the cotangent of the `R^[1]`,
  the sum over the items that launch B computes). **Several outputs as a tuple** are the same: a function that
  splits the interleaved outputs (`(⊞ i => Y[(i, 0)], ⊞ i => Y[(i, 1)])`), differentiated by the engine
  (`grad1T` below).
* **The checks at `Float64`**: reverse against forward (the dot-product test) in both the state and the parameter,
  against central finite differences, two steps through the engine, the three adjoints of `kernel_rev` against
  each other, and the tuple outputs against the interleaved ones.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel
open NumLeanADKernel.PatternExample

namespace NumLeanADKernel.PatternDiffusionExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] {n : Nat}

/-- The local function: the five slot values `v` (the point, then the rows above and below, the columns left and
right) and the parameter `a[0]`. -/
def stepFn : ElemKernel .real := kernel% (v : real[5]) (a : real[1]) (ny nx : int) [] =>
  let c := v[0]
  let sN := c + v[1]
  let sS := c + v[2]
  let sW := c + v[3]
  let sE := c + v[4]
  let fl := (1.0 + 0.25 * sN * sN) * (v[1] - c) + (1.0 + 0.25 * sS * sS) * (v[2] - c)
    + (1.0 + 0.25 * sW * sW) * (v[3] - c) + (1.0 + 0.25 * sE * sE) * (v[4] - c)
  return c + 0.1 * a[0] * fl

/-- The number of items, `ny * nx`, for the broadcast pattern. -/
def itemsE : IntExpr { params := [.int, .int], bufs := [] } := fun {_} => .ibin .mul (.param .here) (.param (.there .here))

/-- The kernel: the five-point pattern for the state, the broadcast pattern for the parameter. -/
def stepK : PatternKernel := .ofReal [.int, .int] [] [star5Pat, AccessPattern.broadcast _ itemsE] stepFn.body

/-- One step, the parameter an `R^[1]`. -/
def step (ny nx : Nat) (u : R^[ny, nx]) (κ : R^[1]) : R^[ny, nx] :=
  stepK.run ((ny : Int), (nx : Int), ()) () (↑u, ↑κ, ()) (Fin ny × Fin nx) (Fin ny × Fin nx)

/-- The broadcast pattern of `stepK` computes the broadcast relation of the `ny * nx` items. -/
theorem items_computes {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (ny nx : Nat)
    (i : Nat) (od : List Nat) :
    (AccessPattern.broadcast _ itemsE).Computes (R := R) ((Rel.broadcast (ny * nx)).onIndex (Fin ny × Fin nx) (Fin 1) rfl rfl)
      (fun i : Fin ny × Fin nx => (IndexType.toFin i).val) (fun j : Fin 1 => (IndexType.toFin j).val)
      { params := ((ny : Int), (nx : Int), ()), bufs := (), gid := i, odims := od } :=
  AccessPattern.Lemmas.broadcast_computes_toFin _ (Fin ny × Fin nx) _ fun _ => by
    show (ny : Int) * (nx : Int) = ((ny * nx : Nat) : Int)
    push_cast
    rfl

kernel_rev step in u κ (computes := fun i od => star5_computes ny nx i od, fun i od => items_computes ny nx i od)

/--
info: def NumLeanADKernel.PatternDiffusionExample.step.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] → (ny nx : ℕ) → R^[ny, nx] → R^[1] → R^[ny, nx] × (R^[ny, nx] → R^[ny, nx] × R^[1]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] ny nx u κ =>
  (step ny nx u κ, fun w =>
    let A :=
      stepK.slotBufTape step.revTape (↑ny, ↑nx, ()) () (AnyBuf.ofTensor u, AnyBuf.ofTensor κ, ()) w (Fin ny × Fin nx)
        (stepK.tapeK step.revTape).toKernel ⋯;
    (stepK.gather (stepK.patAt 0) (stepK.off 0) (↑ny, ↑nx, ()) () A 0
        (stepK.gatherT (stepK.patAt 0) (stepK.off 0)).toKernel ⋯,
      stepK.gather (stepK.patAt 1) (stepK.off 1) (↑ny, ↑nx, ()) () A 0
        (stepK.gatherT (stepK.patAt 1) (stepK.off 1)).toKernel ⋯))
-/
#guard_msgs in
#print step.revDeriv

/-- One step, the parameter a scalar. -/
def stepS (ny nx : Nat) (u : R^[ny, nx]) (κ : R) : R^[ny, nx] := step ny nx u (⊞ _ => κ)

autodiff stepS in u κ (rules := rev)
autodiff stepS in u κ (rules := fwd)

/-- Two steps and a loss: `⟪step (step u κ) κ, y⟫`. -/
def twoSteps (ny nx : Nat) (y u : R^[ny, nx]) (κ : R) : R := (stepS ny nx (stepS ny nx u κ) κ).dot y

autodiff twoSteps in u κ (rules := rev)

/-- The test data on a grid `9 x 7`. -/
def u0 : Float64^[9, 7] := ⊞ (i : Fin 9) (j : Fin 7) => (Float.sin (i.val.toFloat * 0.7) + 0.3 * j.val.toFloat : Float)

-- reverse against forward in the state and the parameter at once (the dot-product test), and against central
-- finite differences
/-- info: (true, true) -/
#guard_msgs in
#eval
  let κ : Float64 := 0.8
  let du := data 7 (Fin 9 × Fin 7)
  let dκ : Float64 := -0.4
  let w := data 13 (Fin 9 × Fin 7)
  let (gu, gκ) := (stepS.revDeriv 9 7 u0 κ).2 w
  let rhs := dotF du gu + dκ * gκ
  let lhs := dotF (stepS.fwdDeriv 9 7 u0 κ (du, dκ)).2 w
  let h : Float64 := 1e-5
  let fd := (dotF (stepS 9 7 (Tensor.ofFn fun i => u0[i] + h * du[i]) (κ + h * dκ)) w
    - dotF (stepS 9 7 (Tensor.ofFn fun i => u0[i] - h * du[i]) (κ - h * dκ)) w) / (2 * h)
  (decide (Float.abs (lhs - rhs) < 1e-11), decide (Float.abs (fd - rhs) < 1e-7))

-- the cotangent of the parameter is the sum over the items: against the tensor `R^[1]` form of the launch
/-- info: true -/
#guard_msgs in
#eval
  let w := data 13 (Fin 9 × Fin 7)
  let gS := ((stepS.revDeriv 9 7 u0 0.8).2 w).2
  let gT := ((step.revDeriv 9 7 u0 (⊞ _ => (0.8 : Float))).2 w).2
  decide (Float.abs (gS - gT[(0 : Fin 1)]) < 1e-13)

-- two steps through the engine: the gradient in the state and the parameter against finite differences
/-- info: true -/
#guard_msgs in
#eval
  let y := data 17 (Fin 9 × Fin 7)
  let du := data 19 (Fin 9 × Fin 7)
  let dκ : Float64 := 0.6
  let κ : Float64 := 0.8
  let (gu, gκ) := (twoSteps.revDeriv 9 7 y u0 κ).2 1
  let h : Float64 := 1e-5
  let fd := (twoSteps 9 7 y (Tensor.ofFn fun i => u0[i] + h * du[i]) (κ + h * dκ)
    - twoSteps 9 7 y (Tensor.ofFn fun i => u0[i] - h * du[i]) (κ - h * dκ)) / (2 * h)
  decide (Float.abs (fd - (dotF du gu + dκ * gκ)) < 1e-6)

/-! ### The three adjoints of `kernel_rev` on the same step -/

/-- The step, launch A by forward runs per slot. -/
def stepSl (ny nx : Nat) (u : R^[ny, nx]) (κ : R^[1]) : R^[ny, nx] :=
  stepK.run ((ny : Int), (nx : Int), ()) () (↑u, ↑κ, ()) (Fin ny × Fin nx) (Fin ny × Fin nx)

/-- The step, one launch per input. -/
def stepOne (ny nx : Nat) (u : R^[ny, nx]) (κ : R^[1]) : R^[ny, nx] :=
  stepK.run ((ny : Int), (nx : Int), ()) () (↑u, ↑κ, ()) (Fin ny × Fin nx) (Fin ny × Fin nx)

kernel_rev stepSl in u κ (computes := fun i od => star5_computes ny nx i od, fun i od => items_computes ny nx i od)
  (adjoint := slots)
kernel_rev stepOne in u κ (computes := fun i od => star5_computes ny nx i od, fun i od => items_computes ny nx i od)
  (adjoint := one)

/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let κ : Float64^[1] := ⊞ _ => (0.8 : Float)
  let w := data 13 (Fin 9 × Fin 7)
  let (gT, kT) := (step.revDeriv 9 7 u0 κ).2 w
  let (gS, kS) := (stepSl.revDeriv 9 7 u0 κ).2 w
  let (gO, kO) := (stepOne.revDeriv 9 7 u0 κ).2 w
  (decide (maxDiff gT gS < 1e-12), decide (maxDiff gT gO < 1e-12), decide (maxDiff kT kS < 1e-11),
    decide (maxDiff kT kO < 1e-11))

/-! ### Several outputs as a tuple -/

/-- The two outputs of `grad1` as a pair of tensors. -/
def grad1T (x : R^[n]) : R^[n] × R^[n] :=
  let Y := grad1 x
  (⊞ i => Y[(i, (0 : Fin 2))], ⊞ i => Y[(i, (1 : Fin 2))])

autodiff grad1T in x (rules := rev)

-- the pullback of the pair is the pullback of the interleaved outputs
/-- info: true -/
#guard_msgs in
#eval
  let x := data 3 (Fin 29)
  let w1 := data 7 (Fin 29)
  let w2 := data 9 (Fin 29)
  let W : Float64^[29, 2] := ⊞ (i : Fin 29) (q : Fin 2) => if q.val = 0 then w1[i] else w2[i]
  decide (maxDiff ((grad1T.revDeriv x).2 (w1, w2)) ((grad1.revDeriv x).2 W) < 1e-15)

end NumLeanADKernel.PatternDiffusionExample
