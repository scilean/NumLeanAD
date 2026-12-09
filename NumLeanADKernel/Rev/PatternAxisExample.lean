/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Rev.PatternAxis
import NumLeanADKernel.Rev.PatternExample

/-!
# The axis patterns: examples

A launch over the pairs `(i, j)` whose inputs are read along one axis (`Rev/PatternAxis.lean`):

* `outer`: `x[i] * y[j] + x[i] * y[j]²`, a vector along each axis; reverse mode in both, each cotangent a sum over
  the other axis;
* `pdist`: the squared distance of the row `i` of `P` and the row `j` of `C`, rows of two entries.

Checked at `Float64` against finite differences and forward mode.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel
open NumLeanADKernel.PatternExample (data dotF maxDiff)

namespace NumLeanADKernel.PatternAxisExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R]

/-! ### A vector along each axis -/

/-- `v₀ u₀ + v₀ u₀²` of the slot of the first and of the second input. -/
def outerFn : ElemKernel .real := kernel% (v : real[1]) (u : real[1]) (nm : int) (m : int) [] =>
  return v[0] * u[0] + v[0] * u[0] * u[0]

/-- The item `(i, j)` reads `x[i]` and `y[j]`. -/
def outerK : PatternKernel :=
  .ofReal [.int, .int] []
    [AccessPattern.axisFst _ 1 (fun {_} => .param (.there .here)),
     AccessPattern.axisSnd _ 1 (fun {_} => .param .here) (fun {_} => .param (.there .here))] outerFn.body

/-- `x[i] y[j] + x[i] y[j]²` on the `n × m` pairs. -/
def outer (n m : Nat) (x : R^[n]) (y : R^[m]) : R^[n, m] :=
  outerK.run (((n * m : Nat) : Int), (m : Int), ()) () (↑x, ↑y, ()) (Fin n × Fin m) (Fin n × Fin m)

kernel_rev outer in x y
  (computes :=
    fun _ _ => AccessPattern.Lemmas.Computes.onIndex
      (AccessPattern.Lemmas.axisFst_computes 1 _ n m _ (fun _ => rfl)) (Fin n × Fin m) (Fin n) rfl
      (Nat.mul_one n).symm,
    fun _ _ => AccessPattern.Lemmas.Computes.onIndex
      (AccessPattern.Lemmas.axisSnd_computes 1 _ _ n m _ (fun _ => rfl) (fun _ => rfl)) (Fin n × Fin m) (Fin m) rfl
      (Nat.mul_one m).symm)

/--
info: def NumLeanADKernel.PatternAxisExample.outer.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] → (n m : ℕ) → R^[n] → R^[m] → R^[n, m] × (R^[n, m] → R^[n] × R^[m]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] n m x y =>
  (outer n m x y, fun w =>
    let A :=
      outerK.slotBufTape outer.revTape (↑(n * m), ↑m, ()) () (AnyBuf.ofTensor x, AnyBuf.ofTensor y, ()) w
        (Fin n × Fin m) (outerK.tapeK outer.revTape).toKernel ⋯;
    (outerK.gather (outerK.patAt 0) (outerK.off 0) (↑(n * m), ↑m, ()) () A 0
        (outerK.gatherT (outerK.patAt 0) (outerK.off 0)).toKernel ⋯,
      outerK.gather (outerK.patAt 1) (outerK.off 1) (↑(n * m), ↑m, ()) () A 0
        (outerK.gatherT (outerK.patAt 1) (outerK.off 1)).toKernel ⋯))
-/
#guard_msgs in
#print outer.revDeriv

-- `∂/∂x[i] = Σ_j w[i,j] (y[j] + y[j]²)`, `∂/∂y[j] = Σ_i w[i,j] x[i] (1 + 2 y[j])`, at `x = (1, 2)`,
-- `y = (1, 2, 3)` and `w = 1`
/-- info: ([20.000000,20.000000], [9.000000,15.000000,21.000000]) -/
#guard_msgs in
#eval (outer.revDeriv 2 3 (⊞[1.0, 2.0] : Float64^[2]) (⊞[1.0, 2.0, 3.0] : Float64^[3])).2 (⊞ _ => (1 : Float))

/-- info: (true, true) -/
#guard_msgs in
#eval
  let x := data 1 (Fin 5)
  let y := data 2 (Fin 7)
  let v := data 3 (Fin 5)
  let u := data 4 (Fin 7)
  let w := data 5 (Fin 5 × Fin 7)
  let g := (outer.revDeriv 5 7 x y).2 w
  let rhs := dotF v g.1 + dotF u g.2
  let h : Float := 1e-5
  let fd := (dotF (outer 5 7 (Tensor.ofFn fun i => x[i] + h * v[i]) (Tensor.ofFn fun i => y[i] + h * u[i])) w
    - dotF (outer 5 7 (Tensor.ofFn fun i => x[i] - h * v[i]) (Tensor.ofFn fun i => y[i] - h * u[i])) w) / (2 * h)
  (decide (Float.abs (fd - rhs) < 1e-8),
    decide (Float.abs (dotF (outer.fwdDeriv 5 7 x y v u).2 w - rhs) < 1e-12))

/-! ### Rows along each axis -/

/-- The squared distance of two points of the plane, the slots of the first and of the second input. -/
def pdistFn : ElemKernel .real := kernel% (a : real[2]) (b : real[2]) (nm : int) (m : int) [] =>
  return (a[0] - b[0]) * (a[0] - b[0]) + (a[1] - b[1]) * (a[1] - b[1])

/-- The item `(i, j)` reads the row `i` of the first input and the row `j` of the second. -/
def pdistK : PatternKernel :=
  .ofReal [.int, .int] []
    [AccessPattern.axisFst _ 2 (fun {_} => .param (.there .here)),
     AccessPattern.axisSnd _ 2 (fun {_} => .param .here) (fun {_} => .param (.there .here))] pdistFn.body

/-- `‖P[i, ·] − C[j, ·]‖²` for all pairs of a point and a centre. -/
def pdist (n m : Nat) (P : R^[n, 2]) (C : R^[m, 2]) : R^[n, m] :=
  pdistK.run (((n * m : Nat) : Int), (m : Int), ()) () (↑P, ↑C, ()) (Fin n × Fin m) (Fin n × Fin m)

kernel_rev pdist in P C
  (computes :=
    fun _ _ => AccessPattern.Lemmas.Computes.onIndex
      (AccessPattern.Lemmas.axisFst_computes 2 _ n m _ (fun _ => rfl)) (Fin n × Fin m) (Fin n × Fin 2) rfl rfl,
    fun _ _ => AccessPattern.Lemmas.Computes.onIndex
      (AccessPattern.Lemmas.axisSnd_computes 2 _ _ n m _ (fun _ => rfl) (fun _ => rfl)) (Fin n × Fin m)
      (Fin m × Fin 2) rfl rfl)

-- `∂/∂C[j, ·] = −2 Σ_i w[i, j] (P[i, ·] − C[j, ·])`: one point `(1, 2)`, centres `(0, 0)` and `(3, 1)`,
-- `w = (1, 10)`
/--
info: ([[-38.000000,24.000000]], [-2.000000,-4.000000]
[40.000000,-20.000000])
-/
#guard_msgs in
#eval
  let P : Float64^[1, 2] := ⊞ ic => (ic.2.val.toFloat + 1 : Float)
  let C : Float64^[2, 2] := ⊞ jc => if jc.1.val = 0 then (0 : Float) else (3 - 2 * jc.2.val.toFloat : Float)
  (pdist.revDeriv 1 2 P C).2 (⊞ ij => (10 : Float) ^ ij.2.val.toFloat)

/-- info: (true, true) -/
#guard_msgs in
#eval
  let P := data 1 (Fin 6 × Fin 2)
  let C := data 2 (Fin 4 × Fin 2)
  let v := data 3 (Fin 6 × Fin 2)
  let u := data 4 (Fin 4 × Fin 2)
  let w := data 5 (Fin 6 × Fin 4)
  let g := (pdist.revDeriv 6 4 P C).2 w
  let rhs := dotF v g.1 + dotF u g.2
  let h : Float := 1e-5
  let fd := (dotF (pdist 6 4 (Tensor.ofFn fun i => P[i] + h * v[i]) (Tensor.ofFn fun i => C[i] + h * u[i])) w
    - dotF (pdist 6 4 (Tensor.ofFn fun i => P[i] - h * v[i]) (Tensor.ofFn fun i => C[i] - h * u[i])) w) / (2 * h)
  (decide (Float.abs (fd - rhs) < 1e-8),
    decide (Float.abs (dotF (pdist.fwdDeriv 6 4 P C v u).2 w - rhs) < 1e-12))

end NumLeanADKernel.PatternAxisExample
