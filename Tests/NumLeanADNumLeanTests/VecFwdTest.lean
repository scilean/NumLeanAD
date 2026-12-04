module

import NumLeanAD
meta import NumLeanAD
meta import NumLean

/-!
# Vectorized forward mode end to end at `Float64`

`f x = Σᵢ exp xᵢ · xᵢ · c` through a vectorized primitive (`autodiff (rules := vfwd)`) and the
`ofFn`/`getElem`/`exp` rules: the batched program at the identity batch (the Jacobian in one pass)
against the forward program run once per direction.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64 ROps TensorKernelOps LawfulTensorKernelOps)
open NumLeanAD
open scoped NumLean

/-- `c ⟪x, x⟫`, a vectorized primitive. -/
@[autodiff x (rules := fwd vfwd svfwd)]
def vq {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n : ℕ} (x : R^[n]) (c : R) : R := c * x.dot x

/-- `(exp x₀ · x₀, …) ` and `vq` of it: the program of the batch. -/
def vjac {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n m : ℕ} (c : R) (x : R^[n]) (dX : R^[n, m]) :
    R × R^[m] :=
  assuming [ToReal R] [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R] (_ : RCLike R := rclikeOfOps R) in
    vecFwdFDeriv R (Fin m) (fun x : R^[n] => vq (Tensor.ofFn fun i : Fin n => ROps.exp x[i] * x[i]) c) x dX
  rewrite_by simp -zeta only [vecFwdFDeriv_simproc]

/-- The same function in forward mode, one direction. -/
def fjac {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n : ℕ} (c : R) (x dx : R^[n]) : R × R :=
  assuming [ToReal R] [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R] (_ : RCLike R := rclikeOfOps R) in
    fwdFDeriv R (fun x : R^[n] => vq (Tensor.ofFn fun i : Fin n => ROps.exp x[i] * x[i]) c) x dx
  rewrite_by simp -zeta only [fwdFDeriv_simproc]

def x3 : Float64^[3] := ⊞[0.5, -1.0, 2.0]

/-- The identity batch: column `m` the basis vector `m`. -/
def eye3 : Float64^[3, 3] := Tensor.ofFn fun ij => if ij.1 = ij.2 then 1 else 0

/-- info: [8.154845,0.000000,1310.355601] -/
#guard_msgs in
#eval (vjac (2.0 : Float64) x3 eye3).2

/-- info: [8.154845,0.000000,1310.355601] -/
#guard_msgs in
#eval (Tensor.ofFn fun j : Fin 3 =>
  (fjac (2.0 : Float64) x3 (Tensor.ofFn fun i : Fin 3 => if i = j then 1 else 0)).2 : Float64^[3])

/-! ## Vectorized reverse mode: one forward pass, the pullback per cotangent -/

set_option linter.unusedVariables false in
/-- The pullback of a batch of cotangents of `x ↦ A *ᵥ x` (rows of the Jacobian, transposed). -/
def vrev {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n k m : ℕ} (A : R^[k, n]) (x : R^[n]) (dY : R^[k, m]) :
    R^[n, m] :=
  assuming [ToReal R] [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R] (_ : RCLike R := rclikeOfOps R) in
    (vecRevFDeriv R (Fin m) (fun x : R^[n] => A *ᵥ x) x).2 dY
  rewrite_by simp only [vecRevFDeriv_eq_revFDeriv, revFDeriv_simproc, ops_simp]

def A23 : Float64^[2, 3] := Tensor.ofFn fun ij => (3 * ij.1.val + ij.2.val + 1).toFloat
def eye2 : Float64^[2, 2] := Tensor.ofFn fun ij => if ij.1 = ij.2 then 1 else 0

/--
info: [1.000000,4.000000]
[2.000000,5.000000]
[3.000000,6.000000]
-/
#guard_msgs in
#eval vrev A23 x3 eye2

/-! ## A sparse batch at `Float64`: only the stored directions are computed -/

/-- `x ↦ x₀ x₁ + x₀` over a sparse batch of 3 directions (`data_synth%`: `vecFwdFDeriv` needs a
batch determined by its columns). -/
def sjac {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] (x : R × R) (dX : SparseBatch 3 R × SparseBatch 3 R) :
    R × SparseBatch 3 R :=
  assuming [ToReal R] [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R] (_ : RCLike R := rclikeOfOps R) in
    (data_synth% (HasVecFwdFDeriv R (SparseDir 3) (fun x : R × R => x.1 * x.2 + x.1))) x dX
  rewrite_by simp -zeta only [ops_simp]

-- `x = (2, 5)`: `d(x₀ x₁ + x₀) = (x₁ + 1) dx₀ + x₀ dx₁`; `dx₀` stored at directions 0, 2,
-- `dx₁` at direction 1: the batch has the three directions, `6`, `2`, `-6`
/-- info: (12.000000, [(0, 6.000000), (1, 2.000000), (2, -6.000000)]) -/
#guard_msgs in
#eval sjac ((2.0 : Float64), (5.0 : Float64)) ([(0, 1.0), (2, -1.0)], [(1, 1.0)])

/-- The `vjac` function over a sparse batch (`vq` through its `svfwd` rule). -/
def sjac3 {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n : ℕ} (c : R) (x : R^[n]) (dX : SparseBatch 3 (R^[n])) :
    R × SparseBatch 3 R :=
  assuming [ToReal R] [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R] (_ : RCLike R := rclikeOfOps R) in
    (data_synth% (HasVecFwdFDeriv R (SparseDir 3)
      (fun x : R^[n] => vq (Tensor.ofFn fun i : Fin n => ROps.exp x[i] * x[i]) c))) x dX
  rewrite_by simp -zeta only [ops_simp]

/-- The identity batch, sparse: direction `j` stores the basis vector `j`. -/
def eye3s : SparseBatch 3 (Float64^[3]) :=
  (List.finRange 3).map fun j => (j, Tensor.ofFn fun i => if i = j then 1 else 0)

-- the dense pass's columns `[8.154845, 0, 1310.355601]`, per stored direction
/-- info: [(0, 8.154845), (1, 0.000000), (2, 1310.355601)] -/
#guard_msgs in
#eval (sjac3 (2.0 : Float64) x3 eye3s).2
