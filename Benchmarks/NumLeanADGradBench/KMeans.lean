/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common
public import NumLeanADGradBench.Kernel

@[expose] public section

/-!
# GradBench `kmeans`: the clustering cost and the Newton direction

`cost(P, C) = Σ_i min_j ‖P_i − C_j‖²` (`evals/kmeans/README.md`, `cpp/gradbench/evals/kmeans.hpp`).
Following `Tensor.maxEntry`'s convention the centroids are `R^[k+1, d]`, so the minimum starts at
centroid `0` and folds `ROps.min` over the rest (the reference starts at `+∞`).

`dir = J H⁻¹` with `J = ∇_C cost` and `H` the diagonal of the Hessian (`evals/kmeans/README.md`;
the reference tool `tools/manual/kmeans.cpp` writes it as `C_j − mean of the cluster of j`). The
derivative of `min` at a tie has no honest rule, so, as the reference does, the closest
centroid of every point is selected first on the primal values (`argminOf`, data), and the cost with
that assignment fixed, `Σ_i ‖P_i − C_{a i}‖²`, is differentiated (`assignedCost`, through the
`sqDist` rule); `J` is its synthesized gradient. `H` is `2 · (size of the cluster of j)` in every
coordinate of `C_j`: the second derivative of `‖P_i − C_j‖²` in `C_j`, written by hand from the
cluster sizes as the reference does (`cluster_sizes`), not synthesized.

`cost` and the assignment of `dir` are `O(n k d)`, the rest `O(n d)`: the distances are kernel launches
(`Tensor.ofFnK`: `minDists`, the minimum over the centroids a loop of the kernel; `sqDists`, the matrix of
all distances). The definitions are generic in the scalar; `@[jit_precompile Float64]` compiles their
kernels with the module for the tool.
-/

namespace NumLeanADGradBench.KMeans

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

-- the coordinate loop of `sqDist` in tape form: one stack of `d` scalars per call, no closure per
-- coordinate (`docs/performance/gradbench.md`)
attribute [local data_synth 1200] forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule

/-- `‖P_i − C_j‖²`, a sum over the coordinates (no temporary `P_i − C_j`: it is evaluated
`n (k + 1)` times by `cost` and `dir`). To be `dist2 P[i, :]& C[j, :]&` once NumLean has a
squared-distance kernel over views (a NumLean gap). -/
@[autodiff centroids]
def sqDist {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (i : Fin n)
    (j : Fin (k + 1)) : R :=
  sum d fun l =>
    let r := points[i, l] - centroids[j, l]
    r ^ 2

/-- `sqDist` as its `sum`, for `compile_ofFn`: it applies the `@[kernel_rewrite]` equations before it
inlines the body's definitions, so the `sum` inside `sqDist` is reached through this one. -/
@[kernel_rewrite] theorem sqDist_eq_sum {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d])
    (i : Fin n) (j : Fin (k + 1)) :
    sqDist points centroids i j = sum d fun l => let r := points[i, l] - centroids[j, l]; r ^ 2 :=
  rfl

/-- The distance of every point to its closest centroid, `min_j ‖P_i − C_j‖²`: one launch over the
points, the minimum over the centroids a loop of the kernel. -/
@[jit_precompile Float64]
def minDists {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R^[n] :=
  Tensor.ofFnK fun i =>
    -- the folds as `let` values: `compile_ofFn` takes a fold as a statement, not as an operand
    let m₀ := sqDist points centroids i 0
    Fin.foldl k (fun m j => let dj := sqDist points centroids i j.succ; ROps.min m dj) m₀

/-- The distances of every point to every centroid: one launch over `Fin n × Fin (k + 1)`. -/
@[jit_precompile Float64]
def sqDists {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R^[n, k + 1] :=
  Tensor.ofFnK fun ij => sqDist points centroids ij.1 ij.2

/-- GradBench `kmeans/cost`: `Σ_i min_j ‖P_i − C_j‖²`. -/
def cost {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R :=
  let m := minDists points centroids
  sum n fun i => m[i]

/-- The closest centroid by the distances `dist` (the first at a tie): data. -/
@[inline] def argminOf {k : Nat} (dist : Fin (k + 1) → R) : Fin (k + 1) := Id.run do
  let mut best : Fin (k + 1) := 0
  let mut m := dist 0
  for_all_fast h : j in 0...k do
    let j' := (finOfMem j h).succ
    let dj := dist j'
    if dj < m then
      m := dj
      best := j'
  return best

/-- The cost with the assignment `a` fixed: `Σ_i ‖P_i − C_{a i}‖²`, differentiable (no `min`). -/
@[autodiff centroids (rules := rev)]
def assignedCost {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d])
    (a : Fin n → Fin (k + 1)) : R :=
  sum n fun i => sqDist points centroids i (a i)

/-- `J = ∇_C Σ_i ‖P_i − C_{a i}‖²`. -/
def gradient {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d])
    (a : Fin n → Fin (k + 1)) : R^[k + 1, d] :=
  ∇! (C := centroids), assignedCost points C a

/-- `J H⁻¹` at the assignment `am` (evaluated once per point): the gradient of the cost with the
assignment fixed over the Hessian's diagonal `2 · cluster size`. -/
def dirOf {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (am : Fin n → Fin (k + 1)) :
    R^[k + 1, d] :=
  -- the assignment evaluated once, not once per use
  let assigned := Vector.ofFn am
  let a : Fin n → Fin (k + 1) := fun i => assigned[i]
  let J := gradient points centroids a
  let sizes : R^[k + 1] := Tensor.ofFn fun j => sum n fun i => if a i = j then 1 else 0
  Tensor.ofFn fun jl => J[jl] / (2 * sizes[jl.1])

/-- GradBench `kmeans/dir`: `J H⁻¹`, the gradient of the cost at the primal's assignment over the
Hessian's diagonal `2 · cluster size` (the module docstring). The assignment is the closest centroid
of every point (the first at a tie) on the matrix of all distances, one launch. -/
def dir {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R^[k + 1, d] :=
  let D := sqDists points centroids
  dirOf points centroids fun i => argminOf fun j => D[i, j]

end NumLeanADGradBench.KMeans
