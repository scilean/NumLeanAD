/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `kmeans`: the clustering cost and the Newton direction

`cost(P, C) = Σ_i min_j ‖P_i − C_j‖²` (`evals/kmeans/README.md`, `cpp/gradbench/evals/kmeans.hpp`).
Following `Tensor.maxEntry`'s convention the centroids are `R^[k+1, d]`, so the minimum starts at
centroid `0` and folds `ROps.min` over the rest (the reference starts at `+∞`).

`dir = J H⁻¹` with `J = ∇_C cost` and `H` the diagonal of the Hessian (`evals/kmeans/README.md`;
the reference tool `tools/manual/kmeans.cpp` writes it as `C_j − mean of the cluster of j`). The
derivative of `min` at a tie has no honest rule, so, as the reference does, the closest
centroid of every point is selected first on the primal values (`argmin`, data), and the cost with
that assignment fixed, `Σ_i ‖P_i − C_{a i}‖²`, is differentiated (`assignedCost`, through the
`sqDist` rule); `J` is its synthesized gradient. `H` is `2 · (size of the cluster of j)` in every
coordinate of `C_j`: the second derivative of `‖P_i − C_j‖²` in `C_j`, written by hand from the
cluster sizes as the reference does (`cluster_sizes`), not synthesized.
-/

namespace NumLeanADGradBench.KMeans

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

-- the coordinate loop of `sqDist` in tape form: one stack of `d` scalars per call, no closure per
-- coordinate (`docs/performance/gradbench.md`)
attribute [local data_synth 1200] forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule

/-- `‖P_i − C_j‖²`, a sum over the coordinates (no temporary `P_i − C_j`: it is evaluated
`n (k + 1)` times by `argmin` and `cost`). To be `dist2 P[i, :]& C[j, :]&` once NumLean has a
squared-distance kernel over views (a NumLean gap). -/
@[autodiff centroids]
def sqDist {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (i : Fin n)
    (j : Fin (k + 1)) : R :=
  sum d fun l =>
    let r := points[i, l] - centroids[j, l]
    r * r

/-- GradBench `kmeans/cost`: `Σ_i min_j ‖P_i − C_j‖²`. -/
def cost {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R :=
  sum n fun i => Id.run do
    let mut m := sqDist points centroids i 0
    for_all_fast h : j in 0...k do
      m := ROps.min m (sqDist points centroids i (finOfMem j h).succ)
    return m

/-- The closest centroid of point `i` (the first at a tie), on the primal distances: data. -/
def argmin {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (i : Fin n) :
    Fin (k + 1) := Id.run do
  let mut best : Fin (k + 1) := 0
  let mut m := sqDist points centroids i 0
  for_all_fast h : j in 0...k do
    let j' := (finOfMem j h).succ
    let dj := sqDist points centroids i j'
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

-- The synthesized program: the loop over the points calls `sqDist.revDerivUpdate` once per point
-- (the centroids are the loop's variable, so the one-argument `simple` rule applies and the
-- pullback writes row `a i` of the accumulator in place: no zero `R^[k+1, d]` per point, E17).
/--
info: @[irreducible] def NumLeanADGradBench.KMeans.assignedCost.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n d k : ℕ} → R^[n, d] → R^[k + 1, d] → (Fin n → Fin (k + 1)) → R × (R → R^[k + 1, d]) :=
fun {R Rs} [RealModelOps R Rs] {n d k} points centroids a =>
  let x :=
    forAllInAcc (0...n) (0, fun da dx => (da, dx)) fun adf i h =>
      let a_1 := adf.1;
      let df := adf.2;
      let x := sqDist.revDerivUpdate points centroids (finOfMem i h) (a (finOfMem i h));
      let w := x.1;
      let dF := x.2;
      let y₁ := a_1 + w;
      (y₁, fun da dx =>
        have dx₂ := da;
        have dx₁ := dF da dx;
        have x := df dx₂ dx₁;
        have da := x.1;
        have dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun dy =>
    let x := df dy 0;
    have dx := x.2;
    dx)
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print assignedCost.revDeriv

-- The accumulating program of `sqDist`: the pullback writes `d` entries of the accumulator.
/--
info: @[irreducible] def NumLeanADGradBench.KMeans.sqDist.revDerivUpdate : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {n d k : ℕ} → R^[n, d] → R^[k + 1, d] → Fin n → Fin (k + 1) → R × (R → R^[k + 1, d] → R^[k + 1, d]) :=
fun {R Rs} [RealModelOps R Rs] {n d k} points centroids i j =>
  let as :=
    forAllInAcc₂ (0...d) ⟨0, TapeStack.empty R d⟩ fun as i_1 h =>
      let xa₂ := as.fst;
      let y₁ := points[(i, finOfMem i_1 h)];
      let x₁ := centroids[(j, finOfMem i_1 h)];
      let y₁ := y₁ - x₁;
      let y₁_1 := y₁ * y₁;
      let y₁_2 := xa₂ + y₁_1;
      ⟨y₁_2, TapeStack.set as.snd (finOfMem i_1 h) y₁⟩;
  let a := as.fst;
  let s := as.snd;
  (a, fun da dx =>
    let dxda :=
      forAllInAcc₂ (0...d) ⟨dx, da⟩ fun dxda k_1 h =>
        let dy := dxda.snd;
        let dx₁ := dxda.fst;
        let t := TapeStack.get s (finOfMem k_1 h).rev;
        let dx₂ := dy;
        let dy₁ := t * dy;
        let dy₂ := t * dy;
        let dx₂_1 := dy₁ + dy₂;
        let dz := -dx₂_1;
        have dx₁ := dx₁.set (j, (finOfMem k_1 h).rev) (dx₁[(j, (finOfMem k_1 h).rev)] + dz);
        ⟨dx₁, dx₂⟩;
    have dx := dxda.fst;
    dx)
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print sqDist.revDerivUpdate

/-- GradBench `kmeans/dir`: `J H⁻¹`, the gradient of the cost at the primal's assignment over the
Hessian's diagonal `2 · cluster size` (the module docstring). -/
def dir {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R^[k + 1, d] :=
  let assigned : Array (Fin (k + 1)) := Array.ofFn fun i => argmin points centroids i
  let a : Fin n → Fin (k + 1) := fun i => assigned[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)
  let J := gradient points centroids a
  let sizes : R^[k + 1] := Tensor.ofFn fun j => sum n fun i => if a i = j then 1 else 0
  Tensor.ofFn fun jl => J[jl] / (2 * sizes[jl.1])

end NumLeanADGradBench.KMeans
