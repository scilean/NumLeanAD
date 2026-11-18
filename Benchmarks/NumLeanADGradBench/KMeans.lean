module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `kmeans`: the clustering cost and the Newton direction

`cost(P, C) = Σ_i min_j ‖P_i − C_j‖²` (`evals/kmeans/README.md`, `cpp/gradbench/evals/kmeans.hpp`),
the minimum over the centroids `R^[k+1, d]` as `minOver` (the reference starts at `+∞`).

`dir = J H⁻¹` with `J = ∇_C cost` and `H` the diagonal of the Hessian (`evals/kmeans/README.md`;
the reference tool `tools/manual/kmeans.cpp` writes it as `C_j − mean of the cluster of j`). `J` is
the synthesized gradient of `cost` (`∇!`): `minOver`'s rule differentiates the closest centroid's
distance, selected on the primal values (`argminOver`), under the hypothesis that it is unique
(`IsUniqueArgmin`, `Rules/NumLean/Min.lean`), supplied with `(assuming := …)` as the reference
assumes it. `H` is `2 · (size of the cluster of j)` in every coordinate of `C_j`: the second
derivative of `‖P_i − C_j‖²` in `C_j`, written by hand from the cluster sizes as the reference does
(`cluster_sizes`), not synthesized.
-/

namespace NumLeanADGradBench.KMeans

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

-- the coordinate loop of `sqDist` in tape form: one stack of `d` scalars per call, no closure per
-- coordinate (`Benchmarks/GRADBENCH.md`)
attribute [local data_synth 1200] forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule

/-- `‖P_i − C_j‖²`, a sum over the coordinates (no temporary `P_i − C_j`: it is evaluated
`n (k + 1)` times by `argmin` and `cost`). To be `dist2 P[i, :]& C[j, :]&` once NumLean has a
squared-distance kernel over views (`ai/notes/numlean_gaps.md`, G32, G22). -/
@[autodiff centroids]
def sqDist {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (i : Fin n)
    (j : Fin (k + 1)) : R :=
  sum d fun l =>
    let r := points[i, l] - centroids[j, l]
    r * r

/-- GradBench `kmeans/cost`: `Σ_i min_j ‖P_i − C_j‖²`. Differentiable in the centroids where every
point has a unique closest centroid (`huniq`, the hypothesis of `minOver`'s rule, asserted on the
data by `dir`'s caller as the reference assumes it). -/
@[autodiff centroids
  (assuming := (huniq : ∀ (C : R^[k + 1, d]) (i : Fin n),
    IsUniqueArgmin k fun j => sqDist points C i j))
  (rules := rev)]
def cost {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R :=
  sum n fun i => minOver k fun j => sqDist points centroids i j

/-- `J = ∇_C cost`, at centroids where every point has a unique closest centroid. -/
def gradient {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R^[k + 1, d] :=
  ∇! (assuming := (huniq : ∀ (C : R^[k + 1, d]) (i : Fin n),
        IsUniqueArgmin k fun j => sqDist points C i j))
    (C := centroids), cost points C

-- The synthesized program: the loop over the points selects the closest centroid on the primal
-- distances (`argminOver`) and calls `sqDist.revDerivUpdate` at it once per point (the centroids
-- are the loop's variable, so the one-argument `simple` rule applies and the pullback writes that
-- centroid's row of the accumulator in place: no zero `R^[k+1, d]` per point, E17).
/--
info: @[irreducible] def NumLeanADGradBench.KMeans.cost.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n d k : ℕ} → R^[n, d] → R^[k + 1, d] → R × (R → R^[k + 1, d]) :=
fun {R Rs} [RealModelOps R Rs] {n d k} points centroids =>
  let x :=
    forAllInAcc (0...n) (0, fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let i_1 :=
        argminOver k fun i_1 =>
          have x := sqDist.revDerivUpdate points centroids (finOfMem i h) i_1;
          have w := x.1;
          w;
      let x := sqDist.revDerivUpdate points centroids (finOfMem i h) i_1;
      let w := x.1;
      let dF := x.2;
      let y₁ := a + w;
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
#print cost.revDeriv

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

/-- GradBench `kmeans/dir`: `J H⁻¹`, the gradient of the cost over the Hessian's diagonal
`2 · cluster size` (the module docstring). -/
def dir {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R^[k + 1, d] :=
  let J := gradient points centroids
  let assigned : Array (Fin (k + 1)) :=
    Array.ofFn fun i => argminOver k fun l => sqDist points centroids i l
  let sizes : R^[k + 1] := Tensor.ofFn fun j =>
    sum n fun i =>
      if assigned[i.val]'(by rw [Array.size_ofFn]; exact i.isLt) = j then 1 else 0
  Tensor.ofFn fun jl => J[jl] / (2 * sizes[jl.1])

end NumLeanADGradBench.KMeans
