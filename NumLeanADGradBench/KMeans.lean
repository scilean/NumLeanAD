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
derivative of `min` at a tie has no honest rule (G2), so, as the reference does, the closest
centroid of every point is selected first on the primal values (`argmin`, data), and the cost with
that assignment fixed, `Σ_i ‖P_i − C_{a i}‖²`, is differentiated (`assignedCost`, through the
`sqDist` rule); `J` is its synthesized gradient. `H` is `2 · (size of the cluster of j)` in every
coordinate of `C_j`: the second derivative of `‖P_i − C_j‖²` in `C_j`, written by hand from the
cluster sizes as the reference does (`cluster_sizes`), not synthesized.
-/

namespace NumLeanADGradBench.KMeans

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

/-- `‖P_i − C_j‖²`. -/
def sqDist {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (i : Fin n)
    (j : Fin (k + 1)) : R :=
  sqnorm (Tensor.ofFn fun l : Fin d => points[i, l] - centroids[j, l])

autodiff sqDist in centroids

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
def assignedCost {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d])
    (a : Fin n → Fin (k + 1)) : R :=
  sum n fun i => sqDist points centroids i (a i)

-- AD rules the direction needs: `sum`, `sqDist` (its `autodiff` rule; inside, `sqnorm`,
-- `Tensor.ofFn`, `getElem` at a pair index, `HSub.hSub`).

/-- `J = ∇_C Σ_i ‖P_i − C_{a i}‖²`, synthesized through the `sqDist` rule. -/
def gradient {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d])
    (a : Fin n → Fin (k + 1)) : R^[k + 1, d] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun C => assignedCost (Rs := Rs) points C a) centroids).2 1
  rewrite_by
    simp -zeta only [assignedCost, NumLeanADGradBench.sum_eq_forAllInAcc]
    simp -zeta only [revFDeriv_simproc, ops_simp]

-- The synthesized program: the loop over the points calls `sqDist.revDerivUpdate` once per point
-- (the centroids are the loop's variable, so the one-argument `simple` rule applies and the
-- pullback `dF da dx` writes row `a i` of the accumulator in place: no zero `R^[k+1, d]` built
-- and added per point, E17).
/--
info: @[expose] def NumLeanADGradBench.KMeans.gradient : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n d k : ℕ} → R^[n, d] → R^[k + 1, d] → (Fin n → Fin (k + 1)) → R^[k + 1, d] :=
fun {R Rs} [RealModelOps R Rs] {n d k} points centroids a =>
  (have x :=
        forAllInAcc (0...n) (0, fun da dx => (da, dx)) fun adf i h =>
          have a_1 := adf.1;
          have df := adf.2;
          have x := sqDist.revDerivUpdate points centroids (finOfMem i h) (a (finOfMem i h));
          have w := x.1;
          have dF := x.2;
          have y₁ := a_1 + w;
          (y₁, fun da dx =>
            have dx₂ := da;
            have dx₁ := dF da dx;
            have x := df dx₂ dx₁;
            have da := x.1;
            have dx := x.2;
            (da, dx));
      have a := x.1;
      have df := x.2;
      (a, fun dy =>
        have x := df dy 0;
        have dx := x.2;
        dx)).2
    1
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print gradient

-- The accumulating program of `sqDist`: the pullback writes `d` entries of the accumulator.
-- The `ofFn` rule's stored pairs (E15): here the entries' pullbacks read no forward value, so the
-- `Vector` of closures costs an allocation the earlier inline form did not; timed quiet before keeping.
/--
info: @[irreducible] def NumLeanADGradBench.KMeans.sqDist.revDerivUpdate : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {n d k : ℕ} → R^[n, d] → R^[k + 1, d] → Fin n → Fin (k + 1) → R × (R → R^[k + 1, d] → R^[k + 1, d]) :=
fun {R Rs} [RealModelOps R Rs] {n d k} points centroids i j =>
  let ydf :=
    Vector.ofFn fun i_1 =>
      let y₁ := points[(i, i_1)];
      let y₁_1 := centroids[(j, i_1)];
      let y₁ := y₁ - y₁_1;
      (y₁, fun dyi dx =>
        let dr := -dyi;
        have dx := dx.set (j, i_1) (dx[(j, i_1)] + dr);
        dx);
  have y₁ := ⊞ i => ydf[i].1;
  have x := sqnorm.revDeriv y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dw dv =>
    have da := dF dw;
    have dv :=
      Fin.foldl d
        (fun dx i =>
          have x := ydf[i];
          have df' := x.2;
          have dyi := da[i];
          df' dyi dx)
        dv;
    dv)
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
