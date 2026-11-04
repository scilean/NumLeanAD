module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `kmeans`: the clustering cost

`cost(P, C) = Σ_i min_j ‖P_i − C_j‖²` (`evals/kmeans/README.md`, `cpp/gradbench/evals/kmeans.hpp`).
Following `Tensor.maxEntry`'s convention the centroids are `R^[k+1, d]`, so the minimum starts at
centroid `0` and folds `ROps.min` over the rest (the reference starts at `+∞`).
-/

namespace NumLeanADGradBench.KMeans

open NumLean
open NumLeanAD (finOfMem)

variable {R Rs : Type} [RealModelOps R Rs]

/-- `‖P_i − C_j‖²`. -/
def sqDist {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (i : Fin n) (j : Fin (k + 1)) :
    R :=
  let δ : R^[d] := Tensor.ofFn fun l => points[i, l] - centroids[j, l]
  δ.dot δ

/-- GradBench `kmeans/cost`: `Σ_i min_j ‖P_i − C_j‖²`. -/
def cost {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R :=
  sum n fun i => Id.run do
    let mut m := sqDist points centroids i 0
    for_all_fast h : j in 0...k do
      m := ROps.min m (sqDist points centroids i (finOfMem j h).succ)
    return m

-- AD rules the gradient (w.r.t. `centroids`) needs: `sum`, a `for_all_fast` loop of `ROps.min` (the
-- derivative selects the argmin, as `maxEntry`), `Tensor.ofFn` of a row difference, `Tensor.dot`,
-- `getElem` on `R^[k+1, d]` with a pair index, `HSub.hSub`.

end NumLeanADGradBench.KMeans
