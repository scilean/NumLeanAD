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

variable {R Rs : Type} [RealModelOps R Rs]

/-- `‖P_i − C_j‖²`. -/
def sqDist {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (i : Fin n) (j : Fin (k + 1)) :
    R :=
  let δ : R^[d] := Tensor.ofFn fun l => points[i, l] - centroids[j, l]
  δ.dot δ

/-- GradBench `kmeans/cost`: `Σ_i min_j ‖P_i − C_j‖²`. -/
def cost {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R :=
  sum n fun i =>
    Fin.foldl k (fun m j => ROps.min m (sqDist points centroids i j.succ))
      (sqDist points centroids i 0)

-- AD rules the gradient (w.r.t. `centroids`) needs: `sum`, `Fin.foldl` of `ROps.min` (the
-- derivative selects the argmin, as `maxEntry`), `Tensor.ofFn` of a row difference, `Tensor.dot`,
-- `getElem` on `R^[k+1, d]` with a pair index, `HSub.hSub`.

end NumLeanADGradBench.KMeans
