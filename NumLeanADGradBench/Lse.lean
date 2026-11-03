module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `lse`: log-sum-exp

`LSE(x) = a + log Σ_i exp (x_i − a)` with `a = max_i x_i` (`evals/lse/README.md`,
`cpp/gradbench/evals/lse.hpp`). The maximum is NumLean's `Tensor.maxEntry` (a `Fin.foldl` of
`ROps.max` on `R^[n+1]`, `NumLean/Data/Tensor/MaxEntry.lean`), so the input is `R^[n+1]`. The sum
is `NumLeanADGradBench.sum`; NumLean's `Tensor.logSumExp` (`NumLean/Algorithms/LogSumExp.lean`) is
the same algorithm with its own fold `Tensor.sumExpSub`, written out here so that the engine sees
the primitive elements, as the eval asks.
-/

namespace NumLeanADGradBench.Lse

open NumLean

variable {R Rs : Type} [RealModelOps R Rs]

/-- GradBench `lse/primal`: `a + log Σ_i exp (x_i − a)`, `a = max_i x_i`. -/
def primal {n : Nat} (x : R^[n + 1]) : R :=
  let a := x.maxEntry
  a + ROps.log (sum (n + 1) fun i => ROps.exp (x[i] - a))

-- AD rules the gradient needs: `Tensor.maxEntry` (`Fin.foldl` of `ROps.max`; derivative is the
-- one-hot of the argmax), `sum`, `ROps.exp`, `ROps.log`, `getElem`, `HSub.hSub`, `HAdd.hAdd`.

end NumLeanADGradBench.Lse
