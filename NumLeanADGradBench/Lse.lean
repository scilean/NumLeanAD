module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `lse`: log-sum-exp

`LSE(x) = a + log Σ_i exp (x_i − a)` with `a = max_i x_i` (`evals/lse/README.md`,
`cpp/gradbench/evals/lse.hpp`). The primal is NumLean's `Tensor.logSumExp`
(`NumLean/Algorithms/LogSumExp.lean`: the same algorithm, `maxEntry` then the fold
`Tensor.sumExpSub`, on `R^[n+1]`), which the engine differentiates by its own rule
(`NumLeanAD/NumLean/Rules/LogSumExp.lean`): the gradient is `softmax`, with no derivative of the
maximum (the shift cancels), so the program is as the reference check sees it and the rule is
honest.
-/

namespace NumLeanADGradBench.Lse

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

/-- GradBench `lse/primal`: `a + log Σ_i exp (x_i − a)`, `a = max_i x_i`, as `Tensor.logSumExp`. -/
def primal {n : Nat} (x : R^[n + 1]) : R := x.logSumExp

-- AD rules the gradient needs: `Tensor.logSumExp` (its gradient is `softmax`).

/-- GradBench `lse/gradient`: `∇ LSE = softmax x`, synthesized. -/
def gradient {n : Nat} (x : R^[n + 1]) : R^[n + 1] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => primal (Rs := Rs) x) x).2 1
  rewrite_by simp only [primal, revFDeriv_simproc, ops_simp]

/-- The synthesized program. -/
example {n : Nat} (x : R^[n + 1]) : gradient (Rs := Rs) x = x.softmax := rfl

end NumLeanADGradBench.Lse
