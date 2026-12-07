/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `lse`: log-sum-exp

`LSE(x) = a + log Σ_i exp (x_i − a)` with `a = max_i x_i` (`evals/lse/README.md`,
`cpp/gradbench/evals/lse.hpp`). The primal is NumLean's `Tensor.logSumExp`
(`NumLean/Algorithms/LogSumExp.lean`: the same algorithm, `maxEntry` then the fold
`Tensor.sumExpSub`, on `R^[n+1]`), which the engine differentiates by its own rule
(`NumLeanAD/Rules/NumLean/LogSumExp.lean`): the gradient is `softmax`, with no derivative of the
maximum (the shift cancels), so the program is as the reference check sees it and the rule is
honest.
-/

namespace NumLeanADGradBench.Lse

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- GradBench `lse/primal`: `a + log Σ_i exp (x_i − a)`, `a = max_i x_i`, as `Tensor.logSumExp`. -/
@[autodiff x (rules := rev)]
def primal {n : Nat} (x : R^[n + 1]) : R := x.logSumExp

/-- GradBench `lse/gradient`: `∇ LSE = softmax x`. -/
def gradient {n : Nat} (x : R^[n + 1]) : R^[n + 1] := ∇! (x' := x), primal x'

end NumLeanADGradBench.Lse
