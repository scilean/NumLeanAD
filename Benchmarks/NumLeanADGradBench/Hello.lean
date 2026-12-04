module

public import NumLeanADGradBench.Common

@[expose] public section

/-! # GradBench `hello`: `square x = x * x`. -/

namespace NumLeanADGradBench.Hello

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R]

set_default_scalar R

/-- `square x = x * x` (GradBench `hello/square`). -/
@[autodiff x (rules := rev)]
def square (x : R) : R := x * x

/-- The pullback of `square` at `x` applied to `dr`. -/
def pullback (x dr : R) : R := (<∂! (x' := x), square x').2 dr

/-- GradBench `hello/double`: the gradient of `square`, the pullback at the seed `1`. -/
def gradient (x : R) : R := ∇! (x' := x), square x'

end NumLeanADGradBench.Hello
