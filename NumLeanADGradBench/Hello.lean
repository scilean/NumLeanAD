module

public import NumLeanADGradBench.Common

@[expose] public section

/-! # GradBench `hello`: `square x = x * x`. -/

namespace NumLeanADGradBench.Hello

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

/-- `square x = x * x` (GradBench `hello/square`). -/
@[autodiff x (rules := rev)]
def square (x : R) : R := x * x

/-- The pullback of `square` at `x` applied to `dr`. -/
def pullback (x dr : R) : R := (square.revDeriv x).2 dr

/-- GradBench `hello/double`: the gradient of `square`, the pullback at the seed `1`. -/
def gradient (x : R) : R := pullback x 1

end NumLeanADGradBench.Hello
