/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common

@[expose] public section

/-! # GradBench `hello`: `square x = x ^ 2`. -/

namespace NumLeanADGradBench.Hello

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- `square x = x ^ 2` (GradBench `hello/square`). -/
@[autodiff x (rules := rev)]
def square (x : R) : R := x ^ 2

/-- The pullback of `square` at `x` applied to `dr`. -/
def pullback (x dr : R) : R := (<∂! (x' := x), square x').2 dr

/-- GradBench `hello/double`: the gradient of `square`, the pullback at the seed `1`. -/
def gradient (x : R) : R := ∇! (x' := x), square x'

end NumLeanADGradBench.Hello
