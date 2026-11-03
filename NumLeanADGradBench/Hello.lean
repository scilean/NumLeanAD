module

public import NumLeanADGradBench.Common

@[expose] public section

/-! # GradBench `hello`: `square x = x * x`. -/

namespace NumLeanADGradBench.Hello

open NumLean

/-- `square x = x * x` (GradBench `hello/square`); its gradient `double x = 2 * x`. -/
def square {R Rs : Type} [RealModelOps R Rs] (x : R) : R := x * x

-- AD rules the gradient needs: `HMul.hMul` (scalar product) only.

end NumLeanADGradBench.Hello
