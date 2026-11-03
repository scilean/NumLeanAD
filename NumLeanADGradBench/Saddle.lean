module

public import NumLeanADGradBench.GradientDescent

@[expose] public section

/-!
# GradBench `saddle`: `min_x max_y f(x, y)`, `f(x, y) = ‖x‖² − ‖y‖²` on `R^[2] × R^[2]`

`evals/saddle/README.md`, `cpp/gradbench/evals/saddle.hpp`, `tools/finite/saddle.cpp`. Step 1:
`x* = argmin_x (max_y f(x, y))` where the inner maximum is itself the solver's `argmax` from the
start point `s`; step 2: `y* = argmax_y f(x*, y)` from `s`. Output `(x*, y*)` as four numbers. The
four GradBench functions `ff`, `fr`, `rf`, `rr` differ only in the AD modes and share this primal.
-/

namespace NumLeanADGradBench.Saddle

open NumLean GradientDescent

variable {R Rs : Type} [RealModelOps R Rs]

/-- The iteration bound of both descents (the reference has none; never reached here). -/
def solverFuel : Nat := 100000000

/-- `f(x, y) = (x₀² + x₁²) − (y₀² + y₁²)`. -/
def objective (x y : R^[2]) : R :=
  (x[0] * x[0] + x[1] * x[1]) - (y[0] * y[0] + y[1] * y[1])

/-! Hand-written derivatives: stand-ins until `data_synth` provides them (nested AD) -/

/-- `∂f/∂y (x, y) = −2y`. -/
def gradY (_x y : R^[2]) : R^[2] := Tensor.ofFn fun j => -(2 * y[j])

/-- `∂f/∂x (x, y) = 2x`; by the envelope theorem it is also `∇ₓ max_y f(x, y)` at the inner
maximiser, which is what the outer descent needs. -/
def gradX (x _y : R^[2]) : R^[2] := Tensor.ofFn fun j => 2 * x[j]

/-! The primal -/

/-- `argmax_y f(x, y)` from `s`. -/
def innerArgmax (s x : R^[2]) : R^[2] :=
  argmax solverFuel (fun y => objective x y) (fun y => gradY x y) s

/-- `max_y f(x, y)` (`multivariate_max`). -/
def outer (s x : R^[2]) : R := objective x (innerArgmax s x)

/-- `∇ₓ max_y f(x, y) = ∂ₓ f(x, y*(x))`. -/
def outerGrad (s x : R^[2]) : R^[2] := gradX x (innerArgmax s x)

/-- GradBench `saddle/{ff,fr,rf,rr}`: `(x*, y*)`. -/
def primal (s : R^[2]) : R^[2] × R^[2] :=
  let x := argmin solverFuel (outer s) (outerGrad s) s
  (x, innerArgmax s x)

-- AD rules the eventual nested-AD version needs: the gradient of `objective` in `y` (inner) and of
-- `outer` in `x` through `innerArgmax` (a converged `argminLoop`: either differentiate through the
-- fuel recursion with `ite`s on value conditions, or the envelope/implicit-function rule), `sum`,
-- `ROps.sqrt`, `getElem`, `Tensor.ofFn`, `HMul.hMul`, `HSub.hSub`, `Neg.neg`.

end NumLeanADGradBench.Saddle
