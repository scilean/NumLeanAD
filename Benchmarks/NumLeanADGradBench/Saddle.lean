/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.GradientDescent

@[expose] public section

/-!
# GradBench `saddle`: `min_x max_y f(x, y)`, `f(x, y) = ‖x‖² − ‖y‖²` on `R^[2] × R^[2]`

`evals/saddle/README.md`, `cpp/gradbench/evals/saddle.hpp`, `tools/finite/saddle.cpp`. Step 1:
`x* = argmin_x (max_y f(x, y))` where the inner maximum is itself the solver's `argmax` from the
start point `s`; step 2: `y* = argmax_y f(x*, y)` from `s`. Output `(x*, y*)` as four numbers. The
four GradBench functions `ff`, `fr`, `rf`, `rr` are the AD modes of the two derivatives, each
synthesized (the first letter the argmin's, the second the argmax's). The argmin's derivative of the
inner maximum is `∂ₓ f` at the inner maximiser (the envelope theorem), not the derivative through
the solver's iterations, so this is not the nested AD the eval asks for: see `solve`.
-/

namespace NumLeanADGradBench.Saddle

open NumLean NumLeanAD GradientDescent

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- The iteration bound of both descents (the reference has none; never reached here). -/
def solverFuel : Nat := 100000000

/-- `f(x, y) = ‖x‖² − ‖y‖²`. -/
@[autodiff x y]
def objective (x y : R^[2]) : R := x.dot x - y.dot y

/-- `∂f/∂y (x, y)`, reverse mode. -/
def gradYr (x y : R^[2]) : R^[2] := ∇! (y' := y), objective x y'

/-- `∂f/∂x (x, y)`, reverse mode. -/
def gradXr (x y : R^[2]) : R^[2] := ∇! (x' := x), objective x' y

/-- The directional derivative of `f` in `y`, forward mode. -/
def dirY (x y dy : R^[2]) : R := ∂! (y' := y; dy), objective x y'

/-- The directional derivative of `f` in `x`, forward mode. -/
def dirX (x y dx : R^[2]) : R := ∂! (x' := x; dx), objective x' y

/-- The unit direction `e_k`. -/
def unit2 (k : Fin 2) : R^[2] := Tensor.ofFn fun j => if j = k then 1 else 0

/-- `∂f/∂y (x, y)`, forward mode: one pass per coordinate. -/
def gradYf (x y : R^[2]) : R^[2] := Tensor.ofFn fun k => dirY x y (unit2 k)

/-- `∂f/∂x (x, y)`, forward mode: one pass per coordinate. -/
def gradXf (x y : R^[2]) : R^[2] := Tensor.ofFn fun k => dirX x y (unit2 k)

/-! The primal, over the mode of each derivative -/

/-- `argmax_y f(x, y)` from `s`, with `gy` the derivative in `y`. -/
def innerArgmax (gy : R^[2] → R^[2] → R^[2]) (s x : R^[2]) : R^[2] :=
  argmax solverFuel (fun y => (objective x y, ())) (fun _ y => gy x y) s

/-- `max_y f(x, y)` (`multivariate_max`) and the maximiser. -/
def outer (gy : R^[2] → R^[2] → R^[2]) (s x : R^[2]) : R × R^[2] :=
  let y := innerArgmax gy s x
  (objective x y, y)

/-- `(x*, y*)` with the derivative `gx` in the argmin and `gy` in the argmax. The argmin's derivative
of the inner maximum is `∂ₓ f(x, y*(x))` at the inner maximiser (the envelope theorem), **not** the
derivative through the solver's iterations, which branch on values (`docs/design/engine-limits.md`, E27). -/
def solve (gx gy : R^[2] → R^[2] → R^[2]) (s : R^[2]) : R^[2] × R^[2] :=
  let x := argmin solverFuel (outer gy s) (fun y x => gx x y) s
  (x, innerArgmax gy s x)

/-- GradBench `saddle/rr`: reverse mode in the argmin and in the argmax. -/
def rr (s : R^[2]) : R^[2] × R^[2] := solve gradXr gradYr s

/-- GradBench `saddle/ff`: forward mode in the argmin and in the argmax. -/
def ff (s : R^[2]) : R^[2] × R^[2] := solve gradXf gradYf s

/-- GradBench `saddle/fr`: forward mode in the argmin, reverse in the argmax. -/
def fr (s : R^[2]) : R^[2] × R^[2] := solve gradXf gradYr s

/-- GradBench `saddle/rf`: reverse mode in the argmin, forward in the argmax. -/
def rf (s : R^[2]) : R^[2] × R^[2] := solve gradXr gradYf s

/-- The primal the tests pin: `rr`. -/
def primal (s : R^[2]) : R^[2] × R^[2] := rr s

end NumLeanADGradBench.Saddle
