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
the solver's iterations, so this is not yet the nested AD the eval asks for: see `outerGrad`.
-/

namespace NumLeanADGradBench.Saddle

open NumLean NumLeanAD GradientDescent

variable {R Rs : Type} [RealModelOps R Rs]

/-- The iteration bound of both descents (the reference has none; never reached here). -/
def solverFuel : Nat := 100000000

/-- `f(x, y) = (x₀² + x₁²) − (y₀² + y₁²)`. -/
def objective (x y : R^[2]) : R :=
  (x[(0 : Fin 2)] * x[(0 : Fin 2)] + x[(1 : Fin 2)] * x[(1 : Fin 2)]) -
    (y[(0 : Fin 2)] * y[(0 : Fin 2)] + y[(1 : Fin 2)] * y[(1 : Fin 2)])

/-! The inner derivatives, synthesized, in both modes -/

/-- `∂f/∂y (x, y)`, reverse mode. -/
def gradYr (x y : R^[2]) : R^[2] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun y => objective x y) y).2 1
  rewrite_by
    simp -zeta only [objective]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- `∂f/∂x (x, y)`, reverse mode. -/
def gradXr (x y : R^[2]) : R^[2] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => objective x y) x).2 1
  rewrite_by
    simp -zeta only [objective]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- The directional derivative of `f` in `y`, forward mode. -/
def dirY (x y dy : R^[2]) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (fwdFDeriv R (fun y => objective x y) y dy).2
  rewrite_by
    simp -zeta only [objective]
    simp -zeta only [fwdFDeriv_simproc, ops_simp]

/-- The directional derivative of `f` in `x`, forward mode. -/
def dirX (x y dx : R^[2]) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (fwdFDeriv R (fun x => objective x y) x dx).2
  rewrite_by
    simp -zeta only [objective]
    simp -zeta only [fwdFDeriv_simproc, ops_simp]

/-- The unit direction `e_k`. -/
def unit2 (k : Fin 2) : R^[2] := Tensor.ofFn fun j => if j = k then 1 else 0

/-- `∂f/∂y (x, y)`, forward mode: one pass per coordinate. -/
def gradYf (x y : R^[2]) : R^[2] := Tensor.ofFn fun k => dirY x y (unit2 k)

/-- `∂f/∂x (x, y)`, forward mode: one pass per coordinate. -/
def gradXf (x y : R^[2]) : R^[2] := Tensor.ofFn fun k => dirX x y (unit2 k)

/-! The primal, over the mode of each derivative -/

/-- `argmax_y f(x, y)` from `s`, with `gy` the derivative in `y`. -/
def innerArgmax (gy : R^[2] → R^[2] → R^[2]) (s x : R^[2]) : R^[2] :=
  argmax solverFuel (fun y => objective x y) (fun y => gy x y) s

/-- `max_y f(x, y)` (`multivariate_max`). -/
def outer (gy : R^[2] → R^[2] → R^[2]) (s x : R^[2]) : R := objective x (innerArgmax gy s x)

/-- `∇ₓ max_y f(x, y)` by the envelope theorem, `∂ₓ f(x, y*(x))` at the inner maximiser: **not** the
derivative through the solver's iterations, which the engine cannot take, the solver being a
recursion with branches on values. -/
def outerGrad (gx gy : R^[2] → R^[2] → R^[2]) (s x : R^[2]) : R^[2] := gx x (innerArgmax gy s x)

/-- `(x*, y*)` with the derivative `gx` in the argmin and `gy` in the argmax. -/
def solve (gx gy : R^[2] → R^[2] → R^[2]) (s : R^[2]) : R^[2] × R^[2] :=
  let x := argmin solverFuel (outer gy s) (outerGrad gx gy s) s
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
