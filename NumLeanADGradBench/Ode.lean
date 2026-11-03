module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `ode`: an ODE solved by RK4

`y' = f(x, y)` with `f(x, y)_0 = x_0`, `f(x, y)_i = x_i y_{i−1}`, from `y(0) = 0` to `t = 2` in `s`
steps of RK4, `h = 2/s`; the output is the final `y` (`evals/ode/README.md`,
`cpp/gradbench/evals/ode.hpp`). Each stage is a `Tensor.ofFn`; the `s` steps are a `Fin.foldl`
whose body ignores the step index.
-/

namespace NumLeanADGradBench.Ode

open NumLean

variable {R Rs : Type} [RealModelOps R Rs]

/-- The right-hand side `z_0 = x_0`, `z_i = x_i y_{i−1}`. The branch is on the index only. -/
def odeFun {n : Nat} (x y : R^[n]) : R^[n] :=
  Tensor.ofFn fun i =>
    if h : i.val = 0 then x[i] else x[i] * y[(⟨i.val - 1, by omega⟩ : Fin n)]

/-- One RK4 step of size `h` from `y`. -/
def rk4Step {n : Nat} (x : R^[n]) (h : R) (y : R^[n]) : R^[n] :=
  let k1 := odeFun x y
  let k2 := odeFun x (Tensor.ofFn fun i => y[i] + h * k1[i] / 2)
  let k3 := odeFun x (Tensor.ofFn fun i => y[i] + h * k2[i] / 2)
  let k4 := odeFun x (Tensor.ofFn fun i => y[i] + h * k3[i])
  Tensor.ofFn fun i => y[i] + h * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) / 6

/-- GradBench `ode/primal`: `s` RK4 steps of size `2/s` from `y = 0`. -/
def primal {n : Nat} (x : R^[n]) (s : Nat) : R^[n] :=
  let h : R := 2 / (s : R)
  Fin.foldl s (fun y _ => rk4Step x h y) (Tensor.replicate 0)

-- AD rules the gradient needs: `Fin.foldl` with tensor state `R^[n]` (the tape of `s` steps),
-- `Tensor.ofFn`, `getElem` (shifted constant index `i − 1`, with a `dite` on the index),
-- `Tensor.replicate` (constant), `HMul.hMul`, `HAdd.hAdd`, division by a constant.

end NumLeanADGradBench.Ode
