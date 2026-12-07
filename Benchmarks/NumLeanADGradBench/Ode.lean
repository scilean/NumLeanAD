/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `ode`: an ODE solved by RK4

`y' = f(x, y)` with `f(x, y)_0 = x_0`, `f(x, y)_i = x_i y_{i−1}`, from `y(0) = 0` to `t = 2` in `s`
steps of RK4, `h = 2/s`; the output is the final `y` (`evals/ode/README.md`,
`cpp/gradbench/evals/ode.hpp`). The stages are tensor sums and scalings; the `s` steps are a `Fin.foldl`
whose body ignores the step index.

The gradient is of the last component of the final `y` with respect to `x`. `odeFun` and
`rk4Step` are AD primitives (`autodiff`, `NumLeanAD/Meta/Autodiff.lean`): the engine
differentiates each once, as a function of `(x, y)`, and the fold's body applies the `rk4Step` rule
(one call of `rk4Step.revDeriv` per step, the four stages shared inside it) instead of unfolding
the stages into the fold, where their `let`s could not be taken.
-/

namespace NumLeanADGradBench.Ode

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- The right-hand side `z_0 = x_0`, `z_i = x_i y_{i−1}`. The branch is on the index only (an `ite`,
so that the engine's `ite` rule applies; the index `i − 1` is in range for every `i`). -/
@[autodiff x y]
def odeFun {n : Nat} (x y : R^[n]) : R^[n] :=
  Tensor.ofFn fun i =>
    if i.val = 0 then x[i] else x[i] * y[(⟨i.val - 1, by omega⟩ : Fin n)]

/-- One RK4 step of size `h` from `y`: the stages are tensor sums and scalings (`y + (h / 2) • k1`),
not entrywise `ofFn`s: the entrywise form elaborates and its primal is faster, but its gradient is
slower, since the reverse `ofFn` rule pulls back entry by entry (`docs/performance/primals.md`,
2026-11-17, E7). -/
@[autodiff x y]
def rk4Step {n : Nat} (x : R^[n]) (h : R) (y : R^[n]) : R^[n] :=
  let k1 := odeFun x y
  let k2 := odeFun x (y + (h / 2) • k1)
  let k3 := odeFun x (y + (h / 2) • k2)
  let k4 := odeFun x (y + h • k3)
  y + (h / 6) • (k1 + (2 : R) • k2 + (2 : R) • k3 + k4)

/-- GradBench `ode/primal`: `s` RK4 steps of size `2/s` from `y = 0`. -/
@[ad_inline] def primal {n : Nat} (x : R^[n]) (s : Nat) : R^[n] :=
  let h : R := 2 / (s : R)
  Fin.foldl s (fun y _ => rk4Step x h y) (Tensor.replicate 0)

/-- The last component of the final `y`, the output the eval differentiates. -/
@[autodiff x (rules := rev)]
def lastOutput {n : Nat} (x : R^[n + 1]) (s : Nat) : R :=
  (primal (Rs := Rs) x s)[(⟨n, by omega⟩ : Fin (n + 1))]

/-- GradBench `ode/gradient`: `∇_x y_{n}(2)`. -/
def gradient {n : Nat} (x : R^[n + 1]) (s : Nat) : R^[n + 1] := ∇! (x' := x), lastOutput x' s

-- The synthesized program: the fold's body calls `rk4Step.revDeriv` once per step (the stages
-- are inside it, shared), the final read seeds the pullback with a one-hot.
/--
info: @[irreducible] def NumLeanADGradBench.Ode.lastOutput.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n + 1] → ℕ → R × (R → R^[n + 1]) :=
fun {R Rs} [RealModelOps R Rs] {n} x s =>
  let h := 2 / ↑s;
  let y₁ := Tensor.replicate 0;
  let x :=
    Fin.foldl s
      (fun adf i =>
        let a := adf.1;
        let df := adf.2;
        let x := rk4Step.revDerivUpdate x h a;
        let w := x.1;
        let dF := x.2;
        (w, fun da dx =>
          let dx := dF da (dx, 0);
          have dx_1 := dx.1;
          have da := dx.2;
          have x := df da dx_1;
          have da := x.1;
          have dx := x.2;
          (da, dx)))
      (y₁, fun da dx => (da, dx));
  let a := x.1;
  let df := x.2;
  let x₁ := a[⟨n, ⋯⟩];
  (x₁, fun dy =>
    let dy := Tensor.set 0 ⟨n, ⋯⟩ dy;
    let x := df dy 0;
    have dx := x.2;
    dx)
-/
#guard_msgs in
#print lastOutput.revDeriv

end NumLeanADGradBench.Ode
