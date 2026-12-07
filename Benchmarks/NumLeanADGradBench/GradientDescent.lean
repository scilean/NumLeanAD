/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# The gradient-descent solver of GradBench's `particle` and `saddle` (`cpp/gradbench/gd.hpp`)

`argmin fuel f g x₀`: with `fx = f x`, `gx = g x`, `eta = eta₀`, `i = 0`: stop if `‖gx‖ ≤ gradTol`;
after `etaPeriod` accepted steps double `eta`; try `x' = x − eta gx`, stop if `‖x − x'‖ ≤ stepTol`;
accept if `f x' < fx` (and recompute `gx`), else halve `eta`. `argmax fuel f g = argmin fuel (−f) (−g)`.
The reference loops until convergence; here the iteration is a structural recursion on `fuel`,
which the callers set (a bound the GradBench inputs never reach); when the fuel runs out the current
iterate is returned. The gradient `g` is supplied by the caller (the callers pass derivatives
synthesized by the engine). Norms are NumLean's `RNorm.rnorm`.
-/

namespace NumLeanADGradBench.GradientDescent

open NumLean

variable {R Rs : Type} [RealModelOps R Rs]

/-- Stop when `‖∇f‖` is at most this. -/
def gradTol : R := 1e-5

/-- Stop when a step moves by at most this. -/
def stepTol : R := 1e-5

/-- The initial step size. -/
def eta₀ : R := 1e-5

/-- Accepted steps between two doublings of the step size. -/
def etaPeriod : Nat := 10

/-- `‖u − v‖`. -/
def dist {n : Nat} (u v : R^[n]) : R := RNorm.rnorm (u - v)

/-- `multivariate_argmin`'s loop: `x`, `f x`, `g x`, the accepted-step count and the step size. The
objective `f` also returns what it decided on the way (`A`: an inner solver's result, a branch taken),
which the gradient `g` is taken at, so that it is not decided again. -/
def argminLoop {n : Nat} {A : Type} (f : R^[n] → R × A) (g : A → R^[n] → R^[n]) :
    Nat → R^[n] → R → R^[n] → Nat → R → R^[n]
  | 0, x, _, _, _, _ => x
  | fuel + 1, x, fx, gx, i, eta =>
    if RNorm.rnorm gx ≤ gradTol then x
    else if i = etaPeriod then argminLoop f g fuel x fx gx 0 (eta * 2)
    else
      let x' : R^[n] := x - eta • gx
      if dist x x' ≤ stepTol then x
      else
        let fx' := f x'
        if fx'.1 < fx then argminLoop f g fuel x' fx'.1 (g fx'.2 x') (i + 1) eta
        else argminLoop f g fuel x fx gx 0 (eta / 2)

/-- `multivariate_argmin f` from `x₀` with gradient `g`, at most `fuel` iterations. -/
def argmin {n : Nat} {A : Type} (fuel : Nat) (f : R^[n] → R × A) (g : A → R^[n] → R^[n])
    (x₀ : R^[n]) : R^[n] :=
  let f₀ := f x₀
  argminLoop f g fuel x₀ f₀.1 (g f₀.2 x₀) 0 eta₀

/-- `multivariate_argmax f = argmin (−f)`. -/
def argmax {n : Nat} {A : Type} (fuel : Nat) (f : R^[n] → R × A) (g : A → R^[n] → R^[n])
    (x₀ : R^[n]) : R^[n] :=
  argmin fuel (fun x => let v := f x; (-v.1, v.2)) (fun a x => let gx := g a x; -gx) x₀

end NumLeanADGradBench.GradientDescent
