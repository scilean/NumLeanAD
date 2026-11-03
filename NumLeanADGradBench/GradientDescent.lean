module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# The gradient-descent solver of GradBench's `particle` and `saddle` (`cpp/gradbench/gd.hpp`)

`argmin f g x₀`: with `fx = f x`, `gx = g x`, `eta = 1e-5`, `i = 0`: stop if `‖gx‖ ≤ 1e-5`; after ten
accepted steps double `eta`; try `x' = x − eta gx`, stop if `‖x − x'‖ ≤ 1e-5`; accept if `f x' < fx`
(and recompute `gx`), else halve `eta`. `argmax f g = argmin (−f) (−g)`. The reference loops until
convergence; here the iteration carries a fuel (`defaultFuel`), a structural recursion that the
primal needs only as a bound (never reached on the GradBench inputs). The gradient `g` is supplied
by the caller: a hand-written derivative until `data_synth` provides nested AD.
-/

namespace NumLeanADGradBench.GradientDescent

open NumLean

variable {R Rs : Type} [RealModelOps R Rs]

def norm {n : Nat} (v : R^[n]) : R := ROps.sqrt (sum n fun i => v[i] * v[i])

def dist {n : Nat} (u v : R^[n]) : R := ROps.sqrt (sum n fun i => (u[i] - v[i]) * (u[i] - v[i]))

/-- The iteration bound of the solver loops (the reference has none). -/
def defaultFuel : Nat := 100000000

/-- `multivariate_argmin`'s loop with a fuel. -/
def argminLoop {n : Nat} (f : R^[n] → R) (g : R^[n] → R^[n]) :
    Nat → R^[n] → R → R^[n] → Nat → R → R^[n]
  | 0, x, _, _, _, _ => x
  | fuel + 1, x, fx, gx, i, eta =>
    if norm gx ≤ 1e-5 then x
    else if i = 10 then argminLoop f g fuel x fx gx 0 (eta * 2)
    else
      let x' : R^[n] := Tensor.ofFn fun j => x[j] - eta * gx[j]
      if dist x x' ≤ 1e-5 then x
      else
        let fx' := f x'
        if fx' < fx then argminLoop f g fuel x' fx' (g x') (i + 1) eta
        else argminLoop f g fuel x fx gx 0 (eta / 2)

/-- `multivariate_argmin f` from `x₀`, with gradient `g`. -/
def argmin {n : Nat} (f : R^[n] → R) (g : R^[n] → R^[n]) (x₀ : R^[n]) : R^[n] :=
  argminLoop f g defaultFuel x₀ (f x₀) (g x₀) 0 1e-5

/-- `multivariate_argmax f = argmin (−f)`. -/
def argmax {n : Nat} (f : R^[n] → R) (g : R^[n] → R^[n]) (x₀ : R^[n]) : R^[n] :=
  argmin (fun x => -f x) (fun x => let gx := g x; Tensor.ofFn fun j => -gx[j]) x₀

end NumLeanADGradBench.GradientDescent
