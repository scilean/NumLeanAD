module

public import NumLeanADGradBench.GradientDescent

@[expose] public section

/-!
# GradBench `particle`: a charged particle steered to the origin

`evals/particle/README.md`, `cpp/gradbench/evals/particle.hpp`, `tools/finite/particle.cpp`. Charges
`1` at `(10, 10 − w)` and `(10, 0)`; the particle starts at `x = (0, 8)` with `ẋ = (0.75, 0)`;
potential `p(x; w) = Σ_c 1/‖x − c‖`, acceleration `ẍ = −∇ₓ p`. Naive Euler with `Δt = 0.1`:
`ẍ ← −∇p(x)`, `x ← x + Δt ẋ`; when `x₁ ≤ 0`, interpolate `Δt_f = −x₁/ẋ₁`, `x_f = x + Δt_f ẋ` and
return `x_f₀²`; else `ẋ ← ẋ + Δt ẍ`. The primal is `argmin_w x_f₀(w)²` by the solver from `w₀`. The
Euler loop is unbounded in the reference; here it carries a fuel. The four GradBench functions
`ff`, `fr`, `rf`, `rr` share this primal.
-/

namespace NumLeanADGradBench.Particle

open NumLean GradientDescent

variable {R Rs : Type} [RealModelOps R Rs]

/-- The acceleration `−∇ₓ p(x; w) = Σ_c (x − c)/‖x − c‖³` (the inner gradient of the potential, in
closed form). -/
def accel (w : R) (x : R × R) : R × R :=
  let term (c : R × R) : R × R :=
    let u := (x.1 - c.1, x.2 - c.2)
    let r2 := u.1 * u.1 + u.2 * u.2
    let inv3 := 1 / (r2 * ROps.sqrt r2)
    (u.1 * inv3, u.2 * inv3)
  let a := term (10, 10 - w)
  let b := term (10, 0)
  (a.1 + b.1, a.2 + b.2)

/-- The Euler step `Δt`. -/
def dt : R := 0.1

/-- The iteration bound of the Euler loop (the reference's `while` has none; never reached here). -/
def eulerFuel : Nat := 100000000

/-- The iteration bound of the outer descent (never reached here). -/
def solverFuel : Nat := 100000000

/-- The Euler loop: `x_f₀²` at the crossing of the `x`-axis (fuel-bounded; `0` if exhausted). -/
def euler (w : R) : Nat → R × R → R × R → R
  | 0, _, _ => 0
  | fuel + 1, x, v =>
    let a := accel w x
    let x' := (x.1 + dt * v.1, x.2 + dt * v.2)
    if x'.2 ≤ 0 then
      let dtf := -x'.2 / v.2
      let xf := x'.1 + dtf * v.1
      xf * xf
    else euler w fuel x' (v.1 + dt * a.1, v.2 + dt * a.2)

/-- `x_f₀(w)²`. -/
def objective (w : R) : R := euler w eulerFuel (0, 8) (0.75, 0)

/-! Hand-written derivatives: stand-ins until `data_synth` provides them (nested AD) -/

/-- `accel` with its derivative along `w` in forward mode: `x` has tangent `dx`, the charge
`(10, 10 − w)` has tangent `(0, −1)`; `d(u/r³) = du/r³ − 3 u (u·du)/r⁵`. -/
def accelD (w : R) (x dx : R × R) : (R × R) × (R × R) :=
  let term (c dc : R × R) : (R × R) × (R × R) :=
    let u := (x.1 - c.1, x.2 - c.2)
    let du := (dx.1 - dc.1, dx.2 - dc.2)
    let r2 := u.1 * u.1 + u.2 * u.2
    let r := ROps.sqrt r2
    let inv3 := 1 / (r2 * r)
    let dinv3 := -(3 * (u.1 * du.1 + u.2 * du.2)) / (r2 * r2 * r)
    ((u.1 * inv3, u.2 * inv3), (du.1 * inv3 + u.1 * dinv3, du.2 * inv3 + u.2 * dinv3))
  let a := term (10, 10 - w) (0, -1)
  let b := term (10, 0) (0, 0)
  ((a.1.1 + b.1.1, a.1.2 + b.1.2), (a.2.1 + b.2.1, a.2.2 + b.2.2))

/-- The Euler loop in forward mode: `(x_f₀², d(x_f₀²)/dw)`. -/
def eulerD (w : R) : Nat → R × R → R × R → R × R → R × R → R × R
  | 0, _, _, _, _ => (0, 0)
  | fuel + 1, x, dx, v, dv =>
    let ad := accelD w x dx
    let x' := (x.1 + dt * v.1, x.2 + dt * v.2)
    let dx' := (dx.1 + dt * dv.1, dx.2 + dt * dv.2)
    if x'.2 ≤ 0 then
      let dtf := -x'.2 / v.2
      let ddtf := -(dx'.2 * v.2 - x'.2 * dv.2) / (v.2 * v.2)
      let xf := x'.1 + dtf * v.1
      let dxf := dx'.1 + ddtf * v.1 + dtf * dv.1
      (xf * xf, 2 * xf * dxf)
    else
      eulerD w fuel x' dx' (v.1 + dt * ad.1.1, v.2 + dt * ad.1.2) (dv.1 + dt * ad.2.1, dv.2 + dt * ad.2.2)

/-- `d/dw x_f₀(w)²`. -/
def objectiveGrad (w : R) : R := (eulerD w eulerFuel (0, 8) (0, 0) (0.75, 0) (0, 0)).2

/-! The primal -/

/-- GradBench `particle/{ff,fr,rf,rr}`: `argmin_w x_f₀(w)²` from `w₀`. -/
def primal (w₀ : R) : R :=
  (argmin (n := 1) solverFuel (fun w => objective w[0]) (fun w => Tensor.ofFn fun _ => objectiveGrad w[0])
    (Tensor.ofFn fun _ => w₀))[0]

-- AD rules the eventual nested-AD version needs: the gradient of the potential (`ROps.sqrt`,
-- division, products on pairs) inside the Euler loop, the derivative of the loop itself along `w`
-- (a fuel recursion with an `ite` on the value condition `x'₂ ≤ 0`, and the interpolation at the
-- crossing), `Prod.fst`/`Prod.snd`/`Prod.mk`, then the outer `argmin` as in `saddle`.

end NumLeanADGradBench.Particle
