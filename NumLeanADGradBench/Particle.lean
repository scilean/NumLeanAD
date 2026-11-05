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
`ff`, `fr`, `rf`, `rr` are the modes of the two derivatives.

The branch of the loop is on a value, so the loop is not differentiable as it stands. As in `kmeans`,
the discrete decision is taken on the primal (`crossing`: the number of steps before the particle
crosses the axis) and the smooth function with that decision fixed is differentiated: `eulerR` and
`eulerF` are recursions on the number of steps, which `autodiff` differentiates by induction, the
inner `∇ₓ p` having unfolded to arithmetic.
-/

namespace NumLeanADGradBench.Particle

open NumLean NumLeanAD GradientDescent

variable {R Rs : Type} [RealModelOps R Rs]

/-- The potential of one charge at `(cx, cy)`. -/
@[ad_inline] def charge (cx cy : R) (x : R × R) : R :=
  1 / ROps.sqrt ((x.1 - cx) * (x.1 - cx) + (x.2 - cy) * (x.2 - cy))

-- The side conditions, up to the second order, are `≠ 0` of a denominator or a radicand, stated by the
-- engine over the `let` variables of the telescope (E22) and so of no fixed shape. `hr` says what they
-- need, and only ever at them; the iterates of the eval stay off the charges and off `ẋ₁ = 0`.

/-- The potential `p(x; w) = Σ_c 1/‖x − c‖`. -/
@[autodiff x
  (disch := intros; exact Scalar.ne_zero_of_pos (hr _))
  (assuming := (hr : ∀ r : R, 0 < r))
  (reducible := true)]
def potential (w : R) (x : R × R) : R := charge 10 (10 - w) x + charge 10 0 x

/-- The acceleration `−∇ₓ p`, the gradient in reverse mode; a primitive in `(w, x)`, differentiated
with the inner gradient unfolded to arithmetic. -/
@[autodiff w x
  (conv := simp only [accelR, potential.revDeriv]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])
  (disch := intros; exact Scalar.ne_zero_of_pos (hr _))
  (assuming := (hr : ∀ r : R, 0 < r))]
def accelR (w : R) (x : R × R) : R × R :=
  let g := (potential.revDeriv w x).2 1
  (-g.1, -g.2)

/-- The acceleration `−∇ₓ p`, the gradient in forward mode: one pass per coordinate. -/
@[autodiff w x
  (conv := simp only [accelF, potential.fwdDeriv]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])
  (disch := intros; exact Scalar.ne_zero_of_pos (hr _))
  (assuming := (hr : ∀ r : R, 0 < r))]
def accelF (w : R) (x : R × R) : R × R :=
  (-(potential.fwdDeriv w x (1, 0)).2, -(potential.fwdDeriv w x (0, 1)).2)

/-- The Euler state `(x, ẋ)`. -/
abbrev State (R : Type) := (R × R) × (R × R)

/-- `x ← x + Δt ẋ`, `Δt = 0.1`. -/
@[ad_inline] def advance (s : State R) : R × R := (s.1.1 + 0.1 * s.2.1, s.1.2 + 0.1 * s.2.2)

/-- `ẋ ← ẋ + Δt ẍ`. -/
@[ad_inline] def kick (a : R × R) (s : State R) : R × R := (s.2.1 + 0.1 * a.1, s.2.2 + 0.1 * a.2)

/-- `x_f₀²` from the crossing `x'` of the `x`-axis and the velocity `v` before it. -/
@[ad_inline] def finish (s : State R) : R :=
  let xf := s.1.1 + -s.1.2 / s.2.2 * s.2.1
  xf * xf

/-- The loop's value after `n` more steps from `p = (w, s)`, then the crossing, the gradient in reverse mode. -/
@[autodiff p
  (disch := intros; exact Scalar.ne_zero_of_pos (hr _))
  (assuming := (hr : ∀ r : R, 0 < r))]
def eulerR : (n : Nat) → (p : R × State R) → R
  | 0, p => finish (advance p.2, p.2.2)
  | n + 1, p => eulerR n (p.1, advance p.2, kick (accelR p.1 p.2.1) p.2)

/-- The same, the gradient in forward mode. -/
@[autodiff p
  (disch := intros; exact Scalar.ne_zero_of_pos (hr _))
  (assuming := (hr : ∀ r : R, 0 < r))]
def eulerF : (n : Nat) → (p : R × State R) → R
  | 0, p => finish (advance p.2, p.2.2)
  | n + 1, p => eulerF n (p.1, advance p.2, kick (accelF p.1 p.2.1) p.2)

/-- The start `(x, ẋ) = ((0, 8), (0.75, 0))`. -/
def start : State R := ((0, 8), (0.75, 0))

/-- The iteration bound of the outer descent (never reached here). -/
def solverFuel : Nat := 100000000

/-- The iteration bound of the Euler loop (the reference's `while` has none; never reached here). -/
def fuel : Nat := 100000000

/-- The number of steps before the crossing, from the primal. -/
def crossing (accel : R → R × R → R × R) (w : R) : Nat → State R → Nat → Nat
  | 0, _, n => n
  | fuel + 1, s, n =>
    let x' := advance s
    if x'.2 ≤ 0 then n else crossing accel w fuel (x', kick (accel w s.1) s) (n + 1)

/-- The primal over the two modes: `argmin_w x_f₀(w)²` from `w₀`, the first letter of the eval's
function the argmin's, along `w`; the second the Euler loop's, of `∇ₓ p`. `steps w` is the decision
the value `f` and the derivative `g` take at `w`. -/
def solve (steps : R → Nat) (f : Nat → R × State R → R) (g : Nat → R × State R → R) (w₀ : R) : R :=
  (GradientDescent.argmin (n := 1) solverFuel
    (fun w => f (steps w[0]) (w[0], start))
    (fun w => Tensor.ofFn fun _ => g (steps w[0]) (w[0], start))
    (Tensor.ofFn fun _ => w₀))[0]

/-- GradBench `particle/ff`. -/
def ff (w₀ : R) : R :=
  solve (crossing accelF · fuel start 0) eulerF (fun n p => (eulerF.fwdDeriv n p (1, 0)).2) w₀

/-- GradBench `particle/fr`. -/
def fr (w₀ : R) : R :=
  solve (crossing accelR · fuel start 0) eulerR (fun n p => (eulerR.fwdDeriv n p (1, 0)).2) w₀

/-- GradBench `particle/rf`. -/
def rf (w₀ : R) : R :=
  solve (crossing accelF · fuel start 0) eulerF (fun n p => ((eulerF.revDeriv n p).2 1).1) w₀

/-- GradBench `particle/rr`. -/
def rr (w₀ : R) : R :=
  solve (crossing accelR · fuel start 0) eulerR (fun n p => ((eulerR.revDeriv n p).2 1).1) w₀

/-- The primal the tests pin: `rr`. -/
def primal (w₀ : R) : R := rr w₀

end NumLeanADGradBench.Particle
