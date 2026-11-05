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
`ff`, `fr`, `rf`, `rr` are the modes of the two derivatives (below).
-/

namespace NumLeanADGradBench.Particle

open NumLean NumLeanAD GradientDescent

variable {R Rs : Type} [RealModelOps R Rs]

/-- The potential of one charge at `(cx, cy)`. -/
def charge (cx cy : R) (x : R × R) : R :=
  1 / ROps.sqrt ((x.1 - cx) * (x.1 - cx) + (x.2 - cy) * (x.2 - cy))

/-- The potential `p(x; w) = Σ_c 1/‖x − c‖`. -/
def potential (w : R) (x : R × R) : R := charge 10 (10 - w) x + charge 10 0 x

-- The side conditions, up to the second order, are `≠ 0` of a denominator or a radicand, stated by the
-- engine over the `let` variables of the telescope (E22) and so of no fixed shape. `hr` says what they
-- need, and only ever at them; the iterates of the eval stay off the charges and off `ẋ₁ = 0`.

/-- `∇ₓ p`, reverse mode, synthesized. -/
def gradR (w : R) (x : R × R) : R × R :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hr : ∀ r : R, 0 < r) (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => potential w x) x).2 1
  rewrite_by
    simp -zeta only [potential, charge]
    simp -zeta (disch := (intros; exact Scalar.ne_zero_of_pos (hr _))) only [revFDeriv_simproc, ops_simp]

/-- The directional derivative of `p` in `x`, forward mode, synthesized. -/
def dirF (w : R) (x dx : R × R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hr : ∀ r : R, 0 < r) (_ : RCLike R := rclikeOfOps R) in
    (fwdFDeriv R (fun x => potential w x) x dx).2
  rewrite_by
    simp -zeta only [potential, charge]
    simp -zeta (disch := (intros; exact Scalar.ne_zero_of_pos (hr _))) only [fwdFDeriv_simproc, ops_simp]

/-- The acceleration `−∇ₓ p`, the gradient in reverse mode. -/
def accelR (w : R) (x : R × R) : R × R := let g := gradR w x; (-g.1, -g.2)

/-- The acceleration `−∇ₓ p`, the gradient in forward mode: one pass per coordinate. -/
def accelF (w : R) (x : R × R) : R × R := (-dirF w x (1, 0), -dirF w x (0, 1))

/-- The Euler state `(x, ẋ)`. -/
abbrev State (R : Type) := (R × R) × (R × R)

/-- The Euler step `Δt`. -/
def dt : R := 0.1

/-- The iteration bound of the Euler loop (the reference's `while` has none; never reached here). -/
def eulerFuel : Nat := 100000000

/-- The iteration bound of the outer descent (never reached here). -/
def solverFuel : Nat := 100000000

/-- `x ← x + Δt ẋ`. -/
def advance (s : (R × R) × (R × R)) : R × R := (s.1.1 + 0.1 * s.2.1, s.1.2 + 0.1 * s.2.2)

/-- `ẋ ← ẋ + Δt ẍ`, the gradient in reverse mode. -/
def kickR (w : R) (s : (R × R) × (R × R)) : R × R :=
  let a := accelR w s.1; (s.2.1 + 0.1 * a.1, s.2.2 + 0.1 * a.2)

/-- `ẋ ← ẋ + Δt ẍ`, the gradient in forward mode. -/
def kickF (w : R) (s : (R × R) × (R × R)) : R × R :=
  let a := accelF w s.1; (s.2.1 + 0.1 * a.1, s.2.2 + 0.1 * a.2)

/-- `x_f₀²` from the crossing `x'` of the `x`-axis and the velocity `v` before it. -/
def finish (s : (R × R) × (R × R)) : R :=
  let xf := s.1.1 + -s.1.2 / s.2.2 * s.2.1
  xf * xf

/-! The derivatives of the step along `(w, s)`: nested AD, the outer pass differentiating the inner
gradient, which has unfolded to arithmetic. -/

/-- Forward mode over the reverse-mode gradient. -/
def kickRfwd (p dp : R × ((R × R) × (R × R))) : (R × R) × (R × R) :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hr : ∀ r : R, 0 < r) (_ : RCLike R := rclikeOfOps R) in
    fwdFDeriv R (fun p : R × ((R × R) × (R × R)) => kickR p.1 p.2) p dp
  rewrite_by
    simp only [kickR, accelR, gradR]
    simp -zeta (disch := (intros; exact Scalar.ne_zero_of_pos (hr _))) only [fwdFDeriv_simproc, ops_simp]

/-- Forward mode over the forward-mode gradient. -/
def kickFfwd (p dp : R × ((R × R) × (R × R))) : (R × R) × (R × R) :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hr : ∀ r : R, 0 < r) (_ : RCLike R := rclikeOfOps R) in
    fwdFDeriv R (fun p : R × ((R × R) × (R × R)) => kickF p.1 p.2) p dp
  rewrite_by
    simp only [kickF, accelF, dirF]
    simp -zeta (disch := (intros; exact Scalar.ne_zero_of_pos (hr _))) only [fwdFDeriv_simproc, ops_simp]

/-- Reverse mode over the reverse-mode gradient. -/
def kickRrev (p : R × ((R × R) × (R × R))) (dz : R × R) : R × ((R × R) × (R × R)) :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hr : ∀ r : R, 0 < r) (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun p : R × ((R × R) × (R × R)) => kickR p.1 p.2) p).2 dz
  rewrite_by
    simp only [kickR, accelR, gradR]
    simp -zeta (disch := (intros; exact Scalar.ne_zero_of_pos (hr _))) only [revFDeriv_simproc, ops_simp]

/-- Reverse mode over the forward-mode gradient. -/
def kickFrev (p : R × ((R × R) × (R × R))) (dz : R × R) : R × ((R × R) × (R × R)) :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hr : ∀ r : R, 0 < r) (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun p : R × ((R × R) × (R × R)) => kickF p.1 p.2) p).2 dz
  rewrite_by
    simp only [kickF, accelF, dirF]
    simp -zeta (disch := (intros; exact Scalar.ne_zero_of_pos (hr _))) only [revFDeriv_simproc, ops_simp]

/-- `advance`, forward mode. -/
def advanceFwd (s ds : (R × R) × (R × R)) : (R × R) × (R × R) :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    fwdFDeriv R (fun s : (R × R) × (R × R) => advance s) s ds
  rewrite_by
    simp -zeta only [advance]
    simp -zeta only [fwdFDeriv_simproc, ops_simp]

/-- `advance`, reverse mode. -/
def advanceRev (s : (R × R) × (R × R)) (dz : R × R) : (R × R) × (R × R) :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun s : (R × R) × (R × R) => advance s) s).2 dz
  rewrite_by
    simp -zeta only [advance]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- `finish`, forward mode. -/
def finishFwd (s ds : (R × R) × (R × R)) : R × R :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hr : ∀ r : R, 0 < r) (_ : RCLike R := rclikeOfOps R) in
    fwdFDeriv R (fun s : (R × R) × (R × R) => finish s) s ds
  rewrite_by
    simp -zeta only [finish]
    simp -zeta (disch := (intros; exact Scalar.ne_zero_of_pos (hr _))) only [fwdFDeriv_simproc, ops_simp]

/-- `finish`, reverse mode. -/
def finishRev (s : (R × R) × (R × R)) (dz : R) : (R × R) × (R × R) :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hr : ∀ r : R, 0 < r) (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun s : (R × R) × (R × R) => finish s) s).2 dz
  rewrite_by
    simp -zeta only [finish]
    simp -zeta (disch := (intros; exact Scalar.ne_zero_of_pos (hr _))) only [revFDeriv_simproc, ops_simp]

/-! The Euler loop. The steps above are synthesized; the driver is written out, the loop being a
recursion that branches on a value, which no rule covers (`ai/notes/numlean_gaps.md`, G10). -/

/-- The Euler loop's value, over the velocity update. -/
def euler (kick : R → (R × R) × (R × R) → R × R) (w : R) :
    Nat → (R × R) × (R × R) → R
  | 0, _ => 0
  | fuel + 1, s =>
    let x' := advance s
    if x'.2 ≤ 0 then finish (x', s.2)
    else euler kick w fuel (x', kick w s)

/-- The derivative of the Euler loop along `w`, forward mode, over `kickD`. -/
def eulerFwd (kickD : R × ((R × R) × (R × R)) → R × ((R × R) × (R × R)) → (R × R) × (R × R))
    (w : R) : Nat → (R × R) × (R × R) → (R × R) × (R × R) → R
  | 0, _, _ => 0
  | fuel + 1, s, ds =>
    let xd := advanceFwd s ds
    if xd.1.2 ≤ 0 then (finishFwd (xd.1, s.2) (xd.2, ds.2)).2
    else
      let vd := kickD (w, s) (1, ds)
      eulerFwd kickD w fuel (xd.1, vd.1) (xd.2, vd.2)

/-- The Euler loop's value and the pullback of its seed to `(dw, ds)`, reverse mode, over `kick` and
its `kickB`. -/
def eulerRev (kick : R → (R × R) × (R × R) → R × R)
    (kickB : R × ((R × R) × (R × R)) → R × R → R × ((R × R) × (R × R))) (w : R) :
    Nat → (R × R) × (R × R) → R × (R → R × ((R × R) × (R × R)))
  | 0, _ => (0, fun _ => (0, 0))
  | fuel + 1, s =>
    let x' := advance s
    if x'.2 ≤ 0 then
      (finish (x', s.2), fun d =>
        let ds' := finishRev (x', s.2) d
        (0, advanceRev s ds'.1 + (0, ds'.2)))
    else
      let vk := eulerRev kick kickB w fuel (x', kick w s)
      (vk.1, fun d =>
        let dk := vk.2 d
        let dkick := kickB (w, s) dk.2.2
        (dk.1 + dkick.1, advanceRev s dk.2.1 + dkick.2))

/-- `d/dw x_f₀²`, forward mode along `w`. -/
def gradFwd (kickD : R × ((R × R) × (R × R)) → R × ((R × R) × (R × R)) → (R × R) × (R × R))
    (w : R) : R :=
  eulerFwd kickD w eulerFuel ((0, 8), (0.75, 0)) 0

/-- `d/dw x_f₀²`, reverse mode from the seed `1`. -/
def gradRev (kick : R → (R × R) × (R × R) → R × R)
    (kickB : R × ((R × R) × (R × R)) → R × R → R × ((R × R) × (R × R))) (w : R) : R :=
  ((eulerRev kick kickB w eulerFuel ((0, 8), (0.75, 0))).2 1).1

/-! The primal, over the two modes: the first letter the argmin's, along `w`; the second the Euler
loop's, of `∇ₓ p`. -/

/-- `argmin_w x_f₀(w)²` from `w₀`, with the value over `kick` and the derivative `g`. -/
def solve (kick : R → (R × R) × (R × R) → R × R) (g : R → R) (w₀ : R) : R :=
  (argmin (n := 1) solverFuel (fun w => euler kick w[0] eulerFuel ((0, 8), (0.75, 0)))
    (fun w => Tensor.ofFn fun _ => g w[0]) (Tensor.ofFn fun _ => w₀))[0]

/-- GradBench `particle/ff`. -/
def ff (w₀ : R) : R := solve kickF (gradFwd kickFfwd) w₀

/-- GradBench `particle/fr`. -/
def fr (w₀ : R) : R := solve kickR (gradFwd kickRfwd) w₀

/-- GradBench `particle/rf`. -/
def rf (w₀ : R) : R := solve kickF (gradRev kickF kickFrev) w₀

/-- GradBench `particle/rr`. -/
def rr (w₀ : R) : R := solve kickR (gradRev kickR kickRrev) w₀

/-- The primal the tests pin: `rr`. -/
def primal (w₀ : R) : R := rr w₀

end NumLeanADGradBench.Particle
