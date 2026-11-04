module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `ode`: an ODE solved by RK4

`y' = f(x, y)` with `f(x, y)_0 = x_0`, `f(x, y)_i = x_i y_{i−1}`, from `y(0) = 0` to `t = 2` in `s`
steps of RK4, `h = 2/s`; the output is the final `y` (`evals/ode/README.md`,
`cpp/gradbench/evals/ode.hpp`). Each stage is a `Tensor.ofFn`; the `s` steps are a `Fin.foldl`
whose body ignores the step index.

The gradient is of the last component of the final `y` with respect to `x`. `odeFun` and
`rk4Step` are AD primitives (`autodiff`, `NumLeanAD/NumLean/Autodiff.lean`): the engine
differentiates each once, as a function of `(x, y)`, and the fold's body applies the `rk4Step` rule
(one call of `rk4Step.revDeriv` per step, the four stages shared inside it) instead of unfolding
the stages into the fold, where their `let`s could not be taken.
-/

namespace NumLeanADGradBench.Ode

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

/-- The right-hand side `z_0 = x_0`, `z_i = x_i y_{i−1}`. The branch is on the index only (an `ite`,
so that the engine's `ite` rule applies; the index `i − 1` is in range for every `i`). -/
def odeFun {n : Nat} (x y : R^[n]) : R^[n] :=
  Tensor.ofFn fun i =>
    if i.val = 0 then x[i] else x[i] * y[(⟨i.val - 1, by omega⟩ : Fin n)]

autodiff odeFun in x y

/-- One RK4 step of size `h` from `y`: the stages are tensor sums and scalings (`y + (h / 2) • k1`),
not entrywise `ofFn`s (the engine cannot take the `let`s of the stages when their bodies are
`ofFn`s, `ai/notes/numlean_gaps.md`, E10), and the step fractions are the constants `h / 2`,
`h / 6` (not `h * k / 2`: a division of the differentiated quantity by a numeral leaves a side
condition `2 ≠ 0` that the engine's discharger cannot see, E9). -/
def rk4Step {n : Nat} (x : R^[n]) (h : R) (y : R^[n]) : R^[n] :=
  let k1 := odeFun x y
  let k2 := odeFun x (y + (h / 2) • k1)
  let k3 := odeFun x (y + (h / 2) • k2)
  let k4 := odeFun x (y + h • k3)
  y + (h / 6) • (k1 + (2 : R) • k2 + (2 : R) • k3 + k4)

autodiff rk4Step in x y

/-- GradBench `ode/primal`: `s` RK4 steps of size `2/s` from `y = 0`. -/
def primal {n : Nat} (x : R^[n]) (s : Nat) : R^[n] :=
  let h : R := 2 / (s : R)
  Fin.foldl s (fun y _ => rk4Step x h y) (Tensor.replicate 0)

-- AD rules the gradient needs: `Fin.foldl` with tensor state `R^[n]` (the tape of `s` steps),
-- `rk4Step` (its `autodiff` rule, through `odeFun`'s), `Tensor.replicate` (constant), `getElem`
-- (the last component), division by a constant.

/-- GradBench `ode/gradient`: `∇_x y_{n}(2)`, the gradient of the last component of the final `y`,
synthesized through the `rk4Step` rule. -/
def gradient {n : Nat} (x : R^[n + 1]) (s : Nat) : R^[n + 1] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => (primal (Rs := Rs) x s)[(⟨n, by omega⟩ : Fin (n + 1))]) x).2 1
  rewrite_by
    dsimp only [primal]
    simp -zeta only [revFDeriv_simproc, ops_simp]

-- The synthesized program: the fold's body calls `rk4Step.revDeriv` once per step (the stages
-- are inside it, shared), the final read `a[n]` seeds the pullback with a one-hot.
/--
info: @[expose] def NumLeanADGradBench.Ode.gradient : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n + 1] → ℕ → R^[n + 1] :=
fun {R Rs} [RealModelOps R Rs] {n} x s =>
  (have y₁ := Tensor.replicate 0;
      have x :=
        Fin.foldl s
          (fun adf i =>
            have a := adf.1;
            have df := adf.2;
            have x := rk4Step.revDeriv x (2 / ↑s) a;
            have w := x.1;
            have dF := x.2;
            (w, fun da dx =>
              have x := dF da;
              have da := x.1;
              have db := x.2;
              have dv₁ := dx + da;
              have dv₂ := db;
              have x := df dv₂ dv₁;
              have da := x.1;
              have dx := x.2;
              (da, dx)))
          (y₁, fun da dx => (da, dx));
      have a := x.1;
      have df := x.2;
      have x₁ := a[⟨n, ⋯⟩];
      (x₁, fun dy =>
        have dy := Tensor.set 0 ⟨n, ⋯⟩ dy;
        have x := df dy 0;
        have dx := x.2;
        dx)).2
    1
-/
#guard_msgs in
#print gradient

end NumLeanADGradBench.Ode
