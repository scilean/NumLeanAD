/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `gmm`: Gaussian mixture model log posterior

`cpp/gradbench/evals/gmm.hpp` (ADBench's `gmm.h`): with `Q_k = diag(exp q_k) + L_k` (`L_k` the
strictly lower triangle packed column by column in `l_k`),

`objective = −½ n d log(2π) + Σ_i lse_k(α_k + Σ_j q_kj − ½ ‖Q_k (x_i − μ_k)‖²) − n lse(α) + log Wishart`,

`log Wishart = −Σ_k (½ γ² (‖exp q_k‖² + ‖l_k‖²) − m Σ_j q_kj) + k C`,
`C = (d + m + 1) d (log γ − ½ log 2) − log_gamma_distrib((d + m + 1)/2, d)`.

`log Γ` is needed only at half-integers `(d + m + 1 + 1 − j)/2 ≥ 1`, so it is the finite recurrence
`logGammaHalf` (`Γ(x + 1) = x Γ(x)`, `Γ(1/2) = √π`), a constant of the sizes. The components are
`R^[k + 1]` so that the inner log-sum-exp is `Tensor.logSumExp` (`Tensor.maxEntry`).
-/

namespace NumLeanADGradBench.Gmm

open NumLean NumLeanAD

/-- Entries of the strict lower triangle of a `d × d` matrix. -/
@[inline] def triSize (d : Nat) : Nat := d * (d - 1) / 2

theorem triIdx_lt {d i j : Nat} (hij : i < j) (hj : j < d) :
    i * (2 * d - i - 1) / 2 + (j - i - 1) < triSize d := by
  unfold triSize
  obtain ⟨a, rfl⟩ : ∃ a, d = i + a + 2 := ⟨d - i - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = i + 1 + b := ⟨j - i - 1, by omega⟩
  have h1 : 2 * (i + a + 2) - i - 1 = i + 2 * a + 3 := by omega
  have h2 : i + 1 + b - i - 1 = b := by omega
  have h3 : i + a + 2 - 1 = i + a + 1 := by omega
  rw [h1, h2, h3]
  have hb : b ≤ a := by omega
  have key : i * (i + 2 * a + 3) + 2 * b + 2 ≤ (i + a + 2) * (i + a + 1) := by nlinarith
  generalize i * (i + 2 * a + 3) = P at *
  generalize (i + a + 2) * (i + a + 1) = Q at *
  omega

/-- Position of the entry (row `j`, column `i`), `i < j`, in GradBench's packed strict lower
triangle: column by column, as `Qtimesx` of `gmm.hpp` consumes `l`. -/
@[inline] def triIdx {d : Nat} (i j : Fin d) (h : i.val < j.val) : Fin (triSize d) :=
  ⟨i.val * (2 * d - i.val - 1) / 2 + (j.val - i.val - 1), triIdx_lt h j.isLt⟩

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

-- gmm's entries have expensive forward passes and its loops call primitives, so it runs in tape
-- form: one forward pass per entry or step, the tapes in `TapeStack`s, no closure per entry or step
-- (`docs/performance/gradbench.md`). `sqnorm` is in tape form here only (`kmeans` keeps its in-place
-- `revDerivUpdate`).
attribute [local data_synth 1200] Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule
  forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule
  sqnorm.arg_v.HasRevFDerivUpdate_tape_rule

/-- `log Γ(s/2)` for `s ≥ 1` by `Γ(x + 1) = x Γ(x)`, `Γ(1/2) = √π`, `Γ(1) = 1` (`0` at `s = 0`,
never used). A constant of the sizes, not of the parameters. -/
def logGammaHalf : Nat → R
  | 0 => 0
  | 1 => ROps.log ROps.pi / 2
  | 2 => 0
  | s + 2 => ROps.log ((s : R) / 2) + logGammaHalf s

/-- `log_gamma_distrib (nw/2) d` of `adbench/shared/matrix.h`:
`¼ d (d − 1) log π + Σ_{j=1}^{d} log Γ((nw + 1 − j)/2)`. -/
def logGammaDistrib (nw d : Nat) : R :=
  ((d * (d - 1) : Nat) : R) / 4 * ROps.log ROps.pi + sum d fun j => logGammaHalf (nw - j.val)

/-- `(Q x)_j = exp(q_j) x_j + Σ_{i<j} l_{idx(i,j)} x_i` for one component, given its rows
`qrow = diag(exp q)` and `lrow = l` (`Qtimesx`, which takes pointers to the component's rows):
the cotangents of the pullback are rows, not the parameters of every component. -/
@[autodiff qrow lrow xc (rules := rev fwd tape)]
def qTimesX {d : Nat} (qrow : R^[d]) (lrow : R^[triSize d]) (xc : R^[d]) : R^[d] :=
  Tensor.ofFn fun j =>
    qrow[j] * xc[j] +
      sum j.val fun i =>
        lrow[triIdx (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d) j i.isLt] *
          xc[(⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)]

/-- `main_term[ik]` of point `ix`: `as_ik − ½ ‖Q_ik (x_ix − μ_ik)‖²` with `as = α + Σ_j q_·j`;
`p = (am, ql)`, `am = (as, μ)`, `ql = (diag(exp q), l)`. One argument, so that the pullback
accumulates in place at a projection chain of a loop's variable (E17, not yet for several
arguments). -/
@[autodiff p (rules := rev fwd tape)]
def compTerm {k d n : Nat} (p : (R^[k] × R^[k, d]) × (R^[k, d] × R^[k, triSize d]))
    (x : R^[n, d]) (ix : Fin n) (ik : Fin k) : R :=
  let qrow := Tensor.ofFn fun j : Fin d => p.2.1[ik, j]
  let lrow := Tensor.ofFn fun t : Fin (triSize d) => p.2.2[ik, t]
  let qx := qTimesX qrow lrow (Tensor.ofFn fun j => x[ix, j] - p.1.2[ik, j])
  p.1.1[ik] - sqnorm qx / 2

/-- The log-sum-exp over the components of point `ix` (`lsum` of `gmm.hpp`). -/
@[autodiff p (rules := rev fwd tape)]
def pointTerm {k d n : Nat} (p : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d]))
    (x : R^[n, d]) (ix : Fin n) : R :=
  (Tensor.ofFn fun ik => compTerm p x ix ik).logSumExp

/-- `log_wishart_prior` of `gmm.hpp`; `sumQs = Σ_j q_·j` and `qdiag = diag(exp q)` are computed
once by the objective. Three named arguments (`autodiff` takes up to four). -/
@[autodiff sumQs qdiag l]
def logWishartPrior {k d : Nat} (m : Nat) (gamma : R) (sumQs : R^[k]) (qdiag : R^[k, d])
    (l : R^[k, triSize d]) : R :=
  let nw := d + m + 1
  let C : R := ((nw * d : Nat) : R) * (ROps.log gamma - ROps.log 2 / 2) - logGammaDistrib nw d
  let prior := sum k fun ik =>
    gamma * gamma / 2 *
        (sqnorm (Tensor.ofFn fun j : Fin d => qdiag[ik, j]) +
          sqnorm (Tensor.ofFn fun p : Fin (triSize d) => l[ik, p])) -
      (m : R) * sumQs[ik]
  (k : R) * C - prior

/-- `diag(exp q)` of every component (`Qdiags` of `gmm.hpp`). -/
@[autodiff q]
def expEntries {k d : Nat} (q : R^[k, d]) : R^[k, d] := Tensor.ofFn fun ij => ROps.exp q[ij]

/-- The row sums `Σ_j q_kj` (`sum_qs` of `gmm.hpp`). -/
@[autodiff q]
def rowSums {k d : Nat} (q : R^[k, d]) : R^[k] := Tensor.ofFn fun ik => sum d fun j => q[ik, j]

/-- `slse` of `gmm.hpp`: the sum of the points' log-sum-exp terms. -/
@[autodiff p]
def sumPoints {k d n : Nat} (p : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d]))
    (x : R^[n, d]) : R :=
  sum n fun ix => pointTerm p x ix

/-- GradBench `gmm/objective`: the log posterior of the mixture with a Wishart prior. The
differentiated inputs are `alpha`, `mu`, `q`, `l`; `x`, `m`, `gamma` are data. `diag(exp q)` and
the row sums of `q` are computed once and shared by the points and the prior. -/
@[autodiff alpha mu q l (rules := rev)]
def objective {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, triSize d])
    (x : R^[n, d]) (m : Nat) (gamma : R) : R :=
  let qdiag := expEntries q
  let sumQs := rowSums q
  let constant : R := -((n * d : Nat) : R) / 2 * ROps.log (2 * ROps.pi)
  let slse := sumPoints ((alpha + sumQs, mu), (qdiag, l)) x
  constant + slse - (n : R) * alpha.logSumExp + logWishartPrior m gamma sumQs qdiag l

/-- The parameters of the mixture as one product: `((alpha, mu), (q, l))`. -/
abbrev Params (R : Type) [RealModelOps R Rs] (d k : Nat) : Type :=
  (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d])

/-- GradBench `gmm/jacobian`: the gradient of `objective` with respect to `((alpha, mu), (q, l))`. -/
def jacobian {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, triSize d])
    (x : R^[n, d]) (m : Nat) (gamma : R) : Params (Rs := Rs) R d k :=
  let g := ∇! (α := alpha) (μ := mu) (q' := q) (l' := l), objective α μ q' l' x m gamma
  ((g.1, g.2.1), g.2.2)

-- The synthesized program: the four `let` values call their programs (`sumPoints.revDeriv` holds
-- the stack of the points' tapes), the log-sum-exp of `alpha` pulls back as `softmax`.
/--
info: @[irreducible] def NumLeanADGradBench.Gmm.objective.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {d k n : ℕ} →
      R^[k + 1] →
        R^[k + 1, d] →
          R^[k + 1, d] →
            R^[k + 1, triSize d] →
              R^[n, d] → ℕ → R → R × (R → R^[k + 1] × R^[k + 1, d] × R^[k + 1, d] × R^[k + 1, triSize d]) :=
fun {R Rs} [RealModelOps R Rs] {d k n} alpha mu q l x m gamma =>
  let y₁ := (mu, q, l);
  let x₁ := y₁.2;
  let x₁ := x₁.1;
  let x_1 := expEntries.revDerivUpdate x₁;
  let w := x_1.1;
  let dF := x_1.2;
  let x₁ := (mu, q, l);
  let x₁ := x₁.2;
  let x₁ := x₁.1;
  let x_2 := rowSums.revDerivUpdate x₁;
  let w_1 := x_2.1;
  let dF_1 := x_2.2;
  let y₁ := -↑(n * d) / 2 * ROps.log (2 * ROps.pi);
  let x₁ := alpha;
  let y₁_1 := x₁ + w_1;
  let x₁ := (mu, q, l);
  let x₁_1 := x₁.1;
  let x₁ := x₁.2;
  let x₁ := x₁.2;
  let x := sumPoints.revDeriv ((y₁_1, x₁_1), w, x₁) x;
  let w_2 := x.1;
  let dF_2 := x.2;
  let y₁ := y₁ + w_2;
  let y₁_2 := ↑n;
  let x₁ := alpha;
  let y₁_3 := x₁.logSumExp;
  let y₁_4 := y₁_2 * y₁_3;
  let y₁ := y₁ - y₁_4;
  let x₁_2 := (mu, q, l);
  let x₁_3 := x₁_2.2;
  let x₁_4 := x₁_3.2;
  let x := logWishartPrior.revDerivUpdate m gamma w_1 w x₁_4;
  let w := x.1;
  let dF_3 := x.2;
  let y₁ := y₁ + w;
  (y₁, fun dy =>
    let dy_1 := -dy;
    let dy₁ := y₁_2 * dy_1;
    let dz := dy₁ • x₁.softmax;
    let da := dF_3 dy (0, 0, 0);
    let dx₁₂₂ := da.1;
    let dx₂₁ := da.2.1;
    let dx₂₂₂₂₂ := da.2.2;
    let da := dF_2 dy;
    let dy := da.1;
    let dy_2 := dy.1;
    let dz_1 := dy.2;
    let dz_2 := da.2;
    let dy := dz_2.1;
    let dz_3 := dz_2.2;
    let dx₂₂₁ := dz + dy_2;
    let dx₁₂ := dx₁₂₂ + dy_2;
    let dx₂₁ := dx₂₁ + dy;
    let dx₂₂₂₂₂ := dx₂₂₂₂₂ + dz_3;
    let dx₂₂₂₁ := dF_1 dx₁₂ 0;
    have dx₂₂₁_1 := dF dx₂₁ dx₂₂₂₁;
    (dx₂₂₁, dz_1, dx₂₂₁_1, dx₂₂₂₂₂))
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print objective.revDeriv

end NumLeanADGradBench.Gmm
