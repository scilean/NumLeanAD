module

public import NumLeanADGradBench.Common
public import NumLeanADGradBench.Lse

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
`R^[k + 1]` so that the inner log-sum-exp is `Lse.primal` (`Tensor.maxEntry`).
-/

namespace NumLeanADGradBench.Gmm

open NumLean NumLeanAD

/-- Entries of the strict lower triangle of a `d × d` matrix. -/
def triSize (d : Nat) : Nat := d * (d - 1) / 2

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
def triIdx {d : Nat} (i j : Fin d) (h : i.val < j.val) : Fin (triSize d) :=
  ⟨i.val * (2 * d - i.val - 1) / 2 + (j.val - i.val - 1), triIdx_lt h j.isLt⟩

variable {R Rs : Type} [RealModelOps R Rs]

-- gmm's entries have expensive forward passes and its loops call primitives, so it runs in tape
-- form: one forward pass per entry or step, the tapes in `TapeStack`s, no closure per entry or step
-- (`benchmarks/GRADBENCH.md`). `sqnorm` is in tape form here only (`kmeans` keeps its in-place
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

/-- `(Q x)_j = exp(q_j) x_j + Σ_{i<j} l_{idx(i,j)} x_i` for component `ik` (`Qtimesx`); `ql` is the
pair `(diag(exp q), l)` of all components, the shape `sumPoints` passes down. -/
def qTimesX {k d : Nat} (ql : R^[k, d] × R^[k, triSize d]) (ik : Fin k) (xc : R^[d]) : R^[d] :=
  Tensor.ofFn fun j =>
    ql.1[ik, j] * xc[j] +
      sum j.val fun i =>
        ql.2[ik, triIdx (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d) j i.isLt] *
          xc[(⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)]

autodiff qTimesX in ql xc
  (conv := simp -zeta only [qTimesX, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])
  (rules := rev fwd tape)

/-- `main_term[ik]` of point `ix`: `as_ik − ½ ‖Q_ik (x_ix − μ_ik)‖²` with `as = α + Σ_j q_·j`;
`p = (am, ql)`, `am = (as, μ)`, `ql = (diag(exp q), l)`. One argument, so that the pullback
accumulates in place at a projection chain of a loop's variable (E17). -/
def compTerm {k d n : Nat} (p : (R^[k] × R^[k, d]) × (R^[k, d] × R^[k, triSize d]))
    (x : R^[n, d]) (ix : Fin n) (ik : Fin k) : R :=
  let qx := qTimesX p.2 ik (Tensor.ofFn fun j => x[ix, j] - p.1.2[ik, j])
  p.1.1[ik] - sqnorm qx / 2

autodiff compTerm in p (rules := rev fwd tape)

/-- The log-sum-exp over the components of point `ix` (`lsum` of `gmm.hpp`). -/
def pointTerm {k d n : Nat} (p : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d]))
    (x : R^[n, d]) (ix : Fin n) : R :=
  Lse.primal (Tensor.ofFn fun ik => compTerm p x ix ik)

autodiff pointTerm in p
  (conv := simp -zeta only [pointTerm, Lse.primal]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])
  (rules := rev fwd tape)

/-- `log_wishart_prior` of `gmm.hpp`; `sumQs = Σ_j q_·j` and `qdiag = diag(exp q)` are computed
once by the objective. Three named arguments (`autodiff` takes up to four). -/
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

autodiff logWishartPrior in sumQs qdiag l
  (conv := simp -zeta only [logWishartPrior, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])

/-- `diag(exp q)` of every component (`Qdiags` of `gmm.hpp`). -/
def expEntries {k d : Nat} (q : R^[k, d]) : R^[k, d] := Tensor.ofFn fun ij => ROps.exp q[ij]

autodiff expEntries in q

/-- The row sums `Σ_j q_kj` (`sum_qs` of `gmm.hpp`). -/
def rowSums {k d : Nat} (q : R^[k, d]) : R^[k] := Tensor.ofFn fun ik => sum d fun j => q[ik, j]

autodiff rowSums in q
  (conv := simp -zeta only [rowSums, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])

/-- `slse` of `gmm.hpp`: the sum of the points' log-sum-exp terms. -/
def sumPoints {k d n : Nat} (p : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d]))
    (x : R^[n, d]) : R :=
  sum n fun ix => pointTerm p x ix

autodiff sumPoints in p
  (conv := simp -zeta only [sumPoints, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])

/-- GradBench `gmm/objective`: the log posterior of the mixture with a Wishart prior. The
differentiated inputs are `alpha`, `mu`, `q`, `l`; `x`, `m`, `gamma` are data. `diag(exp q)` and
the row sums of `q` are computed once and shared by the points and the prior; every `let` value
is an AD primitive (a `let` whose continuation holds a loop reading the variable is E10,
`ai/notes/numlean_gaps.md`). -/
def objective {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, triSize d])
    (x : R^[n, d]) (m : Nat) (gamma : R) : R :=
  let qdiag := expEntries q
  let sumQs := rowSums q
  let constant : R := -((n * d : Nat) : R) / 2 * ROps.log (2 * ROps.pi)
  let slse := sumPoints ((alpha + sumQs, mu), (qdiag, l)) x
  constant + slse - (n : R) * Lse.primal alpha + logWishartPrior m gamma sumQs qdiag l

-- AD rules the jacobian (w.r.t. `alpha`, `mu`, `q`, `l`) needs: `expEntries`, `rowSums`,
-- `sumPoints` and `logWishartPrior` (their `autodiff` rules; inside them `pointTerm`, `compTerm`,
-- `qTimesX`, `sqnorm`, `Tensor.ofFn` at a pair index, `getElem`, `sum`, `ROps.exp`), `let`,
-- `Tensor.logSumExp` through `Lse.primal`, `HMul.hMul`, `HSub.hSub`, `HAdd.hAdd`, `Prod.mk`;
-- `logGammaHalf`/`logGammaDistrib` and `ROps.pi` are constants.

/-- The parameters of the mixture as one product: `((alpha, mu), (q, l))`. -/
abbrev Params (R : Type) [RealModelOps R Rs] (d k : Nat) : Type :=
  (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d])

/-- GradBench `gmm/jacobian`: the gradient of `objective` with respect to `((alpha, mu), (q, l))`,
synthesized through the rules of the four `let` values (`sumPoints.revDeriv` holds the stack of
the points' tapes). -/
def jacobian {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, triSize d])
    (x : R^[n, d]) (m : Nat) (gamma : R) : Params (Rs := Rs) R d k :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun p : Params (Rs := Rs) R d k =>
      objective (Rs := Rs) p.1.1 p.1.2 p.2.1 p.2.2 x m gamma) ((alpha, mu), (q, l))).2 1
  rewrite_by
    simp -zeta only [objective, Lse.primal]
    simp -zeta only [revFDeriv_simproc, ops_simp]

-- The synthesized program: the four `let` values call their programs (`expEntries` and `rowSums`
-- at a projection chain of the variable, so their accumulating `revDerivUpdate` writes the
-- cotangent of `q` in place, E17; `sumPoints`, `logWishartPrior` their `revDeriv`), the
-- log-sum-exp of `alpha` pulls back as `softmax`, and the pullback routes the cotangents to
-- `((alpha, mu), (q, l))`.
/--
info: @[expose] def NumLeanADGradBench.Gmm.jacobian : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {d k n : ℕ} → R^[k + 1] → R^[k + 1, d] → R^[k + 1, d] → R^[k + 1, triSize d] → R^[n, d] → ℕ → R → Params R d k :=
fun {R Rs} [RealModelOps R Rs] {d k n} alpha mu q l x m gamma =>
  (have y₁ := (q, l);
      have x₁ := y₁.1;
      have x_1 := expEntries.revDerivUpdate x₁;
      have w := x_1.1;
      have dF := x_1.2;
      have x₁ := (q, l);
      have x₁ := x₁.1;
      have x_2 := rowSums.revDerivUpdate x₁;
      have w_1 := x_2.1;
      have dF_1 := x_2.2;
      have y₁ := -↑(n * d) / 2 * ROps.log (2 * ROps.pi);
      have x₁ := (alpha, mu);
      have x₁_1 := x₁.1;
      have y₁_1 := x₁_1 + w_1;
      have x₁ := x₁.2;
      have x₁_2 := (q, l);
      have x₁_3 := x₁_2.2;
      have x := sumPoints.revDeriv ((y₁_1, x₁), w, x₁_3) x;
      have w_2 := x.1;
      have dF_2 := x.2;
      have y₁ := y₁ + w_2;
      have y₁_2 := ↑n;
      have x₁ := (alpha, mu);
      have x₁ := x₁.1;
      have y₁_3 := x₁.logSumExp;
      have y₁_4 := y₁_2 * y₁_3;
      have y₁ := y₁ - y₁_4;
      have x₁_4 := (q, l);
      have x₁_5 := x₁_4.2;
      have x := logWishartPrior.revDeriv m gamma w_1 w x₁_5;
      have w := x.1;
      have dF_3 := x.2;
      have y₁ := y₁ + w;
      (y₁, fun dy =>
        have dy_1 := -dy;
        have dy₁ := y₁_2 * dy_1;
        have dz := dy₁ • x₁.softmax;
        have x := dF_3 dy;
        have da := x.1;
        have dbc := x.2;
        have db := dbc.1;
        have dc := dbc.2;
        have da_1 := dF_2 dy;
        have dy := da_1.1;
        have dz_1 := da_1.2;
        have dy_2 := dy.1;
        have dz_2 := dy.2;
        have dx₂₂₂₁₁ := dz + dy_2;
        have dx₂₁ := da + dy_2;
        have dy := dz_1.1;
        have dz := dz_1.2;
        have dx₂₂₁ := db + dy;
        have dx₂₂₂₂₂ := dc + dz;
        have dx₂₂₁_1 := dF_1 dx₂₁ 0;
        have dx₂₁ := dF dx₂₂₁ dx₂₂₁_1;
        ((dx₂₂₂₁₁, dz_2), dx₂₁, dx₂₂₂₂₂))).2
    1
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print jacobian

end NumLeanADGradBench.Gmm
