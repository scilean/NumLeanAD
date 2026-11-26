/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common
public import NumLeanADGradBench.Kernel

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

/-- GradBench's packed strict lower triangle of a `d × d` matrix: the entries `(row, col)` with
`col < row`, numbered column by column, as `Qtimesx` of `gmm.hpp` consumes `l` (column `c` holds
rows `c + 1 … d − 1`). NumLean's `TriangularIndex` with `k = 1` (no diagonal), `.lower`, `.colMajor`:
its flat position is the eval's `c (2d − c − 1)/2 + (r − c − 1)`, so a row `l_k` of the JSON input is
the storage of an `R^[LTri d]` as it is. A notation, not an `abbrev`: the engine's matcher unfolds
an abbreviation in the terms it matches but not in the types of a loop's state (as `Ht.nBones`). -/
macro "LTri " d:term:max : term => `(TriangularIndex $d 1 .lower .colMajor)

/-- `TriangularIndex d 1 .lower .colMajor` prints as `LTri d`. -/
@[app_unexpander TriangularIndex] meta def unexpandLTri : Lean.PrettyPrinter.Unexpander
  | `($_ $d 1 $p:ident $o:ident) =>
    if p.getId.getString! == "lower" && o.getId.getString! == "colMajor" then `(LTri $d) else throw ()
  | _ => throw ()

/-- The number of entries of `LTri d`, `d (d − 1) / 2` (the length of a row `l_k` of the input). -/
abbrev triSize (d : Nat) : Nat := TriangularIndex.size d 1

/-- The entry (row `r`, column `c`), `c < r`, of the strict lower triangle. -/
@[inline] def ltri {d : Nat} (r c : Fin d) (h : c.val < r.val) : LTri d := ⟨r, c, h⟩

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

/-- `main_term[ik]` of point `ix`: `as_ik − ½ ‖Q_ik (x_ix − μ_ik)‖²` with `as = α + Σ_j q_·j` and
`(Q xc)_j = exp(q_j) xc_j + Σ_{i<j} l_{(j,i)} xc_i` (`Qtimesx` of `gmm.hpp`); `p = (am, ql)`,
`am = (as, μ)`, `ql = (diag(exp q), l)`. The entries of `diag(exp q)` and `l` are read where they are
used, at a projection chain of `p`, so that each read pulls back as one in-place update of the
accumulator (no copy of the component's rows, no zero cotangent of every component; E2, E17).
One argument, so that the pullback accumulates in place at a projection chain of a loop's variable
(E17, not yet for several arguments). -/
@[autodiff p (rules := rev tape)]
def compTerm {k d n : Nat} (p : (R^[k] × R^[k, d]) × (R^[k, d] × R^[k, LTri d]))
    (x : R^[n, d]) (ix : Fin n) (ik : Fin k) : R :=
  let xc := Tensor.ofFn fun j : Fin d => x[ix, j] - p.1.2[ik, j]
  let qx := Tensor.ofFn fun j : Fin d =>
    p.2.1[ik, j] * xc[j] +
      sum j.val fun i =>
        p.2.2[ik, ltri j (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d) i.isLt] *
          xc[(⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)]
  p.1.1[ik] - sqnorm qx / 2

/-- The log-sum-exp over the components of point `ix` (`lsum` of `gmm.hpp`). -/
@[autodiff p (rules := rev tape)]
def pointTerm {k d n : Nat} (p : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, LTri d]))
    (x : R^[n, d]) (ix : Fin n) : R :=
  (Tensor.ofFn fun ik => compTerm p x ix ik).logSumExp

/-- `log_wishart_prior` of `gmm.hpp`; `sumQs = Σ_j q_·j` and `qdiag = diag(exp q)` are computed
once by the objective. Three named arguments (`autodiff` takes up to four). -/
@[autodiff sumQs qdiag l]
def logWishartPrior {k d : Nat} (m : Nat) (gamma : R) (sumQs : R^[k]) (qdiag : R^[k, d])
    (l : R^[k, LTri d]) : R :=
  let nw := d + m + 1
  let C : R := ((nw * d : Nat) : R) * (ROps.log gamma - ROps.log 2 / 2) - logGammaDistrib nw d
  -- `Σ_k ½ γ² (‖exp q_k‖² + ‖l_k‖²) − m Σ_k sumQs_k` with the sums over the components taken by the
  -- norms of the whole matrices (one `dot` each, no copy of a row)
  let prior := gamma * gamma / 2 * (sqnorm qdiag + sqnorm l) - (m : R) * sum k fun ik => sumQs[ik]
  (k : R) * C - prior

/-- `diag(exp q)` of every component (`Qdiags` of `gmm.hpp`). -/
@[autodiff q]
def expEntries {k d : Nat} (q : R^[k, d]) : R^[k, d] := Tensor.ofFn fun ij => ROps.exp q[ij]

/-- The row sums `Σ_j q_kj` (`sum_qs` of `gmm.hpp`). -/
@[autodiff q]
def rowSums {k d : Nat} (q : R^[k, d]) : R^[k] := Tensor.ofFn fun ik => sum d fun j => q[ik, j]

/-- `slse` of `gmm.hpp`: the sum of the points' log-sum-exp terms. -/
@[autodiff p (rules := rev)]
def sumPoints {k d n : Nat} (p : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, LTri d]))
    (x : R^[n, d]) : R :=
  sum n fun ix => pointTerm p x ix

/-- GradBench `gmm/objective`: the log posterior of the mixture with a Wishart prior. The
differentiated inputs are `alpha`, `mu`, `q`, `l`; `x`, `m`, `gamma` are data. `diag(exp q)` and
the row sums of `q` are computed once and shared by the points and the prior. -/
@[autodiff alpha mu q l (rules := rev)]
def objective {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, LTri d])
    (x : R^[n, d]) (m : Nat) (gamma : R) : R :=
  let qdiag := expEntries q
  let sumQs := rowSums q
  let constant : R := -((n * d : Nat) : R) / 2 * ROps.log (2 * ROps.pi)
  let slse := sumPoints ((alpha + sumQs, mu), (qdiag, l)) x
  constant + slse - (n : R) * alpha.logSumExp + logWishartPrior m gamma sumQs qdiag l

/-- The parameters of the mixture as one product: `((alpha, mu), (q, l))`. -/
abbrev Params (R : Type) [RealModelOps R Rs] (d k : Nat) : Type :=
  (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, LTri d])

/-- GradBench `gmm/jacobian`: the gradient of `objective` with respect to `((alpha, mu), (q, l))`. -/
def jacobian {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, LTri d])
    (x : R^[n, d]) (m : Nat) (gamma : R) : Params (Rs := Rs) R d k :=
  let g := ∇! (α := alpha) (μ := mu) (q' := q) (l' := l), objective α μ q' l' x m gamma
  ((g.1, g.2.1), g.2.2)

/-! ### At `Float64`: the main terms as one kernel launch

The objective is `O(n k d²)` in `compTerm`, the rest `O(n k + k d²)`. `mainTermsK` computes every
`main_term[ix, ik]` in one launch over `Fin n × Fin (k + 1)` of a kernel compiled to C
(`Tensor.ofFnK`, `NumLeanADGradBench/Kernel.lean`): `as_ik − ½ Σ_j t_j²` with
`t_j = exp(q_kj) xc_j + Σ_{i<j} l_{k,(j,i)} xc_i` and `xc = x_ix − μ_ik`, the loops of the kernel.
It is `compTerm` with `sqnorm qx = qx.dot qx` written as the loop `Σ_j t_j²` and `xc` read where it
is used: equal to it in exact arithmetic (`mainTerm_eq_compTerm`, at a lawful scalar), not to the
bit at `Float64`, where `dot` is NumLean's dispatch (its own order of the sum); the tool's results
are checked against the references (`NumLeanADGradBenchTests`). The Jacobian is the engine's
program of `objective`. -/

/-- `main_term[ix, ik]` as a scalar expression: `compTerm` without its two temporaries. -/
@[inline] def mainTerm {k d n : Nat} (as : R^[k]) (mu qdiag : R^[k, d]) (l : R^[k, LTri d])
    (x : R^[n, d]) (ix : Fin n) (ik : Fin k) : R :=
  -- the folds as `let` values: `compile_ofFn` takes a fold as a statement, not as an operand
  let s := sum d fun j =>
    let lx := sum j.val fun i =>
      l[ik, ltri j (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d) i.isLt] *
        (x[ix, (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)] -
          mu[ik, (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)])
    let t := qdiag[ik, j] * (x[ix, j] - mu[ik, j]) + lx
    t * t
  as[ik] - s / 2

/-- `mainTerm` unfolded, for `compile_ofFn` (it rewrites with `@[kernel_rewrite]` before it inlines
the body's definitions, so the `sum`s inside `mainTerm` are reached through this equation). -/
@[kernel_rewrite] theorem mainTerm_eq {k d n : Nat} (as : R^[k]) (mu qdiag : R^[k, d])
    (l : R^[k, LTri d]) (x : R^[n, d]) (ix : Fin n) (ik : Fin k) :
    mainTerm as mu qdiag l x ix ik =
      let s := sum d fun j =>
        let lx := sum j.val fun i =>
          l[ik, ltri j (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d) i.isLt] *
            (x[ix, (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)] -
              mu[ik, (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin d)])
        let t := qdiag[ik, j] * (x[ix, j] - mu[ik, j]) + lx
        t * t
      as[ik] - s / 2 :=
  rfl

/-- `mainTerm` is `compTerm` at a lawful real scalar: `‖qx‖² = qx.dot qx = Σ_j qx_j²`. -/
theorem mainTerm_eq_compTerm [ToReal R] [LawfulRealModelOps R] {k d n : Nat} (as : R^[k])
    (mu qdiag : R^[k, d]) (l : R^[k, LTri d]) (x : R^[n, d]) (ix : Fin n) (ik : Fin k) :
    mainTerm as mu qdiag l x ix ik = compTerm ((as, mu), (qdiag, l)) x ix ik := by
  let := rclikeOfOps R
  simp only [mainTerm, compTerm, sqnorm]
  congr 2
  rw [sum_eq_finset_sum]
  rw [show ∀ v : R^[d], v.dot v = inner R v v from fun _ => rfl, NumLeanAD.Tensor.inner_eq_sum]
  simp [Tensor.Lemmas.getElem_ofFn]

/-- Every main term, one launch over `Fin n × Fin (k + 1)`. -/
def mainTermsK {d k n : Nat} (as : Float64^[k + 1]) (mu qdiag : Float64^[k + 1, d])
    (l : Float64^[k + 1, LTri d]) (x : Float64^[n, d]) : Float64^[n, k + 1] :=
  Tensor.ofFnK fun ij => mainTerm as mu qdiag l x ij.1 ij.2

/-- GradBench `gmm/objective` at `Float64` through `mainTermsK`: `objective` with the points' terms
from the launch. -/
def objectiveK {d k n : Nat} (alpha : Float64^[k + 1]) (mu q : Float64^[k + 1, d])
    (l : Float64^[k + 1, LTri d]) (x : Float64^[n, d]) (m : Nat) (gamma : Float64) : Float64 :=
  let qdiag := expEntries q
  let sumQs := rowSums q
  let constant : Float64 := -((n * d : Nat) : Float64) / 2 * ROps.log (2 * ROps.pi)
  let M := mainTermsK (alpha + sumQs) mu qdiag l x
  let slse := sum n fun ix => (Tensor.ofFn fun ik : Fin (k + 1) => M[ix, ik]).logSumExp
  constant + slse - (n : Float64) * alpha.logSumExp + logWishartPrior m gamma sumQs qdiag l

/-- The launch computes `mainTerm` at every work item. -/
theorem mainTermsK_eq {d k n : Nat} (as : Float64^[k + 1]) (mu qdiag : Float64^[k + 1, d])
    (l : Float64^[k + 1, LTri d]) (x : Float64^[n, d]) :
    mainTermsK as mu qdiag l x = Tensor.ofFn fun ij => mainTerm as mu qdiag l x ij.1 ij.2 :=
  Tensor.Lemmas.ofFnK_eq _ _

-- The synthesized program: the four `let` values call their programs (`sumPoints.revDeriv` holds
-- the stack of the points' tapes), the log-sum-exp of `alpha` pulls back as `softmax`.
/--
info: @[irreducible] def NumLeanADGradBench.Gmm.objective.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {d k n : ℕ} →
      R^[k + 1] →
        R^[k + 1, d] →
          R^[k + 1, d] →
            R^[k + 1, LTri d] →
              R^[n, d] → ℕ → R → R × (R → R^[k + 1] × R^[k + 1, d] × R^[k + 1, d] × R^[k + 1, LTri d]) :=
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
