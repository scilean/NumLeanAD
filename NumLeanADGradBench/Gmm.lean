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

open NumLean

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

/-- `(Q x)_j = exp(q_j) x_j + Σ_{i<j} l_{idx(i,j)} x_i` for component `ik` (`Qtimesx`). -/
def qTimesX {k d : Nat} (qdiag : R^[k, d]) (l : R^[k, triSize d]) (ik : Fin k) (xc : R^[d]) :
    R^[d] :=
  Tensor.ofFn fun j =>
    qdiag[ik, j] * xc[j] +
      sum j.val fun i =>
        let i' : Fin d := ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
        l[ik, triIdx i' j i.isLt] * xc[i']

/-- `log_wishart_prior` of `gmm.hpp`. -/
def logWishartPrior {k d : Nat} (m : Nat) (gamma : R) (sumQs : R^[k]) (qdiag : R^[k, d])
    (l : R^[k, triSize d]) : R :=
  let nw := d + m + 1
  let C : R := ((nw * d : Nat) : R) * (ROps.log gamma - ROps.log 2 / 2) - logGammaDistrib nw d
  let prior := sum k fun ik =>
    let qrow : R^[d] := Tensor.ofFn fun j => qdiag[ik, j]
    let lrow : R^[triSize d] := Tensor.ofFn fun p => l[ik, p]
    let frob := qrow.dot qrow + lrow.dot lrow
    gamma * gamma / 2 * frob - (m : R) * sumQs[ik]
  (k : R) * C - prior

/-- GradBench `gmm/objective`: the log posterior of the mixture with a Wishart prior. The
differentiated inputs are `alpha`, `mu`, `q`, `l`; `x`, `m`, `gamma` are data. -/
def objective {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, triSize d])
    (x : R^[n, d]) (m : Nat) (gamma : R) : R :=
  let qdiag : R^[k + 1, d] := Tensor.ofFn fun ij => ROps.exp q[ij]
  let sumQs : R^[k + 1] := Tensor.ofFn fun ik => sum d fun j => q[ik, j]
  let constant : R := -((n * d : Nat) : R) / 2 * ROps.log (2 * ROps.pi)
  let slse := sum n fun ix =>
    let mainTerm : R^[k + 1] := Tensor.ofFn fun ik =>
      let xc : R^[d] := Tensor.ofFn fun j => x[ix, j] - mu[ik, j]
      let qx := qTimesX qdiag l ik xc
      alpha[ik] + sumQs[ik] - qx.dot qx / 2
    Lse.primal mainTerm
  constant + slse - (n : R) * Lse.primal alpha + logWishartPrior m gamma sumQs qdiag l

-- AD rules the jacobian (w.r.t. `alpha`, `mu`, `q`, `l`) needs: `Tensor.ofFn`, `getElem` (pair
-- index, and the constant index `triIdx`), `sum` (also with the bound `j.val` depending on the
-- `ofFn` index), `Tensor.dot` (squared norms), `ROps.exp`, `ROps.log` and `Tensor.maxEntry` through `Lse.primal`, `HMul.hMul`,
-- `HSub.hSub`, `HAdd.hAdd`, `Neg.neg`, division by constants; `logGammaHalf`/`logGammaDistrib`
-- and `ROps.pi` are constants.

end NumLeanADGradBench.Gmm
