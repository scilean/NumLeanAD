module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `llsq`: linear least squares objective

`y(x) = ½ Σ_{i<n} (s_i − Σ_{j<m} x_j t_i^j)²` with `t_i = −1 + i·2/(n−1)` and `s_i = sign t_i`
(`evals/llsq/README.md`, `cpp/gradbench/evals/llsq.hpp`). The inner polynomial is Horner's scheme
as a `for_all_fast` loop (no `^` on scalars); `t_i` and `s_i` are constants of the data, not of
`x`.
-/

namespace NumLeanADGradBench.Llsq

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

/-- The node `t_i = −1 + i·2/(n−1)`, computed in `R` as the reference does (`i * 2 / (n - 1)`). -/
def node (n : Nat) (i : Fin n) : R :=
  -1 + (i.val : R) * 2 / ((n - 1 : Nat) : R)

/-- `sign t`: `1`, `−1` or `0`. -/
def sign (t : R) : R :=
  if 0 < t then 1 else if t < 0 then -1 else 0

/-- `Σ_{j<m} x_j t^j` by Horner's scheme: `((x_{m−1} t + x_{m−2}) t + …) t + x_0`. -/
def horner {m : Nat} (x : R^[m]) (t : R) : R := Id.run do
  let mut acc : R := 0
  for_all_fast h : j in 0...m do
    acc := acc * t + x[(finOfMem j h).rev]
  return acc

/-- GradBench `llsq/primal`: `y(x) = ½ Σ_{i<n} (s_i − Σ_j x_j t_i^j)²`. -/
def primal {m : Nat} (x : R^[m]) (n : Nat) : R :=
  sum n (fun i =>
    let t := node (R := R) n i
    let r := sign t - horner x t
    r * r) / 2

-- AD rules the gradient needs: `sum` and Horner (`for_all_fast` loops with state `R`, the
-- `forAllInAcc` rules after `for_all_simp`), `getElem` (`x[j]`, constant index), `HMul.hMul`,
-- `HSub.hSub`, `HAdd.hAdd`, division by a constant.

/-- `llsq/gradient` in closure form, synthesized (the two folds run forward, their pullbacks backward
through the taped closures; each `x[j]` read pulls back as a one-hot added). The `let`s of the
primal stay (`-zeta`): `t` is a constant of the body, and the cotangent of `r` is summed before
Horner's backward loop, which runs once. Kept to compare with `gradient`. -/
def gradientClosure {m : Nat} (x : R^[m]) (n : Nat) : R^[m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => primal (Rs := Rs) x n) x).2 1
  rewrite_by
    simp -zeta only [primal, horner, NumLeanADGradBench.sum, for_all_simp]
    simp -zeta only [revFDeriv_simproc, ops_simp]

-- Long loops of cheap steps: the tape form is ten times the closure form here (`benchmarks/GRADBENCH.md`).
attribute [local data_synth 1200] forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule

/-- GradBench `llsq/gradient`: `∇_x y(x)`, synthesized in tape form: both loops write their tapes to
stacks (Horner's step tapes nothing, the outer one `(t, r)`) and run backward over them. -/
def gradient {m : Nat} (x : R^[m]) (n : Nat) : R^[m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => primal (Rs := Rs) x n) x).2 1
  rewrite_by
    simp -zeta only [primal, horner, NumLeanADGradBench.sum, for_all_simp]
    simp -zeta only [revFDeriv_simproc, ops_simp]

end NumLeanADGradBench.Llsq
