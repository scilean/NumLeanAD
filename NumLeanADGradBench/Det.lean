module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `det`: determinant by expansion by minors

Laplace expansion along row `0`: `det A = Σ_j (−1)^j A_{0j} det (minor A j)`
(`evals/det/README.md`, `cpp/gradbench/evals/det.hpp`). The reference recurses on the size with a
linked-list view of the remaining rows and columns; here the minor is materialised by
`Tensor.ofFn` (the index map is the only branch) and the recursion is structural on `m` with
`R^[m+1, m+1]`. The alternating sign is `sign j`, a constant of the column index (`1` or `−1`,
no `^`), so the loop is `sum`.

AD does not go through `Nat` recursion: `det1` … `det5` unroll `detByMinor` to the reference
sizes, each an AD primitive (`autodiff`) calling the previous one's rule, so `det5.revDeriv` is
five nested tapes of `minor.revDeriv` and `det4.revDeriv` calls; `gradient1` … `gradient5` are
the gradients, dispatched on `ell` by the tool (`Json.lean`).
-/

namespace NumLeanADGradBench.Det

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

/-- `(−1)^j` as a constant of the index: `1` for even `j`, `−1` for odd. -/
def sign (j : Nat) : R := if j % 2 = 0 then 1 else -1

/-- The minor of `A` with row `0` and column `j` removed. -/
def minor {m : Nat} (A : R^[m + 2, m + 2]) (j : Fin (m + 2)) : R^[m + 1, m + 1] :=
  Tensor.ofFn fun rc =>
    A[rc.1.succ, if rc.2.val < j.val then rc.2.castSucc else rc.2.succ]

attribute [local data_synth 1200] forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule
  Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule

autodiff minor in A (rules := rev fwd tape)

/-- `det` of an `(m+1) × (m+1)` matrix by expansion along row `0`. -/
def detByMinor : (m : Nat) → R^[m + 1, m + 1] → R
  | 0, A => A[(0 : Fin 1), (0 : Fin 1)]
  | m + 1, A => sum (m + 2) fun j => sign j.val * A[(0 : Fin (m + 2)), j] * detByMinor m (minor A j)

/-- GradBench `det/primal`: the determinant of `A : R^[ell, ell]` (`1` for `ell = 0`). -/
def primal : (ell : Nat) → R^[ell, ell] → R
  | 0, _ => 1
  | m + 1, A => detByMinor m A

/-! ### The recursion unrolled to the reference sizes -/

/-- `det` of a `1 × 1` matrix. -/
def det1 (A : R^[1, 1]) : R := A[(0 : Fin 1), (0 : Fin 1)]

autodiff det1 in A (rules := rev fwd tape)

/-- `det` of a `2 × 2` matrix: the expansion along row `0` with `det1` of the minors. -/
def det2 (A : R^[2, 2]) : R := sum 2 fun j => sign j.val * A[(0 : Fin 2), j] * det1 (minor A j)

autodiff det2 in A
  (conv := simp -zeta only [det2, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])
  (rules := rev fwd tape)

/-- `det` of a `3 × 3` matrix. -/
def det3 (A : R^[3, 3]) : R := sum 3 fun j => sign j.val * A[(0 : Fin 3), j] * det2 (minor A j)

autodiff det3 in A
  (conv := simp -zeta only [det3, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])
  (rules := rev fwd tape)

/-- `det` of a `4 × 4` matrix. -/
def det4 (A : R^[4, 4]) : R := sum 4 fun j => sign j.val * A[(0 : Fin 4), j] * det3 (minor A j)

autodiff det4 in A
  (conv := simp -zeta only [det4, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])
  (rules := rev fwd tape)

/-- `det` of a `5 × 5` matrix. -/
def det5 (A : R^[5, 5]) : R := sum 5 fun j => sign j.val * A[(0 : Fin 5), j] * det4 (minor A j)

autodiff det5 in A
  (conv := simp -zeta only [det5, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])

-- The unrolled determinants are the recursive one at their sizes.
example (A : R^[1, 1]) : det1 (Rs := Rs) A = detByMinor 0 A := rfl
example (A : R^[2, 2]) : det2 (Rs := Rs) A = detByMinor 1 A := rfl
example (A : R^[3, 3]) : det3 (Rs := Rs) A = detByMinor 2 A := rfl
example (A : R^[4, 4]) : det4 (Rs := Rs) A = detByMinor 3 A := rfl
example (A : R^[5, 5]) : det5 (Rs := Rs) A = detByMinor 4 A := rfl

-- AD rules the gradient needs: `det1` … `det4` and `minor` (their `autodiff` rules; inside
-- `minor`, `Tensor.ofFn` at a pair index and `getElem` at the index map), `sum`, `getElem` at
-- `(0, j)`, `HMul.hMul` with the constant `sign j`.

/-- GradBench `det/gradient` at `ell = 1`: `∇ det1`. -/
def gradient1 (A : R^[1, 1]) : R^[1, 1] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun A => det1 (Rs := Rs) A) A).2 1
  rewrite_by
    simp -zeta only [det1]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- GradBench `det/gradient` at `ell = 2`: `∇ det2`, the expansion's loop over the `det1` rule. -/
def gradient2 (A : R^[2, 2]) : R^[2, 2] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun A => det2 (Rs := Rs) A) A).2 1
  rewrite_by
    simp -zeta only [det2, NumLeanADGradBench.sum_eq_forAllInAcc]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- GradBench `det/gradient` at `ell = 3`. -/
def gradient3 (A : R^[3, 3]) : R^[3, 3] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun A => det3 (Rs := Rs) A) A).2 1
  rewrite_by
    simp -zeta only [det3, NumLeanADGradBench.sum_eq_forAllInAcc]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- GradBench `det/gradient` at `ell = 4`. -/
def gradient4 (A : R^[4, 4]) : R^[4, 4] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun A => det4 (Rs := Rs) A) A).2 1
  rewrite_by
    simp -zeta only [det4, NumLeanADGradBench.sum_eq_forAllInAcc]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- GradBench `det/gradient` at `ell = 5`. -/
def gradient5 (A : R^[5, 5]) : R^[5, 5] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun A => det5 (Rs := Rs) A) A).2 1
  rewrite_by
    simp -zeta only [det5, NumLeanADGradBench.sum_eq_forAllInAcc]
    simp -zeta only [revFDeriv_simproc, ops_simp]

-- The synthesized program at `ell = 3`, in tape form: the expansion's loop stores the tapes of
-- `minor` and `det2` per column, and its backward pass calls their pullbacks (`minor` at the
-- variable `A`: it accumulates into `dx` in place, E17); the read `A[0, j]` pulls back as a one-hot
-- update.
/--
info: @[expose] def NumLeanADGradBench.Det.gradient3 : {R Rs : Type} → [inst : RealModelOps R Rs] → R^[3, 3] → R^[3, 3] :=
fun {R Rs} [RealModelOps R Rs] A =>
  (have as :=
        forAllInAcc₂ (0...3) ⟨0, TapeStack.empty (R × R × R^[1 + 1, 1 + 1] × minor.UpdateTape × R × det2.Tape) 3⟩
          fun as i h =>
          have xa₂ := as.fst;
          have y₁ := sign ↑(finOfMem i h);
          have x₁ := A[(0, finOfMem i h)];
          have y₁_1 := y₁ * x₁;
          have x := minor.revDerivUpdatePrimal A (finOfMem i h);
          have w := x.1;
          have t := x.2;
          have x := det2.revDerivPrimal w;
          have w_1 := x.1;
          have t_1 := x.2;
          have y₁_2 := y₁_1 * w_1;
          have y₁_3 := xa₂ + y₁_2;
          ⟨y₁_3, TapeStack.set as.snd (finOfMem i h) (y₁, y₁_1, w, t, w_1, t_1)⟩;
      have a := as.fst;
      have s := as.snd;
      (a, fun dy =>
        have dxda :=
          forAllInAcc₂ (0...3) ⟨0, dy⟩ fun dxda k h =>
            have t := TapeStack.get s (finOfMem k h).rev;
            have dy := dxda.snd;
            have dx₁ := dxda.fst;
            have dx₂ := dy;
            have dy₁ := t.2.1 * dy;
            have dy₂ := t.2.2.2.2.1 * dy;
            have da := det2.revDerivPullback t.2.2.1 t.2.2.2.2.2 dy₁;
            have dv₁ := minor.revDerivUpdatePullback A (finOfMem k h).rev t.2.2.2.1 da dx₁;
            have dy₁ := t.1 * dy₂;
            have dx₁ := dv₁.set (0, (finOfMem k h).rev) (dv₁[(0, (finOfMem k h).rev)] + dy₁);
            ⟨dx₁, dx₂⟩;
        have dx := dxda.fst;
        dx)).2
    1
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print gradient3

end NumLeanADGradBench.Det
