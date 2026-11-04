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

autodiff minor in A

attribute [irreducible] minor.revDeriv minor.fwdDeriv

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

autodiff det1 in A

attribute [irreducible] det1.revDeriv det1.fwdDeriv

/-- `det` of a `2 × 2` matrix: the expansion along row `0` with `det1` of the minors. -/
def det2 (A : R^[2, 2]) : R := sum 2 fun j => sign j.val * A[(0 : Fin 2), j] * det1 (minor A j)

autodiff det2 in A
  (conv := simp -zeta only [det2, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])

attribute [irreducible] det2.revDeriv det2.fwdDeriv

/-- `det` of a `3 × 3` matrix. -/
def det3 (A : R^[3, 3]) : R := sum 3 fun j => sign j.val * A[(0 : Fin 3), j] * det2 (minor A j)

autodiff det3 in A
  (conv := simp -zeta only [det3, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])

attribute [irreducible] det3.revDeriv det3.fwdDeriv

/-- `det` of a `4 × 4` matrix. -/
def det4 (A : R^[4, 4]) : R := sum 4 fun j => sign j.val * A[(0 : Fin 4), j] * det3 (minor A j)

autodiff det4 in A
  (conv := simp -zeta only [det4, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])

attribute [irreducible] det4.revDeriv det4.fwdDeriv

/-- `det` of a `5 × 5` matrix. -/
def det5 (A : R^[5, 5]) : R := sum 5 fun j => sign j.val * A[(0 : Fin 5), j] * det4 (minor A j)

autodiff det5 in A
  (conv := simp -zeta only [det5, NumLeanADGradBench.sum_eq_forAllInAcc]
           simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp])

attribute [irreducible] det5.revDeriv det5.fwdDeriv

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

-- The synthesized program at `ell = 3`: the expansion's loop calls `minor.revDeriv` and
-- `det2.revDeriv` once per column and pulls back through their tapes; the read `A[0, j]` pulls
-- back as a one-hot update.
/--
info: @[expose] def NumLeanADGradBench.Det.gradient3 : {R Rs : Type} → [inst : RealModelOps R Rs] → R^[3, 3] → R^[3, 3] :=
fun {R Rs} [RealModelOps R Rs] A =>
  (have x :=
        forAllInAcc (0...3) (0, fun da dx => (da, dx)) fun adf i h =>
          have a := adf.1;
          have df := adf.2;
          have y₁ := sign ↑(finOfMem i h);
          have x₁ := A[(0, finOfMem i h)];
          have y₁_1 := y₁ * x₁;
          have x := minor.revDeriv A (finOfMem i h);
          have w := x.1;
          have dF := x.2;
          have x := det2.revDeriv w;
          have w := x.1;
          have dF_1 := x.2;
          have y₁_2 := y₁_1 * w;
          have y₁_3 := a + y₁_2;
          (y₁_3, fun da dx =>
            have dx₂ := da;
            have dy₁ := y₁_1 * da;
            have dy₂ := w * da;
            have da := dF_1 dy₁;
            have da := dF da;
            have dv₁ := dx + da;
            have dy₁ := y₁ * dy₂;
            have dx₁ := dv₁.set (0, finOfMem i h) (dv₁[(0, finOfMem i h)] + dy₁);
            have x := df dx₂ dx₁;
            have da := x.1;
            have dx := x.2;
            (da, dx));
      have a := x.1;
      have df := x.2;
      (a, fun dy =>
        have x := df dy 0;
        have dx := x.2;
        dx)).2
    1
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print gradient3

end NumLeanADGradBench.Det
