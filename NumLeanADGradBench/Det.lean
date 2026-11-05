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

The derivative goes through the recursion: `revStep` is one level, synthesized by the engine with the
level below as a hypothesis `hn` (a local rule, so `fn'` is called like any primitive), and `detRev`
is the structural recursion over it. The theorem `detRev_rule` is by induction on `m`, so neither the
elaborator nor the kernel ever sees a concrete size or runs a nested loop (the unrolled form was
factorial in the kernel, gaps note E24).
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

/-- `det` of an `(m+1) × (m+1)` matrix by expansion along row `0`. -/
def detByMinor : (m : Nat) → R^[m + 1, m + 1] → R
  | 0, A => A[(0 : Fin 1), (0 : Fin 1)]
  | m + 1, A => sum (m + 2) fun j => sign j.val * A[(0 : Fin (m + 2)), j] * detByMinor m (minor A j)

/-- GradBench `det/primal`: the determinant of `A : R^[ell, ell]` (`1` for `ell = 0`). -/
def primal : (ell : Nat) → R^[ell, ell] → R
  | 0, _ => 1
  | m + 1, A => detByMinor m A

/-! ### The derivative of the recursion -/

/-- The reverse derivative of `detByMinor 0`. -/
def revBase (A : R^[0 + 1, 0 + 1]) : R × (R → R^[0 + 1, 0 + 1]) :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    revFDeriv R (fun A => detByMinor (Rs := Rs) 0 A) A
  rewrite_by
    simp -zeta only [detByMinor]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- One level of the reverse derivative: the expansion along row `0`, the derivative `fn'` of the
level below a parameter that `hn` states to be one. -/
def revStep {m : Nat} (fn' : R^[m + 1, m + 1] → R × (R → R^[m + 1, m + 1]))
    (A : R^[m + 2, m + 2]) : R × (R → R^[m + 2, m + 2]) :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (hn : letI := rclikeOfOps R; HasRevFDeriv R (fun A => detByMinor (Rs := Rs) m A) fn')
      (_ : RCLike R := rclikeOfOps R) in
    revFDeriv R (fun A => detByMinor (Rs := Rs) (m + 1) A) A
  rewrite_by
    simp -zeta only [detByMinor, NumLeanADGradBench.sum_eq_forAllInAcc]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- The reverse derivative of `detByMinor m`, by recursion on `m`. -/
def detRev : (m : Nat) → R^[m + 1, m + 1] → R × (R → R^[m + 1, m + 1])
  | 0, A => revBase A
  | m + 1, A => revStep (detRev m) A

theorem revBase_rule [ToReal R] [LawfulRealModelOps R] :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun A => detByMinor (Rs := Rs) 0 A)
      (fun A : R^[0 + 1, 0 + 1] => revBase (Rs := Rs) A) := by
  let inst := rclikeOfOps R
  conv => enter [2]; simp -zeta only [detByMinor]
  refine hasRevFDeriv_from_hasRevFDeriv (by data_synth) ?_
  funext A
  simp -zeta only [revBase, ops_simp]
  try rfl

-- `A : R^[m + 2, m + 2]` as `minor` states it: the engine reads `m + 1 + 1` as another shape (E26).
theorem revStep_rule [ToReal R] [LawfulRealModelOps R] {m : Nat}
    (fn' : R^[m + 1, m + 1] → R × (R → R^[m + 1, m + 1]))
    (hn : letI := rclikeOfOps R; HasRevFDeriv R (fun A => detByMinor (Rs := Rs) m A) fn') :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun A : R^[m + 2, m + 2] => detByMinor (Rs := Rs) (m + 1) A)
      (fun A => revStep (Rs := Rs) fn' A) := by
  let inst := rclikeOfOps R
  conv => enter [2]; simp -zeta only [detByMinor, NumLeanADGradBench.sum_eq_forAllInAcc]
  refine hasRevFDeriv_from_hasRevFDeriv (by data_synth) ?_
  funext A
  simp -zeta only [revStep, ops_simp]
  try rfl

/-- `detRev m` is the reverse derivative of `detByMinor m`, for every `m`. -/
theorem detRev_rule [ToReal R] [LawfulRealModelOps R] (m : Nat) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun A => detByMinor (Rs := Rs) m A)
      (fun A : R^[m + 1, m + 1] => detRev (Rs := Rs) m A) := by
  induction m with
  | zero => exact revBase_rule
  | succ m hn => exact revStep_rule _ hn

/-- GradBench `det/gradient` at `ell = m + 1`. -/
def gradient (m : Nat) (A : R^[m + 1, m + 1]) : R^[m + 1, m + 1] := (detRev (Rs := Rs) m A).2 1

-- The synthesized level: the expansion's loop calls `minor.revDerivUpdate` (one argument at the
-- variable `A`: its pullback accumulates into `dx` in place, E17) and the level below `fn'`, and
-- pulls back through them; the read `A[0, j]` pulls back as a one-hot update.
/--
info: @[expose] def NumLeanADGradBench.Det.revStep : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {m : ℕ} → (R^[m + 1, m + 1] → R × (R → R^[m + 1, m + 1])) → R^[m + 2, m + 2] → R × (R → R^[m + 2, m + 2]) :=
fun {R Rs} [RealModelOps R Rs] {m} fn' A =>
  have x :=
    forAllInAcc (0...m + 2) (0, fun da dx => (da, dx)) fun adf i h =>
      have a := adf.1;
      have df := adf.2;
      have y₁ := sign ↑(finOfMem i h);
      have x₁ := A[(0, finOfMem i h)];
      have y₁_1 := y₁ * x₁;
      have x := minor.revDerivUpdate A (finOfMem i h);
      have w := x.1;
      have dF := x.2;
      have r := fn' w;
      have x₁ := r.1;
      have y₁_2 := y₁_1 * x₁;
      have y₁_3 := a + y₁_2;
      (y₁_3, fun da dx =>
        have dx₂ := da;
        have dy₁ := y₁_1 * da;
        have dy₂ := x₁ * da;
        have dy := r.2 dy₁;
        have dx₁ := dF dy dx;
        have dy₁ := y₁ * dy₂;
        have dx₁ := dx₁.set (0, finOfMem i h) (dx₁[(0, finOfMem i h)] + dy₁);
        have x := df dx₂ dx₁;
        have da := x.1;
        have dx := x.2;
        (da, dx));
  have a := x.1;
  have df := x.2;
  (a, fun dy =>
    have x := df dy 0;
    have dx := x.2;
    dx)
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print revStep

end NumLeanADGradBench.Det
