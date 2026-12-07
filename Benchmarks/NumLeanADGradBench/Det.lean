/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

`autodiff` differentiates the recursion itself: one level with the level below as a local rule, the
theorem by induction on `m`, so no concrete size reaches the elaborator or the kernel.
-/

namespace NumLeanADGradBench.Det

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- `(−1)^j` as a constant of the index: `1` for even `j`, `−1` for odd. -/
def sign (j : Nat) : R := if j % 2 = 0 then 1 else -1

/-- The minor of `A` with row `0` and column `j` removed. -/
@[autodiff A]
def minor {m : Nat} (A : R^[m + 2, m + 2]) (j : Fin (m + 2)) : R^[m + 1, m + 1] :=
  Tensor.ofFn fun rc =>
    A[rc.1.succ, if rc.2.val < j.val then rc.2.castSucc else rc.2.succ]

/-- `det` of an `(m+1) × (m+1)` matrix by expansion along row `0`. -/
@[autodiff A]
def detByMinor : (m : Nat) → (A : R^[m + 1, m + 1]) → R
  | 0, A => A[(0 : Fin 1), (0 : Fin 1)]
  | m + 1, A => sum (m + 2) fun j => sign j.val * A[(0 : Fin (m + 2)), j] * detByMinor m (minor A j)

/-- GradBench `det/primal`: the determinant of `A : R^[ell, ell]` (`1` for `ell = 0`). -/
def primal : (ell : Nat) → R^[ell, ell] → R
  | 0, _ => 1
  | m + 1, A => detByMinor m A

/-- GradBench `det/gradient` at `ell = m + 1`. -/
def gradient (m : Nat) (A : R^[m + 1, m + 1]) : R^[m + 1, m + 1] := ∇! (A' := A), detByMinor m A'

-- The synthesized level: the expansion's loop calls `minor.revDerivUpdate` (one argument at the
-- variable `A`: its pullback accumulates into `dx` in place, E17) and the level below `fn'`, and
-- pulls back through them; the read `A[0, j]` pulls back as a one-hot update.
/--
info: def NumLeanADGradBench.Det.detByMinor.revDeriv.step : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    (n : ℕ) → (R^[n + 1, n + 1] → R × (R → R^[n + 1, n + 1])) → R^[n + 2, n + 2] → R × (R → R^[n + 2, n + 2]) :=
fun {R Rs} [RealModelOps R Rs] n fn' A =>
  let x :=
    forAllInAcc (0...n + 2) (0, fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let y₁ := sign ↑(finOfMem i h);
      let x₁ := A[(0, finOfMem i h)];
      let y₁_1 := y₁ * x₁;
      let x := minor.revDerivUpdate A (finOfMem i h);
      let w := x.1;
      let dF := x.2;
      let r := fn' w;
      let x₁ := r.1;
      let y₁_2 := y₁_1 * x₁;
      let y₁_3 := a + y₁_2;
      (y₁_3, fun da dx =>
        let dx₂ := da;
        let dy₁ := y₁_1 * da;
        let dy₂ := x₁ * da;
        let dy := r.2 dy₁;
        let dx₁ := dF dy dx;
        let dy₁ := y₁ * dy₂;
        have dx₁ := dx₁.set (0, finOfMem i h) (dx₁[(0, finOfMem i h)] + dy₁);
        have x := df dx₂ dx₁;
        have da := x.1;
        have dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun dy =>
    let x := df dy 0;
    have dx := x.2;
    dx)
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print detByMinor.revDeriv.step

/--
info: 'NumLeanADGradBench.Det.detByMinor.arg_A.HasRevFDeriv_uncurried' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms detByMinor.arg_A.HasRevFDeriv_uncurried

end NumLeanADGradBench.Det
