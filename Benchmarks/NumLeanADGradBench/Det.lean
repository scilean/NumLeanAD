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

end NumLeanADGradBench.Det
