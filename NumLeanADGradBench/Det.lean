module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `det`: determinant by expansion by minors

Laplace expansion along row `0`: `det A = Σ_j (−1)^j A_{0j} det (minor A j)`
(`evals/det/README.md`, `cpp/gradbench/evals/det.hpp`). The reference recurses on the size with a
linked-list view of the remaining rows and columns; here the minor is materialised by
`Tensor.ofFn` (the index map is the only branch) and the recursion is structural on `m` with
`R^[m+1, m+1]`. The alternating sign is the second component of the loop's state `(acc, sign)`, a
pair in one mutable variable (the engine's `Prod` rules; two variables would pack in `MProd`), as
the reference flips `sign`, so no `^` appears. AD will need the recursion unrolled per `ell`
(`detByMinor 0`, `detByMinor 1`, …): the engine does not differentiate through `Nat` recursion.
-/

namespace NumLeanADGradBench.Det

open NumLean
open NumLeanAD (finOfMem)

variable {R Rs : Type} [RealModelOps R Rs]

/-- The minor of `A` with row `0` and column `j` removed. -/
def minor {m : Nat} (A : R^[m + 2, m + 2]) (j : Fin (m + 2)) : R^[m + 1, m + 1] :=
  Tensor.ofFn fun rc =>
    A[rc.1.succ, if rc.2.val < j.val then rc.2.castSucc else rc.2.succ]

/-- `det` of an `(m+1) × (m+1)` matrix by expansion along row `0`. -/
def detByMinor : (m : Nat) → R^[m + 1, m + 1] → R
  | 0, A => A[(0 : Fin 1), (0 : Fin 1)]
  | m + 1, A => Id.run do
    let mut acc : R × R := (0, 1)
    for_all_fast h : j in 0...(m + 2) do
      let j := finOfMem j h
      acc := (acc.1 + acc.2 * A[(0 : Fin (m + 2)), j] * detByMinor m (minor A j), -acc.2)
    return acc.1

/-- GradBench `det/primal`: the determinant of `A : R^[ell, ell]` (`1` for `ell = 0`). -/
def primal : (ell : Nat) → R^[ell, ell] → R
  | 0, _ => 1
  | m + 1, A => detByMinor m A

-- AD rules the gradient needs: `getElem` at `(0, j)` and at the index map of `minor`,
-- `Tensor.ofFn`, a `for_all_fast` loop with a product state `R × R`, `HMul.hMul`, `HAdd.hAdd`,
-- `Neg.neg`,
-- `Prod.fst`/`Prod.mk`; and the recursion `detByMinor` unrolled to a fixed `ell`.

end NumLeanADGradBench.Det
