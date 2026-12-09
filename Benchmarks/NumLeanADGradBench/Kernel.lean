/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common
public import NumLean.Kernel.OfFn.Compile
public import NumLean.Kernel.OfFnLemmas

@[expose] public section

/-!
# The kernel surface of the `Float64` fast paths

The primals are generic in the scalar, and `Tensor.ofFnK` (NumLean's kernel language,
`NumLean/Kernel/OfFn.lean`) compiles its body to C only where the scalar is `Float32` or
`Float64` when the term is elaborated; at a generic `R` it runs the interpreter of `KernelOps R`.
So the fast paths are separate definitions at `Float64` (`KMeans.costK`, `Gmm.objectiveK`, …), each
`Tensor.ofFnK` over the same body as the generic primal, with a theorem that it is the generic
primal at `Float64` (`Tensor.Lemmas.ofFnK_eq` and the equations here), and the tool serves them.
The derivatives stay the engine's programs over the generic primals.

The equations tagged `@[kernel_rewrite]`, which `compile_ofFn` applies to a body first:

* `sum_eq_foldl`: the primals' `sum` (a `for_all_fast` loop) as the `Fin.foldl` that a kernel
  loops over;
* `getElem_triangular`, `getElem_prod_triangular`: a read at a `TriangularIndex` (gmm's `l`) as a
  read of the flat storage at the position `TriangularIndex.toFin`, NumLean's numbering, which
  `compile_ofFn` translates (it does not take a structure as an index).
-/

namespace NumLeanADGradBench

open NumLean NumLeanAD

/-- `sum n f` is the left fold of `+` from `0`: the loop of a kernel. -/
@[kernel_rewrite] theorem sum_eq_foldl {R : Type} [Add R] [Zero R] (n : Nat) (f : Fin n → R) :
    sum n f = Fin.foldl n (fun s i => s + f i) 0 := by
  rw [sum_eq_forAllInAcc, forAllInAcc_zero_range_eq_fin_foldl]
  rfl

/-- At a lawful real scalar, `sum n f` is Mathlib's `∑ i, f i`. -/
theorem sum_eq_finset_sum {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]
    (n : Nat) (f : Fin n → R) :
    letI := rclikeOfOps R
    sum n f = ∑ i, f i := by
  let := rclikeOfOps R
  rw [sum_eq_foldl, Fin.foldl_add_eq_add_sum']
  simp

variable {X Xs : Type} [HasDefaultFlatRepr X Xs] [ArrayType Xs X]
  {n k : Nat} {p : TriangularIndex.Part} {o : TriangularIndex.Order}

/-- A read at a `TriangularIndex` is the read of the storage at `toFin`. -/
@[kernel_rewrite] theorem getElem_triangular (x : Tensor X (TriangularIndex n k p o))
    (t : TriangularIndex n k p o) :
    x[t] = (x.reindex (J := Fin (TriangularIndex.size n k)) rfl)[
      (⟨t.toFin.val, t.toFin.isLt⟩ : Fin (TriangularIndex.size n k))] := by
  rw [Tensor.Lemmas.getElem_reindex_to_fin]
  exact congrArg (x[·]) (TriangularIndex.Lemmas.fromFin_toFin t).symm

/-- A read of a matrix with `TriangularIndex` rows at `(a, t)` is the read of the storage as a
`Fin m × Fin (size n k)` matrix at `(a, toFin t)`. -/
@[kernel_rewrite] theorem getElem_prod_triangular {m : Nat}
    (x : Tensor X (Fin m × TriangularIndex n k p o)) (a : Fin m) (t : TriangularIndex n k p o) :
    x[(a, t)] = (x.reindex (J := Fin m × Fin (TriangularIndex.size n k)) rfl)[
      ((a, (⟨t.toFin.val, t.toFin.isLt⟩ : Fin (TriangularIndex.size n k))) :
        Fin m × Fin (TriangularIndex.size n k))] := by
  rw [Tensor.Lemmas.getElem_reindex]
  congr 1
  conv => lhs; rw [← IndexType.fromFin_toFin (a, t)]
  rfl

end NumLeanADGradBench
