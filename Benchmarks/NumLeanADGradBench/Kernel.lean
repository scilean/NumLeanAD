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
# The kernel surface of the primals

The primals are generic in the scalar and written once. Where a primal is a loop over many entries it is a
kernel launch, `Tensor.ofFnK` (NumLean's kernel language, `NumLean/Kernel/OfFn.lean`), in the generic
definition itself: `@[jit_precompile Float64]` on the definition compiles the kernel with the module for
the tool, and the AD engine differentiates the definition as it is (a site is its specification
`Tensor.ofFn` to the engine, `NumLeanAD/Rules/NumLean/OfFnK.lean`; with `NumLeanADKernel` imported, a launch
of the derivative of its kernel). `KMeans.minDists`, `KMeans.sqDists`, `Ba.reprojErr` and `Ba.wErr` are written
so.

One primal still has a second definition at `Float64` with a theorem that it is the generic one:
`Ht.objectiveComplicatedK`. Its kernel reads integer tables (the lookup maps of the mesh), and NumLean has no
typed launch from scalar-generic code for a kernel with a buffer of integers (`Host.plainSig`), so the
generic definition cannot hold the site yet.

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
