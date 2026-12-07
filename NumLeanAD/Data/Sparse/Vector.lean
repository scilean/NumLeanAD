/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# Sparse vectors: a packed array of increasing indices and a packed array of values

Tomas's format (2026-11-06): a sparse vector of `R^[n]` is the strictly increasing array of the
indices of its stored entries and the array of their values; a sparse tensor of higher rank is an
array of these. A prototype for NumLean (where it belongs), here to
explore sparse tangents in vectorized forward mode (`docs/design/vectorized.md`).

The operations a tangent needs: the dense form (`toDense`, the specification), the sum (a merge of
the two index arrays), the scaling, the inner product with a dense vector, the accumulation into a
dense vector (`addInto`, the cotangent side).
-/

@[expose] public section

namespace NumLeanAD

open NumLean

/-- A sparse vector of length `n`: `idx` the indices of the stored entries, strictly increasing,
`val` their values. -/
structure SparseVector (R : Type) (n : ℕ) where
  idx : Array (Fin n)
  val : Array R
  size_eq : idx.size = val.size
  deriving Repr

namespace SparseVector

variable {R : Type} {n : ℕ}

/-- The empty sparse vector (zero). -/
def zero : SparseVector R n := ⟨#[], #[], rfl⟩

instance : Inhabited (SparseVector R n) := ⟨zero⟩

/-- The number of stored entries. -/
def nnz (v : SparseVector R n) : ℕ := v.idx.size

/-- Entry `i`: the stored value if `i` is stored, else `0` (linear search; the indices are
increasing, a binary search is the NumLean kernel's business). -/
def get [Zero R] (v : SparseVector R n) (i : Fin n) : R :=
  match v.idx.findIdx? (· == i) with
  | some k => v.val[k]?.getD 0
  | none => 0

/-- From a list of `(index, value)` pairs with increasing indices. -/
def ofList (l : List (Fin n × R)) : SparseVector R n :=
  ⟨(l.map (·.1)).toArray, (l.map (·.2)).toArray, by simp⟩

/-- The sum: a merge of the two increasing index arrays. -/
def add [Add R] [Inhabited R] (a b : SparseVector R n) : SparseVector R n := Id.run do
  let mut idx : Array (Fin n) := Array.mkEmpty (a.nnz + b.nnz)
  let mut val : Array R := Array.mkEmpty (a.nnz + b.nnz)
  let mut i := 0
  let mut j := 0
  for _ in [0:a.nnz + b.nnz] do
    match a.idx[i]?, b.idx[j]? with
    | some ia, some ib =>
      if ia.val < ib.val then
        idx := idx.push ia; val := val.push a.val[i]!; i := i + 1
      else if ib.val < ia.val then
        idx := idx.push ib; val := val.push b.val[j]!; j := j + 1
      else
        idx := idx.push ia
        val := val.push (a.val[i]! + b.val[j]!)
        i := i + 1; j := j + 1
    | some ia, none =>
      idx := idx.push ia; val := val.push a.val[i]!; i := i + 1
    | none, some ib =>
      idx := idx.push ib; val := val.push b.val[j]!; j := j + 1
    | none, none => pure ()
  if h : idx.size = val.size then return ⟨idx, val, h⟩ else return zero

/-- The scaling. -/
def smul [Mul R] (c : R) (a : SparseVector R n) : SparseVector R n :=
  ⟨a.idx, a.val.map (c * ·), by simp [a.size_eq]⟩

variable {Rs : Type} [RealModelOps R Rs]

/-- The dense form, the specification of every operation. -/
def toDense (v : SparseVector R n) : R^[n] := Tensor.ofFn fun i => v.get i

/-- `⟪v, x⟫` with a dense `x`: a sum over the stored entries only. -/
def dotDense (v : SparseVector R n) (x : R^[n]) : R := Id.run do
  let mut s : R := 0
  for h : k in [0:v.nnz] do
    s := s + (v.val[k]?.getD 0) * x[v.idx[k]'(Membership.get_elem_helper h rfl)]
  return s

/-- `x + v` into a dense `x` (the cotangent side): one `set` per stored entry. -/
def addInto (v : SparseVector R n) (x : R^[n]) : R^[n] := Id.run do
  let mut x := x
  for h : k in [0:v.nnz] do
    let i := v.idx[k]'(Membership.get_elem_helper h rfl)
    x := x.set i (x[i] + (v.val[k]?.getD 0))
  return x

end SparseVector

end NumLeanAD
