# Sparse tensors for tangents (exploration, 2026-11-06)

Tomas: a sparse vector is a packed array of increasing indices and a packed array of values; higher
rank is an array of these. Apply to vectorized AD and `ht`.

## The prototype (`NumLeanAD/Data/Sparse/Vector.lean`, test `SparseTest.lean`)

`SparseVector R n`: `idx : Array (Fin n)` (strictly increasing), `val : Array R`, `size_eq`.
Operations, each checked against its dense form at `Float64`: `toDense` (the specification),
`add` (merge of the two index arrays), `smul`, `dotDense` (a sum over the stored entries),
`addInto` (accumulate into a dense vector: one `set` per stored entry, the cotangent side). A
prototype for NumLean, where the type and its kernels belong (gap G33 below); nothing in the
engine uses it yet.

## Where `ht` is sparse

`ht`'s Jacobian has 26 directions (3 global rotation, 3 scale/translation-like, 20 joint
parameters). A direction `c` belongs to one bone; its tangent of the absolute transforms
`R^[22, 4, 4]` is nonzero only on the subtree of that bone. Per direction (a column of the batch)
the tangent is block-sparse in the bone index: a few of 22 blocks of 16 entries. Per bone (a row),
the directions that move it are the parameters of its ancestors, 10-20 of 26: not sparse. So the
sparse axis is the bone index inside each column: the batch is an array over the 26 directions of
sparse vectors over the bones with values the 4×4 blocks ("higher rank is an array of these").
The skinned vertices then mix bones by the weights: their tangents are denser, sparse only where a
vertex's weights are all outside the subtree.

The manual C++ Jacobian is exactly this structure: per (bone, parameter) block, about 20 nonzero
blocks instead of 22 × 26.

## How it fits vectorized forward mode

`VecTangent K I X XI` asks of the batch `col : XI → I → X` (linear) and `ofCols`, `ext`; the
relation also asks `NormedAddCommGroup XI`, `NormedSpace K XI` (the engine's prefix layout gives
every type its instances). A sparse batch is a lawful additive group only in a canonical form
(strictly increasing indices, no stored zeros: then structural equality is equality of the dense
forms). Two ways:

1. Canonical sparse batches: every operation renormalizes (drops exact zeros); the group laws and
   the norm by transport from the dense form through the bijection to canonical representatives.
   Proofs per operation against `toDense`.
2. Relax the relation: `HasVecFwdFDeriv` only reads the batch through `col`; the normed structure
   on `XI` could be replaced by `[Add XI] [SMul K XI] [Zero XI]` (no laws: the specification is
   by columns). The engine's argument pairing (`argPrefix`, `mkPre`) is positional and would
   follow. This avoids canonical forms entirely: a sparse batch with stored zeros is fine.

Option 2 looks better: vectorized forward mode never needs the batch's algebra, only its columns.

The rules then need sparse kernels: a dense matrix times a sparse batch column (`A *ᵥ dX` with
`dX` sparse in its rows: `matMul` restricted to the stored rows), the sum of two sparse batches
(merge), the spread `z ⊗ dY` with sparse `dY`. The result sparsity is the union of the operands'
(the support of a product's tangent). For `ht`'s bone loop, the tangent of `absolute_b` is the
tangent of `absolute_{parent b}` times `relative_b` plus `absolute_{parent b}` times the tangent of
`relative_b`: sparse supports propagate down the tree, which is the C++ structure.

## Gap (NumLean)

G33: a sparse vector/tensor type in NumLean (the format above, `Buffer`-backed arrays rather than
`Array`), with kernels: merge-add, scale, dense-sparse `dot`, sparse `axpy` into a dense tensor,
dense matrix × sparse matrix (stored rows), and a sparse `ofFn` (`ofFn` with a support).
