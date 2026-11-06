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

## Sparse batches, sparse in the direction index (`NumLeanAD/Data/Sparse/Batch.lean`, 2026-11-06)

What is sparse in `ht` is the direction, not the bone: a bone's transform moves only under the
parameters of its ancestors (about 5 of 26), a skinned vertex under those of its bones. So the
batch is a list of `(direction, value)` entries, values in `X` (any `X`: a tensor, a pair, a
scalar), and every linear operation on the batch is a `map` over the stored values.

`SparseBatch n X` is the quotient of the representations (`SparseRep n X = List (Fin n × X)`, kept
sorted, the sum a merge) by the batch they denote (`i ↦` the sum of the values stored at `i`). The
quotient is a lawful vector space without canonical forms (stored zeros and unmerged entries are
harmless), normed through the dense form (`NormedAddCommGroup.induced`, `NormedSpace.induced`).
`VecTangent K (SparseDir n) X (SparseBatch n X)` and `VecSpread` for every `X`; the engine runs
vectorized forward mode on it unchanged (`Tests/NumLeanADTests/Sparse/BatchTest.lean` pins the
program of `x.1 * x.2 + x.1`: merges and scalings of sparse batches). All proved.

What blocks running it: at `Float64` there is no `AddCommGroup`, only NumLean's operations, and
the quotient's sum needs the addition laws of `X` (the merge respects "denotes the same batch" only
for an associative, commutative addition), so a quotient over operations alone cannot be built,
and a lawful-class argument would stay in every program (`assuming` requires the result free of
the assumed instances). The way through is the note's option 2: relax `HasVecFwdFDeriv` to read
the batch only through `col`, with `XI` carrying operations (`Add`, `Zero`, `Neg`, `SMul K`) and no
laws, the laws of `col` as the class's fields. The relation's prefix changes (the batch's instance
block), which `argPrefix`/`mkPre` would follow. Then the rules of the Tensor primitives for a
sparse batch (each a `map` of the forward rule's tangent over the stored directions), and
`autodiff (rules := vfwd)` generic in the batch instance.

Expected gain in `ht` (not measured): the bone loop and the skinning compute each tangent for the
directions that move it (≈5 of 26 per bone) instead of all 26; the overhead is the merge (per
addition, linear in the stored directions) and one allocation per stored entry.

### Update: option 2 done (branch `ad/vec-ops`)

`VecTangent K I X XI` now asks of the batch only its operations, `[BatchOps XI]` (`+`, `0`, `-`)
and `[SMul K XI]`, with the laws of `col` as the class's fields (`col_zero`, `col_add`, `col_neg`,
`col_sub`, `col_smul`, `col_ofCols`); `ext` moved to `VecTangent.Ext`, needed only by
`vecFwdFDeriv` (the function by choice, behind the notation and `vecFwdFDeriv_simproc`, which
synthesizes it as a trailing instance). Dense batches get `BatchOps` from their group
(`BatchOps.ofAddCommGroup`) and are `Ext`. The sparse batch is now the representation itself,
`SparseRep n X` (the quotient is gone): `+` the merge, `-` and `•` maps, computable over `X`'s
operations. The engine needed no change (a batch's block in the prefix is its type, `BatchOps`,
`SMul` and `VecTangent`, synthesized from the last).

Still to do for `ht`: a way to extract a program over a sparse batch (not `vecFwdFDeriv`, which
needs `Ext`; e.g. `autodiff (rules := vfwd)` generic in the batch instance, the program read off
the relation), and the Tensor primitives' rules for a sparse batch (each a `map` of the forward
rule's tangent over the stored directions).

Extraction: `data_synth% (HasVecFwdFDeriv R (SparseDir n) f)` (the engine's output, its proof
`Meta.check`ed) under `assuming`; `VecFwdTest.lean` runs `x ↦ x₀ x₁ + x₀` on a sparse batch at
`Float64` (the stored directions only). Remaining for `ht`: the Tensor primitives' rules for a
sparse batch.

### Update: the Tensor rules and `autodiff (rules := svfwd)` (2026-11-06, night)

`Rules/NumLean/VecFwdSparse.lean`: `x[i]`, the scalar functions, `dot`, `*ᵥ`, `•` (one lemma for a
bounded bilinear `B`: the batch `map (B (y, ·)) dZ + map (B (·, z)) dY`), `ofFn` (the entries'
batches stacked over the union of their directions), the loop. `autodiff (rules := svfwd)`:
`foo.sparseVecFwdDeriv` (the program read off the relation with `data_synth%`, after the
primitive's conv on the function). `VecFwdTest.lean`: the Jacobian of `x ↦ vq (exp xᵢ · xᵢ)` over a
sparse identity batch at `Float64` equals the dense pass.

Traps met (each cost a probe): the batch type must be a `def`, not an `abbrev` (`SparseBatch` over
`SparseRep`): rule patterns unfold reducible definitions, the batch types the engine synthesizes do
not; a rule whose variables appear only inside `rclikeOfOps R` gets a copy of an instance in its
pattern, which does not match the let-bound `RCLike` instance of a goal under `assuming`: concrete
instances at `R` and `R^[I]` (as the dense `vecTangentScalar`/`vecTangentTensor`) expose them; a
`simple` rule on the variable did not match over the sparse batch, an `fn` rule does (not
understood); `x[0]` with a numeral is `Tensor`'s `Nat`-indexed `GetElem` (no rule in either mode).
