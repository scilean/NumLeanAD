# Vectorized forward mode and sparse batches: decisions and open items

Vectorized forward mode differentiates a function along a batch of tangents in one pass: the primal runs once and every
tangent of the batch is carried beside it. A Jacobian is one pass at the batch of the basis vectors. The relation is
`HasVecFwdFDeriv` (`NumLeanAD/AD/HasVecFwdFDeriv/`), the rules over NumLean's `Tensor` are
`NumLeanAD/Rules/NumLean/VecFwd.lean` (dense batches) and `VecFwdSparse.lean` (sparse batches), the sparse batch is
`NumLeanAD/Data/Sparse/Batch.lean`. How `autodiff` generates the programs (`(rules := vfwd)`, `(rules := svfwd)`) is
`docs/design/autodiff.md`; the engine that runs the rules is `docs/design/engine.md`.

Everything in this area is proved: no `sorry` in the files above.

## The relation

* A **batch** of tangents of `X` indexed by `I` is a type `XI` with columns `VecTangent.col : XI → I → X` and
  `VecTangent.ofCols : (I → X) → XI` (the class `VecTangent K I X XI`).
* `HasVecFwdFDeriv K I f f'` says, for `f' : X → XI → Y × YI`: `(f' x dX).1 = f x`, and column `i` of the output batch
  is the derivative of `f` at `x` applied to column `i` of `dX`. The specification is column by column.
* `VecSpread` gives the outer product `spread a z` of a batch of scalar tangents `a` with a vector `z`. The rule of
  `•` needs it for the tangent of the scalar factor.
* `HasVecFwdFDeriv.of_fwd` builds a batched rule from a forward rule and a computation of the columns. The `Tensor`
  rules are proved this way or through `hasVecFwdFDeriv_from_hasFDerivAt`.

Decisions:

* **Columns, not a tensor product.** Old SciLean's `HasVecFwdFDeriv` stated the batch as a `TensorProductType X W XW`,
  with the derivative applied to `dx ⊗ w` and linearity of `f' x` as a field. That form was rejected: the rules read a
  batch only column by column, so a smaller class suffices, and the column specification makes linearity a
  consequence instead of a field.
* **A batch has operations, not laws.** `VecTangent` asks of `XI` only `[BatchOps XI]` (`+`, `0`, `-`, binary `-`) and
  `[SMul K XI]`; the laws are stated on the columns as fields (`col_zero`, `col_add`, `col_neg`, `col_sub`,
  `col_smul`, `col_ofCols`). A normed group structure on `XI` was rejected: a sparse batch with stored zeros or
  unmerged entries has no lawful `+`, and at `Float64` there is no `AddCommGroup` to build one from (see "Sparse
  batches").
* **`BatchOps` does not extend `SMul`.** `BatchOps K XI extends SMul K XI` was rejected: the search for `Zero X` then
  tried `BatchOps ?K X` and timed out.
* **The batch type is an `outParam`.** The engine builds the prefix of every intermediate value's type and must find its
  batch from the type alone.
* **`VecTangent.Ext` is separate.** A batch determined by its columns is needed only by `vecFwdFDeriv` (the function,
  defined by choice) and its simproc `vecFwdFDeriv_simproc`. The relation and `data_synth` do not need it, so a sparse
  batch, which is not `Ext`, still works.

Instances: `I → X` (the reference instance, low priority), pairs (componentwise), and on `Tensor`: `R^[M]` for a
scalar (`vecTangentScalar`), `R^[J, M]` for `R^[J]` (`vecTangentTensor`, column `m` the tangent `m`), so that the batched
derivative of a linear map is the map applied to the matrix.

## The engine

`data_synth` runs `HasVecFwdFDeriv` on the forward engine (`synthFwd`). The forward engine finds the tangent's type
from the output, counts the binders of the domain block for any type (`relArity`), and pairs the batch types of two
blocks by position (`argPrefix`). Programs come from `vecFwdFDeriv_simproc` (dense, needs `Ext`) or from
`data_synth% (HasVecFwdFDeriv R I f)`, the output of the relation as a term (any batch).

One trap is fixed in the rule files: the rule compiler compares the instances in a premise's codomain syntactically,
so the scalar's `NormedSpace R R` must be the same term in every rule. `VecFwd.lean` and `VecFwdSparse.lean` make
`NormedField.toNormedSpace` a local instance of priority 2000, the path the generic rules use.

## The rules

* Generic (`AD/HasVecFwdFDeriv/`): `id`, `const`, `comp`, `let`, `Prod.mk`, `Prod.fst`, `Prod.snd`, `+`, `-`, `neg`,
  `•` (with `VecSpread`), `*`, `/`, `⁻¹`, `^`, division by a constant, `ite`, `dite`, `Fin.foldl`; the arity lemmas
  `HasVecFwdFDeriv.fn_rule_of_uncurried₁` to `₄` for `autodiff`.
* Dense on `Tensor` (`VecFwd.lean`): `dot`, `x[i]`, `Tensor.ofFn`, `exp`, `sin`, `cos`, `sqrt`, `log`, `Tensor.matMul`
  (matrix by matrix), `forAllInAcc`, `•` of a tensor by a scalar. `Platform.select` has a rule in
  `Rules/NumLean/Platform.lean`.
* Sparse on `Tensor` (`VecFwdSparse.lean`): `x[i]`, `exp`, `sin`, `cos`, `sqrt`, `log`, `dot`, `Tensor.matMul`, `•`,
  `Tensor.ofFn`, `forAllInAcc`. A bilinear operation has one lemma, `hasVecFwdFDeriv_sparse_bilinear`: the batch of
  `B (f x, g x)` is `map (B (y, ·)) dZ + map (B (·, z)) dY`.

Cost decisions:

* `ofCols` on `R^[J, M]` computes each column once into a `Vector` and reads the matrix from it. Reading the column
  function per entry was rejected: it recomputed the column (in `ht`, two `matMul`s) for every entry.
* The `ofFn` rules compute each entry's value and batch once.
* The pair instance's `ofCols` calls the column function once per component.

## Sparse batches

A sparse batch stores `(direction, value)` entries for the directions that move a value. `SparseDir n` is the batch
index; `SparseRep n X = List (Fin n × X)`, sorted by direction, is the representation; `SparseBatch n X` is the batch
type. The batch denoted is `SparseRep.toFun` (at direction `i`, the sum of the values stored at `i`). `+` is the sorted
merge (`SparseRep.merge`), `-` and `•` are `map`s over the stored values. A linear step of the program touches only
the stored directions.

* **The representation is the batch.** Two representations of one batch (a stored zero, an unmerged entry) are
  harmless, because a batch is read only through its columns.
* Canonical sparse batches (strictly increasing indices, no stored zeros, every operation renormalizing) were
  rejected: each operation would need a proof against the dense form, and the canonical form buys nothing the
  column laws do not give.
* The quotient of representations by the batch they denote was rejected: the merge respects "denotes the same batch"
  only for an associative and commutative addition, so the quotient needs `X`'s addition laws; at `Float64` there are
  only NumLean's operations, and a lawful-class argument would stay in every program (`assuming` requires the result to
  be free of the assumed instances).
* **`SparseBatch` is a `def`, not an `abbrev`.** Rule patterns unfold reducible definitions, the batch types the engine
  synthesizes from `VecTangent` do not, so a reducible name for `List` does not match.
* **Concrete instances at `R` and `R^[I]`** (`vecTangentSparseScalar`, `vecTangentSparseTensor`, as for the dense
  batches). A rule whose variables appear only inside `rclikeOfOps R` gets a copy of an instance in its pattern, which
  does not match the let-bound `RCLike` instance of a goal under `assuming`.
* A sparse batch is not `VecTangent.Ext`, so `vecFwdFDeriv` does not apply. `autodiff (rules := svfwd)` reads the
  program off the relation with `data_synth%` and names it `foo.sparseVecFwdDeriv`.
* `Tensor.ofFn` stacks the entries' batches over the union of their directions (`SparseBatch.stack`).

`Data/Sparse/Vector.lean` holds `SparseVector R n`, a separate prototype of a sparse vector for NumLean (an array of
indices, an array of values; `add`, `smul`, `dotDense`, `addInto`, checked against `toDense` in
`Tests/NumLeanADNumLeanTests/SparseTest.lean`). Nothing in the engine uses it, and the order of the indices is a
convention its operations assume, not a field.

## Tests

`Tests/NumLeanADNumLeanTests/VecFwdTest.lean`: the dense pass at the identity batch equals forward mode per direction
at `Float64`; the batched pullback of `x ↦ A *ᵥ x`; `x ↦ x₀ x₁ + x₀` and a `vq` primitive over a sparse batch (the
sparse Jacobian equals the dense one). `Tests/NumLeanADTests/Sparse/BatchTest.lean`: the merge at `Float`, and the
program the engine emits over a sparse batch.

## Where it is used

GradBench `ht` (`Benchmarks/NumLeanADGradBench/Ht.lean`): every stage has `(rules := fwd vfwd)`, and `jacobianSimple`
is one pass of `objectiveSimple.vecFwdDeriv` at the identity batch `eye26`, and `jacobianComplicated` is one pass
of `residualsBary.vecFwdDeriv` plus two forward passes for the barycentric columns. Measured on 2026-11-06
(`gradbench-time --inputs ht-simple`, one core, machine not recorded, load about 4 from another user): the
vectorized pass 19.7 ms, 26 forward passes one per column 14.2 ms; the per-column form (`jacobianSimpleCols`) was
removed on 2026-12-10, after the bone transforms became one `Tensor.batchMatMul`. Other GradBench numbers: `docs/performance/gradbench.md`.

The time of the vectorized pass was read off the program, not profiled: the `ofFn` rule allocates one `R^[26]` per
entry (1632 entries per `skinStep`, 22 bones), the batch tensor is assembled entry by entry, and the `matMul` rule runs
2 × 26 small `matMul`s per product.

## Vectorized reverse mode

`vecRevFDeriv K I f x = (f x, fun dY => ofCols fun i => (∂f x)† (col dY i))` (`AD/HasVecFwdFDeriv/Rev.lean`) is the
first form: `vecRevFDeriv_eq_revFDeriv` (by `rfl`) states it through `revFDeriv`, so the reverse engine synthesizes
it; the forward pass runs once and the backward pass once per cotangent column. `vecRevFDeriv_of_tape` gives the same
with a tape (`docs/design/tape.md`).

## Open

* **Batched products.** The batch of `dA *ᵥ x` contracts the middle axis of the batch matrix
  `R^[(n × m) × M]`. NumLean has no kernel for it, so the `matMul` rule applies the forward formula per column (two
  `matMul`s) and reassembles the columns with `ofCols`. Wanted from NumLean: a batched (strided) `matMul` over a
  stacked operand. `y *ᵥ dZ` for all columns could be one `matMul` on the batch reshaped to `R^[m, k × M]`; `dY *ᵥ z`
  needs the batch axis moved before the contraction.
* **Small batches per entry.** An entry's batch is a heap `R^[26]`; a small fixed-size tensor for it would avoid the
  allocation.
* **Missing rules.** No vectorized rule (dense or sparse) for `matVecMul`, `vecMatMul`, `tanh`, `logSumExp`,
  `sumExp`, `replicate`, `reshape`, `reindex`, `Tensor.set`, the `MProd` projections or `SmallTensor`. A `Nat`-indexed
  `x[0]` (a numeral) has no rule in either dense or sparse mode.
* **Sparse batches in `ht`.** A bone's transform moves only under the parameters of its ancestors (about 5 of 26
  directions), a skinned vertex under those of its bones. `ht` does not use the sparse batch; the gain is not measured.
* **The sparse `x[i]` rule is an `fn` rule.** A `simple` rule on the variable does not match over a sparse batch; the
  cause is not understood.
* **The batched backward pass** (the second form of vectorized reverse mode): the batch flowing through the pullbacks,
  `A†` applied to the cotangent matrix as one `matMul`. It needs the reverse engine on a relation with batched
  cotangents, `HasVecRevFDeriv K I f (f' : X → Y × (YI → XI))`. The reverse engine is specialized to
  `HasRevFDeriv`/`HasRevFDerivUpdate` (the `Update` form, the restriction lemmas, `Decomposition`, `Lens`), so its
  generalization is the larger part; the accumulating form needs `XI` with in-place addition along the lens of the
  batch. With a tape, the tape is unchanged (the forward pass does not see the batch) and only the backward pass is
  batched.
