# Vectorized AD (forward first, then reverse, then reverse with a tape)

Asked by Tomas, 2026-11-06: vectorized forward and reverse mode, inspired by old SciLean's
attempt; `ht` (26 directions) is the test. Branch `ad/vec-fwd`.

## Old SciLean

`SciLean/AD/HasVecFwdFDeriv.lean`: `HasVecFwdFDeriv 𝕜 W f f'` with `f' : X → X ⊗ W → Y × Y ⊗ W`
over `TensorProductType 𝕜 X W XW` (the batch is the tensor product with a space `W` of
directions), the specification `df x dx ⊗ w = (f' x (dx ⊗ w)).2` plus linearity of `f' x`; the
rules are forward mode's with the tangent a batch (`y • dz + z ⊗ dy` for `•`); all proofs
`sorry_proof`; registered with `data_synth`'s lambda theorems.

## Here

- `VecTangent K I X XI` (`AD/HasVecFwdFDeriv/Basic.lean`): `col : XI → I → X`, additive,
  `K`-homogeneous, extensional. A smaller class than `TensorProductType`: the batch is read column
  by column, which is all the rules need, and the specification is column by column:
  `col (f' x dX).2 i = fderiv f x (col dX i)` (so linearity is not a field). `X` is an `outParam`
  (the batch determines the tangent space).
- `VecSpread K I KI Y YI`: the outer product `spread dY z` (column `i`: `col dY i • z`), the batch
  of the tangent of a scalar factor of `•`.
- Instances: `I → X` (reference), pairs; on `Tensor` (`Rules/NumLean/VecFwd.lean`): `R^[M]` for a
  scalar, `R^[J, M]` for `R^[J]` (column `m` the tangent `m`), the outer product as `ofFn`.
- `HasVecFwdFDeriv.of_fwd`: a batched rule from the forward rule and the columns.
- Engine: the forward engine runs on the relation with three generalizations: the tangent's type
  from the output, `relArity` counting binders of any type of the domain block, `argPrefix`
  pairing the batch types of the two blocks by position. `data_synth` dispatches it to
  `synthFwd`; `vecFwdFDeriv_simproc`.

## Status (2026-11-06, evening)

Proved and through the engine (forward engine generalized: the tangent's type from the output,
`relArity`, `fwdTransport`, `argPrefix` pairing batch types, `mkPre` resolving a batch type from
`VecTangent`'s `outParam`): `id`, `const`, `comp`, `let`, `Prod.mk/fst/snd`, `+ - neg`, `•`
(`VecSpread`), `*`, `/`, `⁻¹`, `^`, division by a constant, `if`, `dite`; on `Tensor`: `dot`,
`x[i]` (a row of the batch), `Tensor.ofFn` (every entry's value and batch computed once), `exp`,
`sin`, `cos` (simple rules), `sqrt`, `log`. `autodiff (rules := vfwd)`: `foo.vecFwdDeriv` under a
batch index `M`, its uncurried theorem and `fn` rule (`AD/HasVecFwdFDeriv/Uncurry.lean`).
`VecFwdTest.lean`: the Jacobian in one pass at the identity batch equals forward mode per direction
at `Float64`.

Not yet: `*ᵥ` (matVecMul/vecMatMul/matMul) with both operands varying (the batch of `dA *ᵥ x`
contracts over the middle axis of the batch matrix: no NumLean kernel, G33; `A *ᵥ dX` with a
constant `A` is one `matMul` and is easy), the loops (`forAllInAcc`, `Fin.foldl`), `replicate`,
LookupMap reads; then `ht`'s primitives with `(rules := vfwd)` and the Jacobian as one pass.

Lessons: the batch type must be the `outParam` (the engine builds prefixes for intermediate
types and must find their batches); the instance paths of the scalar's `NormedSpace` must agree
across rule files (the matcher compares a premise's codomain instances syntactically: VecFwd.lean
prefers `NormedField.toNormedSpace` locally).

## Reverse

First form, done (`AD/HasVecFwdFDeriv/Rev.lean`): `vecRevFDeriv K I f x = (f x, fun dY => ofCols
fun i => (∂f x)† (col dY i))`, which `vecRevFDeriv_eq_revFDeriv` (by `rfl`) states through
`revFDeriv`: the reverse engine synthesizes it, the forward pass (closures or tape,
`vecRevFDeriv_of_tape`) runs once and the backward pass once per cotangent. `VecFwdTest.lean`: the
transposed Jacobian of `x ↦ A *ᵥ x` from the identity batch of cotangents at `Float64`.

Second form, not done: the batch through the pullbacks (`A†` applied to the cotangent matrix as one
`matMul`), the reverse engine on a relation with batched cotangents
`HasVecRevFDeriv K I f (f' : X → Y × (YI → XI))`, as the forward engine runs `HasVecFwdFDeriv`. The
reverse engine (`Rev.lean`) is specialized to `HasRevFDeriv`/`HasRevFDerivUpdate` (the Update form,
the restriction lemmas, `Decomposition`, `Lens`): its generalization is the larger part, and the
accumulating form needs `XI` with in-place addition along the lens of the batch. Reverse with a tape
in the second form: the tape is the same (the forward pass does not see the batch), the backward
pass batched.
