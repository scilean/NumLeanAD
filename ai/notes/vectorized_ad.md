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

## Status (2026-11-06)

Proved and through the engine: `id`, `const`, `comp`, `let`, `Prod.mk/fst/snd`, `+ - neg`, `•`,
`*` of scalars; `Tensor.dot` (`z *ᵥ dY + y *ᵥ dZ`: a `vecMatMul` with the batch matrix).
`vecFwdFDeriv R (Fin 2) (fun x : R^[3] => x.dot x)` = `(x.dot x, x *ᵥ x' + x *ᵥ x')`.

Next: `getElem` (a row of the batch), `ofFn` (entries' `(value, batch)` stored once in a
`Vector`, as the reverse rule does), `*ᵥ` (matVecMul/matMul: one `matMul` with the batch), the
scalar functions (`exp`, `log`, `sqrt`, `sin`, `cos`, `tanh`), division, `if`, the loops
(`forAllInAcc`), `autodiff (rules := vfwd)`; then `ht`'s Jacobian as one pass with the identity
batch `R^[26, 26]`.

## Reverse

Vectorized reverse mode: `f' : X → Y × (YI → XI)`, a batch of cotangents pulled back together
(`ba`: two cotangents per observation). The same class serves (a batch of cotangents is a batch
of `Y`). To do after forward.
