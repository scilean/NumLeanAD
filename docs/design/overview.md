# NumLeanAD: design overview

How the parts of the library fit together, and where each is described. The file map is `docs/STRUCTURE.md`.

## The relations

A derivative is a relation between a function and a program that computes its derivative
(`NumLeanAD/AD/HasFwdFDeriv/Basic.lean`, `NumLeanAD/AD/HasRevFDeriv/Basic.lean`), over a field `K` with `[RCLike K]`
and normed spaces:

- `HasFwdFDeriv K f f'`: `f' x dx` is the pair of `f x` and the derivative of `f` at `x` in the direction `dx`.
- `HasRevFDeriv K f f'`: `f' x` is the pair of `f x` and the pullback, the adjoint of the derivative at `x`. The
  adjoint is taken in NumLean's `AdjointSpace` (`NumLean/Mathlib/AdjointSpace/`), an inner product up to an
  equivalent norm.
- `HasRevFDerivUpdate K f f'`: as `HasRevFDeriv`, but the pullback adds to a cotangent it is given:
  `(f' x).2 dy dx = dx + df' x dy`. The reverse engine works in this relation, so that a variable used several times
  accumulates its cotangent instead of building it from zero.

A rule is a theorem in one of these relations, tagged `@[data_synth]`. The functions `fwdFDeriv`, `revFDeriv` and
`revFDerivUpdate` are the derivatives that the relations determine.

## The engine

`data_synth` (`NumLeanAD/Meta/Tactic/DataSynth/`) solves a goal `R K f ?f'`: it walks the body of `f`, applies a rule
at every node, and returns `f'` with a proof. It is written on `Lean.Meta.Sym` and keeps the sharing of the input:
every `let` of the source gives a bounded number of `let`s of the output. The same engine is available as simprocs
(`fwdFDeriv_simproc`, `revFDeriv_simproc`, `revFDerivUpdate_simproc`) that rewrite `fwdFDeriv K f` and
`revFDeriv K f` to the program. The engine does not depend on NumLean. `docs/design/engine.md` has its design;
`docs/design/engine-limits.md` lists the limits met by the rules.

## Two tiers of a scalar

NumLean has two tiers of classes on a scalar `R`. Programs use the operations (`RealModelOps R Rs`, `ROps R`), which
`Float64` has. Proofs need the laws (`ToReal R`, `LawfulRealModelOps R`), which only exact models such as `ℝ` have.
The relations need Mathlib's classes (`RCLike R`, `NormedSpace R X`), which the laws give: `rclikeOfOps R`
(`NumLeanAD/Rules/NumLean/Basic.lean`) builds `RCLike R` from them, as a definition introduced with `letI`, not an
instance.

So a rule for `Tensor` is stated and proved at a generic `R` with the laws. A derivative program must use only the
operations, so that it runs at `Float64`. `assuming` (`NumLeanAD/Meta/Tactic/Assuming.lean`) bridges the two: it
elaborates a term under assumed lawful instances, computes the derivative, and checks that the result does not
depend on them. `docs/design/tensor-rules.md` has the rules and `assuming`.

## User-facing commands

- `autodiff foo in x y` (`NumLeanAD/Meta/Autodiff.lean`) turns a function into an AD primitive: it generates the
  derivative programs of `foo` and the rules that call them, so that the engine does not unfold `foo` at a call
  site.
- `derive_ad_structure S` (`NumLeanAD/Meta/Deriving/`) gives a structure the instances and rules that `Prod` has.
- The notation `∂`, `∂>`, `<∂`, `∇` states derivatives; `∂!`, `∂>!`, `<∂!`, `∇!` compute them
  (`NumLeanAD/Meta/Notation/Deriv.lean`).

`docs/design/autodiff.md` describes all three.

## Experimental parts

- Vectorized forward mode, a batch of tangents in one pass, and sparse batches: `docs/design/vectorized.md`.
- Reverse mode with an explicit tape (`HasRevFDerivTape`): `docs/design/tape.md`.
- Derivatives of monadic programs (`StateT`, `ReaderT`, references in `IO`): `docs/design/monadic.md`.
- Forward and reverse mode of the kernels of NumLean's kernel language, the library `NumLeanADKernel`:
  `docs/design/kernels.md`.

## Benchmarks

The GradBench evals are written over `Tensor` in `Benchmarks/NumLeanADGradBench/`, with a GradBench tool and timing
executables: `docs/design/gradbench.md`. Measurements are in `docs/performance/`: the engine's scaling
(`engine.md`), the GradBench evals (`gradbench.md`) and where the time of the primals and their derivatives goes
(`primals.md`).
