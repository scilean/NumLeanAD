# NumLeanAD

A Lean 4 library of automatic differentiation over NumLean's arrays (`Tensor`, written `R^[n]`, `R^[m, n]`). The
tactic `data_synth`, built on `Lean.Meta.Sym`, synthesizes a derivative (`HasFwdFDeriv`, `HasRevFDeriv`,
`HasRevFDerivUpdate`) as a program with a proof. The rules for `Tensor` are stated at a generic lawful scalar `R` and
proved; `assuming` and the `!` notation turn a derivative into a program over the operations of `R` that runs at
`Float64`. `autodiff foo in x y` makes a function of the user an AD primitive. The library `NumLeanADKernel`
differentiates the kernels of NumLean's kernel language.

## Where to read

- `docs/STRUCTURE.md`: the file map, one line per file or group of files (written by hand).
- `docs/design/overview.md`: how the parts fit together, and the index of the design documents.
- `docs/design/engine.md`: the `data_synth` engine: relations, rule compilation, the forward and reverse engines,
  the output, side conditions, the proof shape, what is supported.
- `docs/design/engine-limits.md`: the limits of the engine met by the rules (E1, E2, …; source comments cite them).
- `docs/design/tensor-rules.md`: the rules for `Tensor`, `assuming`, the shape every rule follows.
- `docs/design/autodiff.md`: `autodiff`, `derive_ad_structure`, the notation.
- `docs/design/vectorized.md`, `docs/design/tape.md`, `docs/design/monadic.md`, `docs/design/kernels.md`: the
  experimental parts.
- `docs/design/gradbench.md`: the GradBench primals, the tool and the scripts.
- `docs/performance/`: measurements (the engine's scaling, the GradBench evals, where the time of the primals goes).
- `docs/README.md`: building, the test and benchmark targets, the benchmark scripts.

## Conventions

- Builds: `lake exe cache get` first, then `lake build` (the library, `NumLeanADKernel` and the two test
  libraries). Never build Mathlib and never `lake clean`. The GradBench targets are not default targets:
  `lake build NumLeanADGradBench NumLeanADGradBenchTests gradbench gradbench-time`.
- Never edit NumLean (`.lake/packages/NumLean`). A missing or awkward thing in NumLean is reported to the owner with
  what is missing, where it was hit and a proposed signature; NumLean's gaps are not tracked in this repository. A
  general Mathlib fact goes to `NumLeanAD/Mathlib/`. A limit of the engine goes to `docs/design/engine-limits.md`
  under the next free E number.
- Rules are proved: no `axiom`, no `native_decide`. A statement believed false stays `sorry` with a
  `-- FALSE/INCOMPLETE: <why>` comment, never patched silently.
- A side condition the engine cannot discharge fails the rule. `set_option data_synth.sorrySides true` closes it
  with `sorry`, for exploration only. A test that is not about the side condition closes it with `silent_sorry`
  (`Tests/NumLeanADTests/SilentSorry.lean`), so that the build stays silent; the library never imports it.
- Every Tensor rule has a `<Op>RuleTest.lean` (the engine's output, pinned) and a `<Op>Test.lean` (the program
  extracted with `assuming`, run at `Float64` against finite differences) in `Tests/NumLeanADNumLeanTests/`.
- Derivatives and primals use NumLean's operations and kernels (`dot`, `axpy`, `matVecMul`, …), never hand-written
  numeric loops; multi-dimensional tensors `R^[n, m]` with `x[i, j]`, never flat indices by hand.
- In `NumLeanADKernel/` every theorem is over a generic scalar `R` with the lawful classes, never over `ℝ` alone.
- Every module starts with a docstring whose `#` heading says what the file is. After adding, moving or renaming a
  module, update `docs/STRUCTURE.md`. Every source file starts with the license header (Lean: the block comment
  before `module` or the imports, as in the neighbouring files).
- Timings run on a quiet machine, pinned to cores, with the machine and the date recorded; a number from a loaded
  machine is never presented as a result.
- Tests are run by category, not the whole suite at every step: the test library of the part you changed
  (`lake build NumLeanADTests`, `lake build NumLeanADNumLeanTests`, or a single module).
