# NumLeanAD: building and using

NumLeanAD is a Lean 4 library of automatic differentiation over NumLean's arrays. The short introduction is the root
`README.md`; this file has the details of building and using the library, and the list of the other documents.

## Build

```sh
lake exe cache get      # Mathlib's prebuilt files; Mathlib is never compiled locally
lake build              # the default targets
```

| target | kind | default | what it is |
|---|---|---|---|
| `NumLeanAD` | library | yes | the engine, the rules for `Tensor`, `autodiff`, `derive_ad_structure`, the notation |
| `NumLeanADKernel` | library | yes | AD of the kernels of NumLean's kernel language |
| `NumLeanADTests` | library | yes | the engine's tests and the benchmark harness |
| `NumLeanADNumLeanTests` | library | yes | the Tensor rules through the engine, and checks at `Float64` |
| `NumLeanADGradBench` | library | no | the GradBench primals |
| `NumLeanADGradBenchTests` | library | no | the primals at `Float64` against GradBench's reference outputs |
| `gradbench`, `gradbench-time`, `microbench`, `tapebench`, `finindexbench` | executables | no | the GradBench tool and timing programs (`docs/design/gradbench.md`) |

The tests are Lean files whose expected output is pinned with `#guard_msgs`: building a test library runs them.
`Benchmarks/scripts/update_pins.py LOG` applies the differences reported in a build log to the pinned outputs;
review the result with `git diff`.

NumLean is required from `git@github.com:scilean/NumLean.git`, pinned to a commit in `lakefile.lean`. A machine
without an SSH key for GitHub can fetch it over HTTPS with a token, as the CI does
(`.github/workflows/lean_action_ci.yml`):

```sh
git config --global url."https://x-access-token:<token>@github.com/".insteadOf "git@github.com:"
```

## Using NumLeanAD from another Lake project

```lean
-- lakefile.lean
package «my_pkg» where
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require NumLeanAD from git "https://github.com/scilean/LeanAD" @ "main"
```

The flags are NumLean's: specialised code is compiled in the calling package, and NumLean's rounding bounds describe
the code only when the C compiler does not contract `a * b + c` into an FMA. NumLean's `docs/README.md` explains them.

## Computing a derivative

The tactic proves a relation and fills in the derivative when it is a metavariable:

```lean
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => let y := x ^ 2; y + Real.sin x) f' := ⟨_, by data_synth⟩
```

The simprocs rewrite `fwdFDeriv K f`, `revFDeriv K f` and `revFDerivUpdate K f` to the engine's program
(`Tests/NumLeanADTests/DataSynth/SimprocTest.lean`):

```lean
example : fwdFDeriv ℝ (fun x : ℝ => x ^ 2 + Real.sin x) =
    fun x dx => (x ^ 2 + Real.sin x, 2 * x * dx + dx * Real.cos x) := by
  simp only [fwdFDeriv_simproc]
```

Write a square as `x ^ 2`: its derivative uses `x` once, that of `x * x` twice. The squared norm of a tensor is `‖x‖₂²`.

`simp` removes the `let`s of a function before the simproc sees them; `simp -zeta only […]` keeps them.

- `data_synth (disch := tac)` adds a tactic to the discharger of side conditions such as `x ≠ 0`.
- `set_option data_synth.check true` also runs `Meta.check` on the proof.
- `set_option data_synth.debugMatch true` reports how rules match.
- `set_option data_synth.sorrySides true` closes the side conditions it cannot discharge with `sorry`. It is meant
  for exploration; the declaration then reports that it uses `sorry`.

A failed synthesis names the subterm no rule applies to, and for each rule that was tried, its premise and the
subterm it failed on.

At a generic scalar `R`, a derivative program over NumLean's operations comes from `assuming`, from the `!` forms
of the notation, or from `autodiff` (`docs/design/tensor-rules.md`, `docs/design/autodiff.md`).

## Benchmarks

- The engine's scaling: `Benchmarks/scripts/bench.sh`, results in `Benchmarks/RESULTS.md`
  (`docs/performance/engine.md`).
- GradBench: the primals, the tool and the scripts are described in `docs/design/gradbench.md`; the measurements in
  `docs/performance/gradbench.md`.

## Documentation

- [`AGENTS.md`](../AGENTS.md): a brief description, where to read, the conventions.
- [`docs/STRUCTURE.md`](STRUCTURE.md): the file map.
- [`docs/design/overview.md`](design/overview.md): how the parts fit together.
- [`docs/design/engine.md`](design/engine.md): the `data_synth` engine; [`docs/design/engine-limits.md`](design/engine-limits.md):
  its limits met by the rules.
- [`docs/design/tensor-rules.md`](design/tensor-rules.md): the rules for `Tensor` and `assuming`.
- [`docs/design/autodiff.md`](design/autodiff.md): `autodiff`, `derive_ad_structure`, the notation.
- [`docs/design/vectorized.md`](design/vectorized.md), [`docs/design/tape.md`](design/tape.md),
  [`docs/design/monadic.md`](design/monadic.md), [`docs/design/kernels.md`](design/kernels.md): the experimental parts.
- [`docs/design/gradbench.md`](design/gradbench.md): the GradBench primals and tool.
- [`docs/performance/`](performance/): the measurements.
