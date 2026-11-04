# The GradBench tool `numlean`, its shim and the decisions behind the primals

## The tool

`lake build gradbench` → `.lake/build/bin/gradbench` (`lean_exe gradbench`, root `NumLeanADGradBenchTool.lean`;
links `NumLeanADGradBench`, rpath to NumLean's native library so the binary runs directly). It speaks
GradBench's JSON-lines protocol (`CONTRIBUTING.md`, "Protocol") like `tools/scilean/Main.lean`: `start` →
`{id, tool: "numlean"}`; `define` → `{id, success}` for the twelve modules of `NumLeanADGradBench.registry`
(name, implemented functions, primal); `evaluate` → `NumLeanADGradBench.prepare module function input`
decodes the input into `Float64` tensors (`NumLeanADGradBench/Json.lean`; every size checked, a mismatch is an
error) and the primal runs `min_runs` times and until `min_seconds` through the `@[noinline]` `call`, one
`{"name": "evaluate", "nanoseconds"}` per run, the first output encoded in the eval's shape (ba: the repeated
`reproj_error`/`w_err` form of `ba.hpp`; ht: flat residuals; ode: the vector; saddle: four numbers; the rest a
number); functions without an implementation (`gradient`, `jacobian`, `dir`) answer
`{id, success: false, error: "not implemented"}`. `hello/double` is the tool's only gradient, `2x` by hand,
so that `hello` passes end to end. Other messages are acknowledged with `{id}`.

## The shim

`scripts/gradbench_run.py <eval> [eval args]` (stdlib only, `python3 -I`) replaces the `gradbench run`
intermediary locally: it starts `python/gradbench/gradbench/evals/<eval>/run.py` in the GradBench checkout
(`GRADBENCH`, default `/home/lecopivo/Documents/gradbench`; the evals validate against `tools/manual/bin/*`,
built with `make -C tools/manual bin/<eval> MULTITHREADED=no`, or against constants in their `run.py` for
`particle` and `saddle`) with `PYTHONPATH=python/gradbench`, and the tool (`TOOL`), pipes the messages line by
line, logs them to stderr and prints a per-evaluate table with the eval's `analysis` verdict. `uv` is not
installed here; the evals need `numpy`, `scipy`, `pydantic` and `dataclasses_json`, so `PYTHON` points at a venv
(`python3 -m venv --system-site-packages …; pip install pydantic dataclasses-json`). No Docker needed.

### Outcome (2026-11-03, smallest sizes the evals accept)

| eval | eval args | define | primal evaluation | validated (`analysis`) | other request |
|---|---|---|---|---|---|
| hello | — | ok | `square` ×4, `double` ×4 | all valid | — |
| llsq | `-n 16 -m 4` | ok | `primal` ok | valid | `gradient`: success false, "not implemented" |
| lse | `-n 4` | ok | `primal` ok | valid | `gradient`: not implemented |
| det | `-l 2` | ok | `primal` ok | valid | `gradient`: not implemented |
| ode | `-n 4 -s 1` | ok | `primal` ok | valid | `gradient`: not implemented |
| kmeans | `-k 2 -n 8 -d 2` | ok | `cost` ok | valid | `dir`: not implemented |
| gmm | `-d 2 -k 5 -n 10` | ok | `objective` ok | valid | `jacobian`: not implemented |
| lstm | `-l 2 -c 4` | ok | `objective` ok | valid | `jacobian`: not implemented |
| ba | `--min 1 --max 1` (ba1) | ok | `objective` ok | valid | `jacobian`: not implemented |
| ht | `--min 1 --max 1 --model small --variant simple` / `complicated` | ok | `objective` ok | valid (both) | `jacobian`: not implemented |
| particle | — (w = 0) | ok | `rr`, `ff`, `fr`, `rf` ok (one primal) | all valid | — |
| saddle | — (start = (1, 1)) | ok | `rr`, `ff`, `fr`, `rf` ok | all valid | — |

The evals' default `--min-seconds 1` makes the tool repeat each primal for a second. All twelve evals exit 0.

## Timing: `gradbench-time`

`lake build gradbench-time && taskset -c 3 .lake/build/bin/gradbench-time [--inputs llsq,lse-n128] [--reps N]`
(`BENCH_REPS` is the default for `--reps`, 20). A compiled, single-threaded driver: one row per reference input
(`index.json`), the primal decoded by `NumLeanADGradBench.prepare` exactly as in the tool, one warm-up, then
`reps` calls through the `@[noinline]` `call` (an opaque `IO` boundary, so the compiler neither drops nor shares
the pure call); median and minimum wall time in µs and the start of the output; header with the load average.
The `#eval` reference checks interpret the primals (`ba1` takes 3 s there); the driver's compiled code is
30–100× faster than the interpreter's generic path. The quiet numbers are in `benchmarks/GRADBENCH.md`.

## Decisions

- Sums are `NumLeanADGradBench.sum n f`, a `for_all_fast h : i in 0...n` loop adding `f (finOfMem i h)`
  (NumLean's `ForAllIn'.forAllIn'`: erased bound, unboxed counter), not `∑ i, f i`: `Float64` has no
  `AddCommMonoid` (no `LawfulAddMonoidOps`), so `Finset.sum` does not typecheck in a program that runs at
  `Float64`. One helper, differentiated through the `forAllInAcc` rules (G1). The other loops of the primals
  (Horner, `kmeans`'s minimum, `lstm`'s steps and layers, `ht`'s skeleton, `det`'s expansion) are
  `for_all_fast` as well, a pair state in one mutable variable where there are two.
- `lse` takes `R^[n+1]` and `kmeans` takes centroids `R^[k+1, d]`, the convention of `Tensor.maxEntry` (G2); the
  reference's `+∞` initial minimum is replaced by the distance to centroid `0`.
- `det`: `R^[m+1, m+1]` recursion on `m` (so the base case is `A[0, 0]` without casts); `primal 0 _ = 1`; the
  alternating sign is the second component of the fold state (no `^`).
- No `ToReal R` anywhere.
- `gmm` keeps GradBench's packed `l` (column-major strict lower triangle) and indexes it with
  `triIdx i j : Fin (triSize d)` whose bound is a proved lemma (`triIdx_lt`, `nlinarith` + `omega`), so the
  jacobian will come out in GradBench's layout; `k + 1` components for `Lse.primal`.
- `lstm` folds the sign into the accumulation (`total −= …`, `loss = total / (b c)`), uses the reference's
  unshifted `log(Σ exp + 2)` (`Tensor.sumExp`), and `ROps.tanh`.
- `gmm`/`lstm` reference sizes: gmm d ∈ {2, 10}, k = 5, n = 10, m = 0, γ = 1; lstm l ∈ {2, 4}, c ∈ {4, 16}
  (b = 7 bits follows from the text); lstm's generator is seeded 31337 once (GradBench's is unseeded).
- Index maps are `Tensor.LookupMap` (checked `mk?` in the decoders, functional `get` in the primal): ba
  observations, ht parents (`22` = root), triangles (three maps), correspondences.
- ba's `reprojErr` is one `ofFn` over `R^[p, 2]`, so `project` runs twice per observation (no tensor-of-tensors
  `ofFn` over `Fin p` producing `R^[2]` rows in the surface); same pattern in ht's `posedRelatives` (the Euler
  matrix per entry). Correctness first; the engine's `ofFn` rule decides sharing.
- ht fixes `nBones = 22` (an `abbrev`; `omega` needs the bound restated as `b.val < 22`); its skinning stays a
  `sum 22 (w · sum 4 …)` because a single `matMul` would need a stacked `R^[22, 4, 4]` operand (G12).
- Squared norms are `Tensor.dot` of a row built by `ofFn` (gmm, kmeans, ba), solver norms `RNorm.rnorm`, matrix
  products `Tensor.matMul` where both operands exist as tensors (ht).
- particle/saddle: the inner derivatives are hand-written (closed-form `∇p`, a forward-mode pass through the Euler
  loop, `∂f/∂y`, and the envelope gradient `∂f/∂x` for the outer descent) in a marked section, as stand-ins until
  `data_synth` does nested AD; the solver and the Euler loop are structural recursions on a fuel the callers pass
  (`solverFuel`, `eulerFuel` = 10⁸, never reached), returning the current iterate when exhausted, instead of the
  reference's unbounded `while`.
- particle/saddle reference data are the evals' own `expect` constants (`run.py`), since `tools/manual` has no
  binaries for them (`tools/manual/evals.txt`); the four function names share one primal.
- The test library is not a default target (`lake build NumLeanADGradBenchTests`; its `#eval`s interpret the
  primals, ba1 alone takes 3 s), so that `lake build` stays the AD library.
- `MonadExcept.ofExcept` clashes with `NumLeanADGradBench.ofExcept` in non-`module` roots: qualified there.
- The exe roots are plain files (not `module`), importing the module-system library normally.
