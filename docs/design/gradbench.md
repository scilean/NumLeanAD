# GradBench: the tool, the primals and their checks

GradBench is a benchmark suite for automatic differentiation: each **eval** (`llsq`, `gmm`, `ba`, …) is a numerical
program with one or more **functions** (the primal and its derivative), a set of inputs, and a validation against a
reference tool. A tool talks to an eval through GradBench's JSON-lines protocol. GradBench's hand-written C++ tool is
`tools/manual`, the reference for both the outputs and the run times.

This repository holds the twelve evals as Lean programs over NumLean's `Tensor` (the **primals**), with their
derivatives synthesized by `autodiff`, a GradBench tool that serves them, reference checks against `tools/manual`,
and scripts for timing and profiling. This document says what each part is, how to run it, and the decisions behind
the primals. The measurements are in `docs/performance/gradbench.md` (run times on GradBench's reference inputs) and
`docs/performance/primals.md` (where the time goes, against `tools/manual`). The `autodiff` command is
`docs/design/autodiff.md`; the tape form `docs/design/tape.md`; vectorized forward mode `docs/design/vectorized.md`;
the engine's limits that the primals work around `docs/design/engine-limits.md`.

## The files

| file | what |
|---|---|
| `Benchmarks/NumLeanADGradBench/<Eval>.lean` | the primals and their derivatives (`lean_lib NumLeanADGradBench`, not a default target) |
| `Benchmarks/NumLeanADGradBench/Common.lean` | the shared surface: the loop `sum`, the primitive `sqnorm` |
| `Benchmarks/NumLeanADGradBench/GradientDescent.lean` | the solver of `particle` and `saddle` (`cpp/gradbench/gd.hpp`) |
| `Benchmarks/NumLeanADGradBench/Json.lean` | the decoders of the inputs, `registry` and `prepare`, shared by the tool, the checks and the timing |
| `Benchmarks/NumLeanADGradBenchTool.lean` | the tool (`lean_exe gradbench`) |
| `Benchmarks/NumLeanADGradBenchTime.lean` | the timing driver (`lean_exe gradbench-time`) |
| `Benchmarks/gradbench/reference/*.json` | the reference inputs and outputs; `index.json` lists them in timing order |
| `Tests/NumLeanADGradBenchTests/<Eval>Test.lean` | the reference checks (`lean_lib NumLeanADGradBenchTests`, not a default target) |
| `Tests/NumLeanADGradBenchTests/HypothesesUseTest.lean` | checks the proof terms of `ba` and `ht` use their hypotheses only where the conditions arise |
| `Tests/NumLeanADGradBenchTests/ProgramsTest.lean` | the programs the engine synthesizes for the primals, pinned with `#guard_msgs` |
| `Benchmarks/scripts/gradbench_run.py` | runs one eval against the tool without the `gradbench` CLI |
| `Benchmarks/scripts/gradbench_reference.py` | generates the reference files from the `tools/manual` binaries |
| `Benchmarks/scripts/gradbench_manual_time.py` | times the `tools/manual` binaries on the reference inputs |
| `Benchmarks/scripts/gradbench_messages.py` | extracts the `evaluate` messages of GradBench logs, one file each |
| `Benchmarks/scripts/gradbench_replay.py` | replays evaluations of a GradBench log against a tool binary |
| `Benchmarks/scripts/gradbench_ab.py` | A/B of two `gradbench-time` binaries on extracted messages, interleaved |
| `Benchmarks/scripts/gradbench_site.py`, `gradbench_site.html` | a local results page from GradBench logs |
| `Benchmarks/scripts/prof/sampler.c`, `prof/symbolize.py` | a sampling profiler for machines where `perf` is not permitted |
| `Benchmarks/scripts/update_pins.py` | applies the diffs of failed `#guard_msgs` from a build log |

## How to run

**Reference checks.** `lake build NumLeanADGradBenchTests`. Each `<Eval>Test.lean` runs `checkAll` under `#eval`
and pins its `ok <file>` lines with `#guard_msgs`. A check decodes the file's `input` with `prepare`, exactly as the
tool does, runs every function of the eval that the file has an output for, flattens both JSON values to their
numbers, and applies GradBench's criterion `|a − b| / max 1 (|a| + |b|) ≤ 1e-4` to each pair. A mismatch, a shape
error, or a listed function without an implementation throws, so the build fails. The checks interpret the primals,
which is slow (`ba1` takes seconds); this is why the test library is not a default target.

**The tool.** `lake build gradbench` gives `.lake/build/bin/gradbench`. It links NumLean's native library through an
rpath relative to the binary (`$ORIGIN/../../packages/NumLean/.lake/build/lib`). A copied binary loses it: set
`LD_LIBRARY_PATH` to `.lake/packages/NumLean/.lake/build/lib`.

**One eval through the shim.** `python3 -I Benchmarks/scripts/gradbench_run.py <eval> [eval args]` (standard library
only) replaces the `gradbench run` intermediary. It starts `python/gradbench/gradbench/evals/<eval>/run.py` of a
GradBench checkout with `PYTHONPATH=python/gradbench`, starts the tool, pipes the messages line by line, logs each
to stderr, and prints one line per `evaluate` with the eval's verdict. The settings:

* `GRADBENCH`: the GradBench checkout (the default is a path on the original machine: set it).
* `TOOL`: the tool binary, default `.lake/build/bin/gradbench`.
* `PYTHON`: an interpreter with `numpy`, `scipy`, `pydantic` and `dataclasses_json`, default `python3`. A venv
  made with `python3 -m venv --system-site-packages …` and `pip install pydantic dataclasses-json` serves.

The evals validate against the `tools/manual` binaries, built with `make -C tools/manual bin/<eval> MULTITHREADED=no`,
except `particle` and `saddle`, which validate against constants of their `run.py`. No Docker is needed. The evals'
default `--min-seconds 1` makes the tool repeat each function for a second.

**Timing.** `lake build gradbench-time && taskset -c 3 .lake/build/bin/gradbench-time [--inputs llsq,lse-n128]
[--reps N]`. One row per reference input in `index.json` (`--inputs` keeps the files whose names contain one of the
substrings) and per function the tool serves. Each function is prepared by `prepare`, run once as a warm-up, then
`N` times (`--reps`, else `BENCH_REPS`, else 20) through the `@[noinline]` `call`, an opaque `IO` boundary so that
the compiler neither drops nor shares the pure computation. The table has the median and minimum time of the
computation in µs, the median time of encoding the result to JSON (timed apart), and the start of the output; the
header has the load average. `--message FILE [--reps N]` instead runs one `evaluate` message (as
`gradbench_messages.py` writes it) without encoding the result: what an A/B or a profile of the computation needs.
The driver is single-threaded: pin it to a quiet core.

**The C++ for comparison.** `python3 -I Benchmarks/scripts/gradbench_manual_time.py --gradbench <checkout> --reps 50
--taskset 3` runs each `tools/manual` binary on the reference inputs with `min_runs` set and reports the median and
minimum of the protocol's `evaluate` times, which exclude the output's encoding.

**GradBench's own runner and its logs.** At GradBench's default sizes, which are far larger than the reference inputs,
the numbers come from GradBench's runner (`gradbench repo run -o`, one log `<eval>/<tool>.jsonl` per eval and tool).
On such logs:

* `gradbench_site.py RUN_DIR OUT_DIR [--tools scilean,manual]` builds a page comparing the tools per evaluation
  (verdict, minimum, median and count of the `evaluate` timings); an optional `RUN_DIR/load.txt` is shown as the
  run's conditions.
* `gradbench_replay.py LOG.jsonl [--function F] [--desc D] [--runs N] [--seconds S] [--tool BIN] [--cpu C]
  [--first]` sends the selected evaluations, with their exact inputs, to a tool binary and prints the median and
  minimum of its timings.
* `gradbench_messages.py RUN_DIR OUT_DIR [--tool scilean]` writes each `evaluate` message to
  `<eval>-<function>-<description>.json`, for `gradbench-time --message`.
* `gradbench_ab.py A_BIN B_BIN MSG_DIR [--cpu 2] [--rounds 3] [--only s,t] [--budget-ms 300]` runs two
  `gradbench-time` binaries on a fixed suite of those messages, alternating A and B for several rounds, and reports
  the minimum over rounds of each median and A/B (above 1: B faster). The suite is listed in the script.

**Profiles.** `perf` is not permitted on the machine the tools were built for (`perf_event_paranoid` above 2).
`prof/sampler.c` is an `LD_PRELOAD` library: every `PROF_US` µs of CPU time (default 200) a `SIGPROF` handler records
the program counter, and at exit the samples go to `PROF_OUT.samples` and the memory map to `PROF_OUT.maps`. Build
it as a shared library (`cc -O2 -shared -fPIC -o sampler.so sampler.c`). `prof/symbolize.py PREFIX [--top N]
[--lines]` maps the samples to functions through `nm` (and to source lines through `addr2line` with `--lines`) and
prints self time per function. `gradbench_replay.py` preloads the sampler into the tool only when
`PROF_PRELOAD=…/sampler.so PROF_OUT=prefix` are set; `gradbench-time --message` is the usual target.

**Regenerating the references.** `python3 -I Benchmarks/scripts/gradbench_reference.py --gradbench <checkout>`
runs the `tools/manual` binaries on inputs drawn after `np.random.seed(31337)` per eval, at the small sizes of the
script (`--gradbench-defaults` uses GradBench's default size lists instead), and writes
`Benchmarks/gradbench/reference/<eval>-<size>.json` and `index.json`. The files carry the source
`tools/manual 4bac478`. `particle` and `saddle` have no `tools/manual` binary (GradBench's `tools/manual/evals.txt`):
their files hold the `expect` constants of the evals' `run.py`.

**Pins.** When a change alters printed programs pinned with `#guard_msgs`, `python3 -I
Benchmarks/scripts/update_pins.py LOG` applies the diffs of a build log to the files; review the result with
`git diff`.

## The evals

Every eval of GradBench has a primal, every function the tool serves is checked against the reference, and every
derivative is synthesized by `autodiff` (the rows say what is computed apart from the engine). The primals are
generic over the scalar (`{R Rs : Type} [RealModelOps R Rs]`, no `ToReal`) and run at `Float64`.

| eval | primal | functions served | reference files | how the derivative is obtained |
|---|---|---|---|---|
| hello | `square (x : R) : R` | `square`, `double` | 2 | `∇!` of `square` |
| llsq | `primal (x : R^[m]) (n : Nat) : R` | `primal`, `gradient` | 12: n ∈ {16, 64}, m ∈ {4, …, 128} | `∇!`; both loops in tape form |
| lse | `primal (x : R^[n+1]) : R`, `Tensor.logSumExp` | `primal`, `gradient` | 3: n ∈ {4, 16, 128} | the rule of `logSumExp`: `softmax` |
| ode | `primal (x : R^[n]) (s : Nat) : R^[n]` | `primal`, `gradient` | 4: n ∈ {4, 16}, s ∈ {1, 10} | `∇!` of the last component; `odeFun` and `rk4Step` are primitives |
| det | `primal (ell : Nat) (A : R^[ell, ell]) : R` | `primal`, `gradient` | 3: ell ∈ {2, 3, 5} | `autodiff` of the recursion `detByMinor` (`ell ≥ 1`) |
| kmeans | `cost (points : R^[n, d]) (centroids : R^[k+1, d]) : R` | `cost`, `dir` | 2 | `J` by `∇!` at the primal's assignment; the Hessian's diagonal from the cluster sizes, by hand; the distances are kernel launches (`minDists`, `sqDists`) |
| gmm | `objective (alpha : R^[k+1]) (mu q : R^[k+1, d]) (l : R^[k+1, LTri d]) (x : R^[n, d]) (m : Nat) (gamma : R) : R` | `objective`, `jacobian` | 2: d ∈ {2, 10}, k = 5, n = 10 | `∇!` in the four parameters; the points' terms by one matrix product `x *ᵥ W` |
| lstm | `objective (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b]) (seq : R^[c+1, b]) : R` | `objective`, `jacobian` | 3: l ∈ {2, 4}, c ∈ {4, 16}, b = 7 | `∇!` in `(W, E)` |
| ba | `objective (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2]) (obs : Obs n m p) : R^[p, 2] × R^[p]` | `objective`, `jacobian` | 1: ba1 (n = 49, m = 7776, p = 31843) | per observation, the pullback of `reprojErrObs` at the two unit cotangents (a `2 × 15` block); hypotheses checked on the data; the objective is two kernel launches (`reprojErr`, `wErr`) |
| ht | `objectiveSimple (theta : R^[26]) (model : Model R Rs nv nt) (corr : LookupMap np nv) (points : R^[np, 3]) : R^[np, 3]`; `objectiveComplicated` adds `(us : R^[np, 2])` and takes `corr : LookupMap np nt` | `objective`, `jacobian` | 2: hand1, small, simple and complicated | forward mode: the `theta` columns in one vectorized pass (`vecFwdDeriv` at the identity), the complicated variant's barycentric columns in two forward passes; hypotheses checked on the data |
| particle | `primal (w₀ : R) : R` (`rr`) | `rr`, `ff`, `fr`, `rf` | 1: w₀ = 0, the eval's constant | the step count decided on the primal, the Euler recursion with it fixed differentiated (`eulerR`, `eulerF`) |
| saddle | `primal (s : R^[2]) : R^[2] × R^[2]` (`rr`) | `rr`, `ff`, `fr`, `rf` | 1: s = (1, 1), the eval's constant | inner derivatives by `∇!`/`∂!`; the outer one by the envelope theorem at the inner maximiser |

What NumLean lacks that the primals work around, in words:

| eval | NumLean gap and the workaround |
|---|---|
| all with sums | `Float64` has no lawful additive monoid, so Mathlib's `∑` does not typecheck in a program run at `Float64`: every sum is the loop `NumLeanADGradBench.sum` |
| llsq | no scalar `sign` in `ROps`: written as an `if` |
| lse, gmm, kmeans | `Tensor.maxEntry` is defined on `R^[n + 1]` only: `lse`'s input is `R^[n+1]`, `gmm`'s components `R^[k+1]`, and `kmeans`'s centroids follow the same convention |
| det | no minor or submatrix operation and no views: the minor is a copy made by `Tensor.ofFn` |
| gmm | no `log Γ` in `ROps`: a finite recurrence at the half-integers it is needed at (`logGammaHalf`) |
| lstm | no `sigmoid` in `ROps` (`1 / (1 + exp (−x))`, unfolded into the gates); a numeric literal in an index tuple elaborates as `ℕ`, so the layout's positions are typed constants (`weight : Fin 2`, …) |
| lstm, ba | no views: `ba` gathers a camera and a point into small tensors, `lstm` writes a layer's row of the state entry by entry with `set` |
| ba | no decidable `≠` on a generic scalar: the reference's `sqtheta != 0` is `0 < rot.dot rot` |
| ht | `Tensor.LookupMap` certifies the bound only: the parents-before-children order of the hand model is assumed, not checked |

## The tool

The tool answers as `scilean`, the name it has in GradBench. It reads messages from stdin and writes one response per
line:

* `start` → `{id, tool: "scilean"}`.
* `define` → `{id, success}`, `success` when the module is in `NumLeanADGradBench.registry`.
* `evaluate` → `prepare module function input` decodes the input into `Float64` tensors; every size is checked
  against the others, and a mismatch is an error. The function then runs `min_runs` times and until `min_seconds`
  have passed (defaults 1 and 0), through `call`. The response has one `{"name": "evaluate", "nanoseconds"}` per run
  and the first run's output, encoded after the loop in the eval's shape: `ba`'s objective in the repeated
  `reproj_error`/`w_err` form of `ba.hpp` and its Jacobian as `SparseMat`'s `rows`/`cols`/`vals` of the first
  observation; `ht` as flat residuals and Jacobian rows; `ode` as the vector; `saddle` as four numbers; `gmm`'s
  Jacobian as `alpha`, `mu`, `q`, `l`; `lstm`'s as one flat array; the rest a number or an array.
  An unknown function answers `{id, success: false, error: "not implemented"}`; a decoding error answers its message.
* Any other message is acknowledged with `{id}`.

`ba`'s and `ht`'s Jacobians are proved under hypotheses on the data (a nonzero rotation vector, a nonzero depth, a
rotation outside the small-angle branch). `prepare` asserts them on the input with `domainCheck` before it serves the
Jacobian, and throws on a degenerate input; the reference inputs satisfy them.

A prepared function has two stages: applying it computes the result (the timed part, as GradBench's C++ tools time
the computation alone) and returns a thunk that encodes it. The thunk is a runtime object, not a second `Unit →`
argument, because the compiler would eta-expand a function returning a function and the first application would then
do no work.

## Decisions behind the primals

* **Sums.** `NumLeanADGradBench.sum n f` is a `for_all_fast h : i in 0...n` loop adding `f (finOfMem i h)`
  (NumLean's `ForAllIn'.forAllIn'`: the bound is erased, the counter unboxed), in the left-to-right order of
  NumLean's `Tensor.sumExp`. One helper, differentiated through the `forAllInAcc` rules once `for_all_simp` unfolds
  the `do` block (`sum_eq_forAllInAcc`). The other loops (Horner in `llsq`, the minimum in `kmeans`, the steps and
  layers of `lstm`, the bones of `ht`) are `for_all_fast` as well; `ode`'s steps are a `Fin.foldl`.
* **The `n + 1` convention.** `lse` takes `R^[n+1]`, `kmeans` takes centroids `R^[k+1, d]` and `gmm` has `k + 1`
  components, as `Tensor.maxEntry` needs. `kmeans` starts its minimum at the distance to centroid `0`, where the
  reference starts at `+∞`.
* **`det`** recurses on `m` with `R^[m+1, m+1]`, so the base case is `A[0, 0]` without casts; `primal 0 _ = 1`. The
  alternating sign is `sign j`, a constant of the column index. `autodiff` differentiates the recursion: one level
  with the level below as a local rule, the theorem by induction on `m`.
* **Branches on values** have no derivative rule (an engine limit). The discrete decision is taken on the primal
  and the smooth function with it fixed is differentiated: `kmeans`'s assignment (`argmin`, then `assignedCost`),
  `particle`'s number of Euler steps before the crossing (`run`, then the recursions `eulerR`, `eulerF` on that
  number, with the inner `∇ₓ p` a primitive, `accelR` or `accelF`). `saddle`'s solver makes many such decisions, so
  its outer derivative is the envelope theorem at the inner maximiser, not the derivative through the iterations.
  The solver's objective returns what it decided, and the gradient is taken at that, so nothing is decided twice.
* **No `ToReal R`** in any primal.
* **`gmm`** keeps GradBench's packed `l` (the strict lower triangle, column by column) as NumLean's
  `TriangularIndex d 1 .lower .colMajor` (the notation `LTri d`, not an `abbrev`: E20), whose storage is the
  eval's layout, so the Jacobian has GradBench's layout. `(Q_k (x_i − μ_k))_r = (x Q_kᵀ)_{i,r} − (Q_k μ_k)_r`, so the
  `n (k + 1) d` entries are one product `x *ᵥ W` with `W[j, (k, r)] = Q_k[r, j]` (`qBlocksT`), as JAX's tool
  computes it: the `O(n k d²)` work and its pullback `xᵀ *ᵥ dXW` run in NumLean's matrix kernels. The loop form of
  the C++ stays as `objectiveLoops` (`compTerm`, `pointTerm`, `sumPoints`), the reference of the hand-written tape.
* **`lstm`** folds the sign into the accumulation (`total −= …`, `loss = total / (b c)`), uses the reference's
  unshifted `log (Σ exp + 2)` (`Tensor.sumExp`) and `ROps.tanh`. `stepBody` takes `((W, E), s)` as one tuple, the
  loop's packed variable, for the same reason.
* **Reference sizes.** `gmm`: d ∈ {2, 10}, k = 5, n = 10, m = 0, γ = 1. `lstm`: l ∈ {2, 4}, c ∈ {4, 16}; b = 7
  follows from the text. GradBench does not seed `lstm`'s generator; the script seeds it with 31337.
* **Index maps** are `Tensor.LookupMap`, checked by `mk?` in the decoders and read by the functional `get` in the
  primals: `ba`'s observations, `ht`'s parents (`22` is the root's), triangles and correspondences.
* **`ba`**: the vectors of one observation are NumLean's small tensors (`SmallTensor R h(11)`, `h(3)`, `h(2)`),
  gathered from the `Tensor` data; the helpers are `@[inline]`, so that at `Float64` they are straight-line scalar
  code. `reprojErr` is an `ofFn` over the observations of `reprojErrAt` (a small tensor each), read as the rows of
  `R^[p, 2]` (`rowsOfSmall`): one projection per observation.
* **`ht`** has 22 bones. The primals write the literal `22` in their types: the engine's matcher unfolds the
  abbreviation `nBones` in terms but not in the loop state's type, and the `forAllInAcc` rule then does not match.
  The skeleton is a loop over `boneStep` (one bone, written into its row). The skinning is
  `pos = S (B M) + 1 tᵀ`: `S = model.skin` the weights times the base positions as a sparse matrix (built when the
  model is loaded), `B` the bone transforms (one `Tensor.batchMatMul` over the bones), `M` the mirroring, rotation
  and scale. The complicated variant's positions on the triangles are the sparse product `bary *ᵥ pos`.
* **Kernel launches in the primals.** Where a primal is a loop over many entries it is a `Tensor.ofFnK` in the
  generic definition, with `@[jit_precompile Float64]` so that the tool runs code compiled with the module:
  `kmeans` (`minDists`, the minimum over the centroids a loop of the kernel; `sqDists` for the assignment) and `ba`
  (`reprojErr`, `wErr`). The engine differentiates a definition with a site as it is (`docs/design/kernels.md`,
  "Kernel sites"), so there is one definition per primal. `ht`'s residuals on the triangles (`baryResiduals`) are a
  `Tensor.ofFn`, not a site: their kernel would read the lookup maps of the mesh, and NumLean has no typed launch
  from scalar-generic code for a kernel with a buffer of integers.
  `Kernel.lean` has the `@[kernel_rewrite]` equations the translator needs (`sum` as a fold, reads at a
  `TriangularIndex`).
* **Norms.** Squared norms are `Tensor.dot` (`sqnorm` in `gmm`), a scalar loop in `kmeans` (`sqDist`, no temporary
  `P_i − C_j`), `SmallTensor.dot` in `ba`; the solver's norms are `RNorm.rnorm`.
* **The executables' roots** (`NumLeanADGradBenchTool.lean`, `NumLeanADGradBenchTime.lean`) are plain files, not
  `module`s, importing the module-system library. There `MonadExcept.ofExcept` clashes with
  `NumLeanADGradBench.ofExcept`, which is therefore written qualified.

## Open

* `saddle`'s outer derivative is the envelope theorem, not the nested AD through the solver that the eval asks for.
  It needs a rule for a branch on a value.
* `ode`'s `rk4Step` is written with tensor sums and scalings; the fused entrywise form is faster as a primal and
  slower as a gradient (`docs/performance/primals.md`, E7).
