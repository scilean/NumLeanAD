# Forward derivative benchmarks

## Methodology

Measured 2026-07-11 on an Intel Core i7-1280P (14 cores/20 threads), Linux x86-64, Lean
4.30.0 release `d024af0`. The benchmark source and runner are in `Benchmarks/FwdDeriv/`; they are
not under the `NumLeanAD` library and are not imported by `NumLeanAD.lean`.

The runner creates one readable Lean file for each family/size/mode and invokes a fresh
`lake env lean` process. Every reported wall time is the median of three runs. The import-only
baseline was 3.15 s for the core run and 3.27 s for the representative run. Wall times therefore
include process startup, imports, parsing, elaboration, and checking; they are not tactic-only
times. The profile counters printed by the tactic are in-process search metrics and should be used
to interpret scaling independently of the roughly 3.2 s startup/import floor. Raw per-run times,
generated source, and complete logs are retained by the runner but gitignored.

Modes:

| Name | Operation |
|---|---|
| `full` | Tactic, retained proof, normal kernel checking |
| `skip-kernel` | Full tactic under `set_option debug.skipKernelTC true` |
| `synthetic` | Validated synthetic search and synthetic tactic closure |
| `data` | Data-only `#fwd_deriv`, no declaration/proof commit |

No expected-time assertions were added. `profile := true` reports goals, cache hits, projections and
dimensions, lookups, candidates, failure classes, depth, and generated expression sizes. The
current finalization path reports `outputSize=0` and `proofSize=0` in every successful case; these
two counters are therefore instrumentation gaps, not measured zero-sized terms.

## Repeated multiplication

Left-associated repeated multiplication, median fresh-process seconds:

| Factors | Full | Skip kernel | Synthetic | Data-only | Full goals/candidates/depth |
|---:|---:|---:|---:|---:|---:|
| 3 | 3.301 | 3.390 | 3.415 | 3.298 | 3 / 2 / 3 |
| 9 | 3.461 | 3.444 | 3.420 | 3.503 | 9 / 8 / 9 |
| 17 | 3.748 | 3.622 | 3.521 | 3.749 | 17 / 16 / 17 |
| 33 | 4.982 | 4.996 | 3.945 | 5.038 | 33 / 32 / 33 |
| 65 | 13.346 | 13.263 | 4.637 | 13.662 | 65 / 64 / 65 |

Search counts are exactly linear: for `n` factors, full mode enters `n` goals, performs `n-1`
lookups/candidate attempts, and reaches depth `n`. Each lookup returns two candidates. Despite
linear search counts, full/data wall time grows sharply from 33 to 65. Skipping kernel type
checking does not materially improve it, so kernel checking is not the dominant cost. Synthetic
stays much closer to linear wall time (4.64 s at 65), indicating retained/generated proof terms or
their elaborator-side handling as the primary hotspot.

Synthetic mode enters `2n-1` goals and has no success-cache hits, while full/data enter `n` goals
and record `n-1` success-cache hits. This is a separate cache-effect anomaly worth investigating;
it does not outweigh proof retention at larger left-associated terms.

## Representative families

All values are median fresh-process seconds over three runs:

| Family | Size | Full | Skip kernel | Synthetic | Data-only | Profile summary |
|---|---:|---:|---:|---:|---:|---|
| balanced multiplication | 32 leaves | 3.660 | 3.617 | 3.812 | 3.858 | full: 6 goals, 5 candidates, depth 6, 5 cache hits |
| nested lets | 16 | 3.999 | 3.939 | 3.981 | 3.947 | full: 17 goals, 16 candidates, depth 17 |
| Pi output | `Fin 16` | 3.632 | 3.768 | 3.638 | 3.538 | 2 goals, no database lookup |
| finite sum | `Fin 16` | 3.461 | 3.569 | 3.502 | 3.499 | 2 goals, 1 candidate |
| projection to one leaf | 8 -> 1 | 4.525 | 4.490 | 4.285 | 4.261 | one projection, 2 goals, depth 2 |
| projection to sparse leaves | 8 -> 3 | 5.120 | 5.044 | 4.204 | 4.680 | one projection, 2 goals, depth 2 |
| unsupported application | 17 | 3.102 | 3.412 | 3.174 | 3.243 | expected failure; profile is not emitted on failure |

Balanced multiplication confirms that expression shape matters: 32 balanced leaves require only
depth 6 and five distinct candidate attempts because repeated equal subtrees hit the success cache.
In synthetic mode, success results without proof payloads are not reused: it enters 63 goals and
attempts 31 candidates, though depth remains 6.

Pi and finite-sum sizes are mostly hidden by structural/general rules: their search work is constant
for these symbolic forms. Nested lets scale linearly in both goals and depth. Projection performs one
compression and recursive work remains constant, but constructing/checking the structural projection
has visible cost above startup. Sparse projection full mode costs about 0.6 s more than one-leaf
projection at dimension 8.

Projection benchmarks at dimensions 16 and 32 were also attempted with `maxRecDepth 10000`; both
failed with `no forward-derivative rule completed for the symbolic output`. Dimension 8 succeeds.
This is a correctness/scaling boundary for Step 15, not a timeout assertion. Unsupported
`unknown (x * ... * x)` fails as intended in all modes; data-only is run as an expected nonzero Lean
process and checked for the specific no-rule diagnostic.

## Step 15 commands

Exact reproduction and focused follow-up commands, run from the repository root:

```sh
lake build NumLeanAD
lake env lean NumLeanAD/Meta/Tactic/FwdDeriv/CorrectnessTest.lean
python3 Benchmarks/FwdDeriv/run.py --suite core --repetitions 3
python3 Benchmarks/FwdDeriv/run.py --suite representative --repetitions 3
python3 Benchmarks/FwdDeriv/run.py --suite core --case left-mul --mode full --repetitions 3
python3 Benchmarks/FwdDeriv/run.py --suite core --case left-mul --mode synthetic --repetitions 3
python3 Benchmarks/FwdDeriv/run.py --suite representative --case projection-one --repetitions 3
python3 Benchmarks/FwdDeriv/run.py --suite representative --case projection-sparse --repetitions 3
python3 Benchmarks/FwdDeriv/run.py --suite representative --case unsupported --repetitions 3
```

For a single generated source, use the exact command represented by the runner logs, for example:

```sh
lake env lean Benchmarks/FwdDeriv/results/left-mul-65-full.lean
```

Step 15 should first profile proof construction/retention for left-associated multiplication rather
than kernel checking, then investigate why synthetic results bypass the success cache, why generated
size counters are never finalized, and why projection construction stops succeeding above dimension
8. Production code was not optimized during this benchmark step.

## 2026-07-11: first measured Step 15 optimization pass

This pass separates proofless validated-output reuse from the full-proof cache, defers recursive
certificate closure and complete type inference to the final commit, and computes generated sizes
only when profiling. `#fwd_deriv` and benchmark data mode now explicitly select synthetic validated
search. The synthetic cache stores only the generated output and is consulted only in synthetic
mode; a full search can therefore never be completed by a proofless cache entry. Focused meta tests
compare full and synthetic outputs and selected rules, check cache-hit output equivalence, and verify
that a subsequent full run still produces a retained proof.

Fresh-process medians over three runs (seconds), using the same host and runner methodology:

| Case | Mode | Before | After | After goals / candidates / cache hits / depth | Output / proof DAG size |
|---|---|---:|---:|---:|---:|
| left multiplication 33 | full | 4.982 | 3.651 | 33 / 32 / 32 / 33 | 148 / 689 |
| left multiplication 33 | synthetic | 3.945 | 3.389 | 33 / 32 / 32 / 33 | 148 / 0 |
| left multiplication 65 | full | 13.346 | 4.739 | 65 / 64 / 64 / 65 | 212 / 1201 |
| left multiplication 65 | synthetic | 4.637 | 3.849 | 65 / 64 / 64 / 65 | 212 / 0 |
| balanced multiplication 32 | synthetic | 3.812 | 2.932 | 6 / 5 / 5 / 6 | 106 / 0 |
| projection to one leaf 8 | full | 4.525 | 4.818 | 2 / 0 / 0 / 2 | 591 / 1087 |
| projection to one leaf 16 | full | failed | 10.815 | 2 / 0 / 0 / 2 | 1111 / 2071 |
| projection to one leaf 32 | full | failed | 134.476 | 2 / 0 / 0 / 2 | 2151 / 4039 |

The synthetic cache changes left multiplication from `2n-1` entered goals and no hits to `n` goals
and `n-1` hits. Balanced 32 changes from 63 goals, 31 candidate attempts, and no success hits to 6,
5, and 5 respectively. DAG-aware output/proof sizes are finalized after universe closure and remain
zero for the intentionally absent synthetic proof. Size traversal is skipped entirely unless
`profile := true`, for both the tactic and command.

Projection dimensions 16 and 32 exposed resource limits rather than a missing rule. The benchmark
now explicitly sets `synthInstance.maxSize 100000` and unlimited heartbeats, alongside its existing
`maxRecDepth`, so these generated, deeply nested product instances and certificates are measured
instead of being reported as stable search failure. Projection construction remains one-shot (one
projection, two entered goals). Sparse synthetic smoke measurements also completed at 8, 16, and 32
with dimensions `8->3`, `16->3`, and `32->3`; one-run times were 6.758 s, 14.647 s, and 102.723 s,
so they are diagnostic checks rather than three-run medians.

The principal remaining hotspot is projection certificate elaboration/checking: dimension 32 is
still superlinear despite constant search work. The completed leaf path is checked once rather than
after every composed projection, but final whole-certificate validation and nested product instance
elaboration dominate. Left-associated full mode now scales much closer to its linear search counts;
the remaining gap over synthetic mode is the required final complete proof validation and retention.

## 2026-07-11: Lean elaborator profiling

The runner now supports selected generated sizes (`--size`) and two off-by-default Lean profiler
modes. `--lean-profiler` adds `set_option profiler true`. `--trace-profiler` separately adds
`set_option trace.profiler true` and `set_option trace.profiler.threshold 50`; the threshold is
configurable but must be nonzero. Trace runs are rejected for left multiplication 65 and projection
dimensions 32 or larger until a smaller trace size has been verified. Profiler output has a dedicated
suffix under the runner's gitignored results directories (`*.lean-profiler.log` or
`*.trace-profiler.log`).

Commands run from the repository root (one fresh-process repetition each):

```sh
python3 Benchmarks/FwdDeriv/run.py --suite core --case left-mul --size 65 --mode full --repetitions 1 --lean-profiler --output Benchmarks/FwdDeriv/results-step15-profiler
python3 Benchmarks/FwdDeriv/run.py --suite representative --case projection-one --size 16 --mode full --repetitions 1 --lean-profiler --output Benchmarks/FwdDeriv/results-step15-profiler
python3 Benchmarks/FwdDeriv/run.py --suite core --case left-mul --size 17 --mode full --repetitions 1 --trace-profiler --trace-threshold 50 --output Benchmarks/FwdDeriv/results-step15-trace-profiler
python3 -m py_compile Benchmarks/FwdDeriv/run.py
lake build NumLeanAD
```

Profiler findings:

| Case | Wall / tactic | Top reported cumulative hotspots | Output file / bytes |
|---|---:|---|---|
| left multiplication 65 full | 11.611 s / 2.18 s | tactic execution 2.24 s; linting 162 ms; typeclass inference 143 ms; sharing 75.6 ms; elaboration 42.9 ms; type checking 33.5 ms | `results-step15-profiler/left-mul-65-full-1.lean-profiler.log` / 870 |
| projection to one leaf 16 full | 13.564 s / 8.23 s | tactic execution 8.25 s; typeclass inference 1.34 s; sharing 268 ms; type checking 125 ms; linting 107 ms; elaboration 72.4 ms | `results-step15-profiler/projection-one-16-full-1.lean-profiler.log` / 927 |
| left multiplication 17 full, trace threshold 50 ms | 4.247 s | whole example command 340 ms; definition value 330 ms; enclosing proof step 328 ms; `fwd_deriv` step 273 ms; outer `refine` 53 ms | `results-step15-trace-profiler/left-mul-17-full-1.trace-profiler.log` / 6,479 |

The trace remained bounded at 6.5 KB. Its nested `Elab.step` entries are enclosing views of the same
work, not additive timings, and it reported no finer tactic-internal span above 50 ms. No larger trace
was run, in particular not left multiplication 65 or projection 32.

These profiles strengthen the case for a narrowly targeted second pass on projection certificate
construction and nested-product typeclass inference: projection 16 spends 8.23 s in a tactic with
only two search goals, and Lean separately attributes 1.34 s to typeclass inference. They do not show
a comparably compelling second pass for left multiplication: after the first optimization, its
remaining measured work is predominantly the tactic/final proof path, while ordinary elaboration and
type checking are tens of milliseconds. Production code was not changed during this profiling pass.

## 2026-07-11: second projection certificate investigation

`trace.Meta.synthInstance` on projection-one 16 showed that structural theorem metavariables request
`FiberedAddTorsor` for the complete right-associated product. At every suffix, search considers the
homogeneous `instFiberedAddTorsor`, the `TopologicalFiberedAddTorsor.toFiberedAddTorsor` projection,
and `FiberedAddTorsor.instProd`. The selected answer is `instProd`, but its component goals repeat the
same overlapping search recursively; the trace contained 2,162 torsor-related lines.

Two production experiments were validated with `ProjectionTest.lean` before measurement and then
reverted:

- A projection-build-local `ExprMap` keyed by fully instantiated instance type reused only closed
  answers and bypassed caching for expression or universe metavariables. Projection-one 16 reported
  5.35 s tactic time and 1.20 s typeclass inference, versus 6.27 s and 1.17 s immediately before.
  The apparent wall/tactic variation did not reduce the separately measured inference hotspot.
- Direct recursive construction with `FiberedAddTorsor.instProd`, using synthesized component
  `AddGroup` and torsor instances and checking the constructed term against the requested type,
  increased projection-one 16 tactic time to 8.67 s with 1.10 s typeclass inference. Building and
  validating all suffix terms cost more than the generic selected-instance path.

At this point no safe measured speedup from either experiment was retained. There was no global
priority override, theorem application change, or production instance cache. Generated output/proof
DAG sizes and the single projection dispatch remained unchanged throughout (`16->1`: 1111/2071;
`16->3`: 1250/2336).

Fresh-process final-baseline runs, one repetition because dimensions 32 are resource-heavy:

| Case | 8 | 16 | 32 |
|---|---:|---:|---:|
| projection-one full | 7.839 s | 15.339 s | 146.003 s |
| projection-one synthetic | 5.304 s | 13.536 s | 70.954 s |
| projection-sparse full | 8.025 s | 29.375 s | process failed without diagnostics |
| projection-sparse synthetic | 4.610 s | 10.060 s | 77.738 s |

Host/import variation is material in these one-run wall times, so the profiler is the stronger
comparison. Final projection-sparse 16 full with `profiler true` took 11.840 s wall / 7.61 s tactic;
Lean attributed 1.02 s to typeclass inference, 359 ms to sharing, 225 ms to linting, and 87.7 ms to
type checking. The final projection-one 16 profile took 12.245 s wall / 6.27 s tactic with 1.17 s
typeclass inference. Results are under `results-step15-projection2-final-*`; the outputless
sparse-32-full failure is retained for diagnosis.

Conclusion for these two rejected experiments: projection-local closed-type memoization and direct
recursive `instProd` construction did not improve the workload, so neither implementation was
retained. In particular, the direct-construction experiment selected one known product instance and
eagerly built and checked every suffix. It is distinct from the general structural solver retained
below. Final proof closure and type validation remain in the one-shot projection path.

## 2026-07-11: retained structural product instance solver

The retained implementation is a general constructor-driven structural instance solver with a
context-safe cache, not the rejected direct `FiberedAddTorsor.instProd` construction above. It uses
registered structural instance constructors, constrains their prerequisites before caching, and
reuses results only in a compatible local context. If an instance target still has unresolved
out-parameters, it falls back to ordinary typeclass search; the actual projection boundaries assign
and constrain those out-parameters, so the measured projection cases use structural construction.

After `lake build NumLeanAD`, the runner started a fresh `lake env lean` process for every repetition.
Dimensions 8 and 16 use medians of three repetitions; resource-heavy dimension 32 uses one repetition.
All runs enable tactic profiling counters. Complete generated sources, logs, and CSV data are under
`Benchmarks/FwdDeriv/results-structural-solver/`. No trace-profiler run was needed.

| Case | Size | Step 15 full | Structural full | Step 15 synthetic | Structural synthetic |
|---|---:|---:|---:|---:|---:|
| projection-one | 8 | 7.839 s | 4.369 s | 5.304 s | 3.671 s |
| projection-one | 16 | 15.339 s | 9.390 s | 13.536 s | 7.848 s |
| projection-one | 32 | 146.003 s | 109.740 s | 70.954 s | 70.537 s |
| projection-sparse | 8 | 8.025 s | 5.629 s | 4.610 s | 4.427 s |
| projection-sparse | 16 | 29.375 s | 16.129 s | 10.060 s | 9.770 s |
| projection-sparse | 32 | failed without diagnostics | 276.594 s | 77.738 s | 97.141 s |

The fresh-process results show repeatable full-mode improvements at sizes 8 and 16, and sparse 32
full now completes. Synthetic sparse time changes little at 8 and 16 and regresses in the single
size-32 run. Startup/import time varied from 2.4 s to 11.1 s during this matrix, and the Step 15 size-32
values were also single runs, so size-32 wall-time ratios are directional rather than precise.

One-run `set_option profiler true` comparisons at dimension 16 separate ordinary typeclass inference
from total tactic execution:

| Case | Step 15 tactic / typeclass | Structural tactic / typeclass | Structural sharing / checking |
|---|---:|---:|---:|
| projection-one 16 full | 6.27 s / 1.17 s | 7.30 s / 451 ms | 375 ms / 187 ms |
| projection-sparse 16 full | 7.61 s / 1.02 s | 10.4 s / 530 ms | 600 ms / 146 ms |

Ordinary typeclass inference fell by 61% for projection-one and 48% for sparse, directly confirming
that repeated overlapping product-instance search was removed. Total tactic time varied in the other
direction in these individual profiler runs, especially for sparse. This is consistent with the
substantial run-to-run variation recorded in the overhead follow-up below and with residual time in
structural construction, certificate elaboration, final validation, and expression sharing; it does
not negate the typeclass reduction or the three-run fresh-process full-mode improvements.

| Projection | Size | Constructor builds | Cache hits | Ordinary synth calls | Full output / proof size |
|---|---:|---:|---:|---:|---:|
| one | 8 | 14 | 188 | 35 | 591 / 1087 |
| one | 16 | 30 | 412 | 67 | 1111 / 2071 |
| one | 32 | 62 | 860 | 131 | 2151 / 4039 |
| sparse | 8 | 16 | 309 | 35 | 722 / 1344 |
| sparse | 16 | 32 | 605 | 67 | 1250 / 2336 |
| sparse | 32 | 64 | 1197 | 131 | 2306 / 4320 |

Constructor builds, ordinary fallback calls, cache hits, and generated DAG sizes all scale roughly
linearly with product dimension; synthetic proof size remains intentionally zero. Wall time is still
strongly superlinear by dimension 32 despite constant tactic search work (two goals and one projection),
so final certificate construction and validation remain unresolved. The solver is retained because it
is general and context-safe, materially reduces the identified ordinary inference hotspot, improves
the repeated size-8/16 full measurements, and makes sparse-32 full complete. Sparse profiler variance
and the size-32 tail justify further focused optimization, not reverting to repeated ordinary search.

## 2026-07-11: structural instance overhead follow-up

The lower typeclass-inference totals did not explain the tactic-time regression. On the structural
solver worktree, projection-one 16 made 412 cache hits and sparse 16 made 605, so recomputing the
ordered local-instance fingerprint was tested by capturing it once in the projection dispatch reader.
Sequential fresh-process `profiler true` runs rejected the change:

| Case | Before tactic / typeclass | Fingerprint-once tactic / typeclass |
|---|---:|---:|
| projection-one 16 full | 5.09 s / 595 ms | 6.08 s / 1.30 s |
| projection-sparse 16 full | 9.93 s / 415 ms | 10.4 s / 463 ms |

The generated output/proof sizes and structural counters were unchanged. The experiment was reverted.
Earlier attempts to remove prerequisite or fixed-binder `inferType`/`isDefEq` checks were also reverted:
the prerequisite checks are needed to constrain constructor metavariables before cache insertion, and
the fixed-binder checks are needed for correct structural dispatch. Storing collected free variables in
cache entries was reverted after the cache-scope test stopped observing valid hits. No size-32 run was
justified: size 16 already exercised hundreds of hits, while prior size-32 profiles were resource-heavy.
Final whole-proof validation was unchanged throughout.

## 2026-07-11: retained `ProductProjection` bridge benchmark

This benchmark compared the legacy projection certificate path with the generic `ProductProjection`
bridge in the same binary before making the bridge the production default. The runner
emits `(productProjection := false|true)`, can append multiple invocations to one raw CSV, and has an
in-process warm mode containing distinct named declarations with identical shape/mask. Distinct
declarations prevent theorem-result reuse; six declarations provide one first use plus five warm
observations. Every fresh repetition is a separate `lake env lean` process. Sizes 8 and 16 have three
repetitions; resource-heavy size 32 has one bounded run.

Fresh-process wall medians (seconds):

| Family | Size | Full old | Full new | Synthetic old | Synthetic new |
|---|---:|---:|---:|---:|---:|
| projection-one | 8 | 4.217 | 4.168 | 3.937 | 4.108 |
| projection-one | 16 | 10.223 | 5.285 | 7.251 | 4.926 |
| projection-one | 32 | 106.751 | 13.031 | 57.341 | 7.801 |
| projection-sparse | 8 | 4.960 | 4.596 | 4.536 | 4.316 |
| projection-sparse | 16 | 15.125 | 6.268 | 9.907 | 5.545 |
| projection-sparse | 32 | resource failure | 12.698 | 87.472 | 10.124 |

Legacy sparse-32 full exited nonzero without Lean diagnostics after resource exhaustion. It was not
rerun: the retained failure log plus successful bounded new full run and old/new synthetic runs give
the useful size-32 comparison without repeating the expensive failure. The one new sparse-32 full run
followed an unusually slow 13.497 s import baseline, so its wall value should be treated as directional;
its internal tactic phases are still usable.

Warm full tactic times from Lean's profiler (milliseconds):

| Family/size | Path | First | Subsequent median | Subsequent p90 | Warm speedup |
|---|---|---:|---:|---:|---:|
| projection-one-16 | old | 5570 | 5540 | 5760 | - |
| projection-one-16 | new | 1460 | 1550 | 1640 | 3.57x |
| projection-sparse-16 | old | 11700 | 10900 | 11600 | - |
| projection-sparse-16 | new | 2360 | 2330 | 2630 | 4.68x |

There is no cold-to-warm reduction in either path. The generic bridge does not generate declarations
or maintain a cross-invocation theorem-result cache; each profile reports the same work and output.
Thus these warm measurements test repeated elaboration in one process, not a generated-declaration
cache hit. They also show that generic bridge application alone supplies the measured speedup.

One-run `set_option profiler true` results at size 16 (seconds except DAG sizes):

| Case/mode | Path | Total tactic | Final closure/type validation | Reflected construction | Bridge application | Structural instances | Output/proof DAG |
|---|---|---:|---:|---:|---:|---:|---:|
| one full | old | 5.51 | 2.489 | 0 | 0 | 0.320 | 1111 / 2071 |
| one full | new | 1.51 | 0.551 | 0.056 | 0.035 | 0.023 | 468 / 541 |
| one synthetic | old | 3.23 | 0.163 | 0 | 0 | 0.312 | 1111 / 0 |
| one synthetic | new | 1.12 | 0.164 | 0.049 | 0.019 | 0.021 | 468 / 0 |
| sparse full | old | 9.57 | 4.260 | 0 | 0 | 0.334 | 1250 / 2336 |
| sparse full | new | 2.27 | 0.888 | 0.060 | 0.048 | 0.021 | 501 / 634 |
| sparse synthetic | old | 6.14 | 0.371 | 0 | 0 | 0.413 | 1250 / 0 |
| sparse synthetic | new | 1.79 | 0.252 | 0.059 | 0.035 | 0.021 | 501 / 0 |

The old path's reflected/bridge columns are zero because it instead reports inclusive legacy
certificate construction. The new path reports 60 structural-instance cache hits and 20 ordinary
synthesis calls at size 16, versus 412/67 for legacy one and 605/67 for legacy sparse. Every measured
new profile has `productProjectionSuccesses=1`, `productProjectionFailures=0`,
`productProjectionLegacyFallbacks=0`, and `legacyCertificateConstructions=0`. Full and synthetic DAG
outputs agree within each path; synthetic intentionally has no proof.

Against the Stage 1 thresholds in `FwdDerivSymMRedesign.md`, the generic bridge passes the substantive
size-16 gates: warm full speedups exceed 2x, final validation is below 1.0 s for one and 1.5 s for
sparse, and root proof DAG reductions are 73.9% and 72.9%. The cold-generation <=1.5 s criterion is
not applicable because no declaration is generated. A generated declaration is therefore not needed
to establish the Stage 1 projection result, and the absence of a first/subsequent warm gap gives no
evidence that declaration caching alone would help. The long-term 500/750 ms warm targets are not yet
met. At size 32, new full final validation rises to 1.858 s for one and 2.955 s for sparse despite a
small bridge-application phase, so representation-dependent unfolding/checking still scales during
validation at larger dimensions. Recommendation: **retain** the generic bridge as the default, do not require
generated declarations before retaining it, and revise the next experiment toward reducing root
validation/representation cost rather than declaration-cache reuse.

The retained integration defaults `productProjection` to `true`, preserving
`(productProjection := false)` as the complete legacy MetaM path. Ordinary reflected applicability
failures automatically fall back to that path. Generated declarations are neither retained nor
retried; the measured 3.57x and 4.68x warm speedups come from the generic bridge itself.

Raw artifacts:

- fresh matrix: `Benchmarks/FwdDeriv/results-product-projection-2026-07-11/`
- warm distinct declarations: `Benchmarks/FwdDeriv/results-product-projection-warm-2026-07-11/`
- Lean profiler runs: `Benchmarks/FwdDeriv/results-product-projection-profiler-2026-07-11/`
- syntax smoke test: `Benchmarks/FwdDeriv/results-product-projection-smoke/`

## 2026-07-11: aggregate phase instrumentation

`profile := true` now records monotonic nanosecond totals and call counts for recognition/dependency
analysis, structural projection planning, structural instance synthesis, projection expression and
certificate construction, recursive search, theorem lookup/application, final closure/type
validation, proof DAG sizing, and goal commit. Clock reads and statistic updates are skipped when
profiling is disabled. Some projection subphases are intentionally nested under planning and search;
the call counts and top-level search timer make that containment explicit without emitting traces.

After a warm `lake build NumLeanAD.Meta.Tactic.FwdDeriv`, each bounded measurement below used a separate
fresh `lake env lean` process. These are one-run diagnostic profiles, not stable performance claims.
Complete generated inputs, logs, and CSV rows are under
`Benchmarks/FwdDeriv/results-phase-profile-2026-07-11-v2/`.

| Case | Mode | Wall | Dominant measured phases |
|---|---|---:|---|
| projection-one 16 | full | 9.808 s | search 3.259 s; final closure/type validation 2.389 s; planning 0.662 s |
| projection-one 16 | synthetic | 7.455 s | search 3.507 s; planning 0.667 s; structural instances 0.319 s |
| projection-sparse 16 | full | 14.771 s | search 5.492 s; final closure/type validation 4.353 s; planning 0.792 s |
| projection-sparse 16 | synthetic | 10.085 s | search 6.135 s; planning 0.798 s; structural instances 0.338 s |
| left-mul 65 | full | 4.715 s | search 0.693 s; final closure/type validation 0.376 s; database 0.296 s; theorem application 0.218 s |
| left-mul 65 | synthetic | 4.141 s | search 0.621 s; database 0.291 s; theorem application 0.208 s |

The projection expression timer nearly equals planning because leaf primal/CLM and derivative
certificate construction are interleaved; its nested HasTDeriv certificate timer separates 0.225 s
for projection-one and 0.268 s for sparse in full mode. Projection theorem assembly itself is small
(3.6 ms and 6.4 ms). Full versus synthetic isolates the dominant projection tail in final expression
closure and validation (2.389 s one / 4.353 s sparse versus 0.161 s / 0.286 s synthetic). For
left-mul, proof retention primarily adds final validation (0.376 s versus 0.010 s); goal commit and DAG
sizing remain small in every case.

Logs are in `results-structural-overhead-before-sequential` and
`results-structural-overhead-after-sequential`. No production optimization from this follow-up was
retained; the test hook was moved under `Internal`, and the constrained-outparameter test diagnostics
now accurately describe an assigned metavariable.

## 2026-07-11: rejected reusable generated declaration prototype

A second opt-in prototype generalized the complete generic `ProductProjection` bridge proof over all
referenced local types, explicit instances, functions, and runtime values, then attempted to insert it
as an opaque theorem. Its proposed persistent environment-extension entry contained a structural hash,
declaration name, and generalized-type fingerprint; reuse additionally checked the actual declaration
type definitionally before constructing a constant application. Names used a deterministic structural
hash plus a collision suffix, and declaration plus extension insertion was guarded by an environment
snapshot. Synthetic/data mode bypassed generation and retained the generic bridge.

The prototype was rejected and removed before retention. During theorem-body tactic elaboration Lean's
environment safety guard permits auxiliary declarations only below the theorem currently being defined.
Each attempted reusable sibling declaration failed with, for example,
`cannot add declaration _numlean_generated_projection.<hash> to environment as it is restricted to the
prefix warm_projection_one_16_full_0`. `withExporting` did not relax this guard. Nesting the declaration
below that prefix would make its name specific to one client theorem and therefore cannot provide the
required cross-declaration same-key reuse. No process-global cache or unsafe environment bypass was used.

The bounded size-16 fallback run confirmed unchanged generic behavior rather than a generated A/B:

| Case | Generic first / subsequent median | Generation attempts | Hits | Fallbacks per declaration | Final validation | Root proof DAG |
|---|---:|---:|---:|---:|---:|---:|
| projection-one 16 | 1.47 s / 1.51 s | 0 | 0 | 1 | 0.56-0.61 s | 541 |
| projection-sparse 16 | 2.36 s / 2.33 s (prior baseline) | 0 | 0 | 1 | about 0.90 s | 634 |

The instrumented generated counters remained zero because mutation was rejected before atomic cache
insertion; the temporary fallback counter was one for every declaration. Thus there was no warm
generated speedup and no reduction in final validation, failing both retention gates. Per the bounded
benchmark rule, size 32 was not run. The production tree retains only legacy and generic bridge paths.
