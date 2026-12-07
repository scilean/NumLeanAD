# Where the time goes: the primals and their derivatives against GradBench's C++ `manual`

Two investigations compared the GradBench primals of this repository and their synthesized derivatives with
GradBench's hand-written C++ tool `tools/manual`: one on 2026-11-06 at the reference inputs, one on 2026-11-17 and
2026-11-18 at GradBench's default sizes, which are far larger. This document gives the causes ranked, what was
changed in the code as a result, what is open, and then each investigation with its numbers. The run times on the
reference inputs are `docs/performance/gradbench.md`; the tool and the scripts are `docs/design/gradbench.md`.

**Two numberings.** In "The investigation of 2026-11-06", a label E*n* (E17, E29–E32, E34) is an engine limit of
`docs/design/engine-limits.md`. In "The investigation of 2026-11-17", F1–F3 are that investigation's findings and
E1–E12 its experiments; they are not engine limits, and that section names an engine limit as such (for example
"engine limit E38"). Gaps of NumLean are stated in words.

The C++ is compiled `-O3 -march=native -fopenmp` (one thread when pinned); GCC contracts `a * b + c` into FMA by
default. NumLean's C is compiled `-O3 -mfma -ffp-contract=off`, without `-march=native`. At `Float64` the programs are
specialized: unboxed doubles in the hot loops, arrays written in place (no copies from sharing were found in the
updates), no dictionary dispatch. The time goes into index arithmetic, small allocations, and work the C++ does not
do.

## The causes, ranked (as of 2026-11-18)

1. **`Nat` loop counters and `Nat` row-major offsets** (NumLean): the dominant cost of every loop-heavy primal
   (`kmeans`, `det`, `gmm` at large `d`, `llsq`, `ode`). F1, and `FinIndexBench`. NumLean's machine-word offsets
   and a machine counter for `Nat` loops (NumLean `132b211`, pinned 2026-11-18) removed most of it for reads and
   writes; the decode of `Tensor.ofFn` over a product index stays (see the last section).
2. **Small tensors on the heap** (NumLean): the whole of `ba`'s primal gap, and much of `ht`'s. NumLean's
   `SmallTensor` closes it for `ba` (E5); NumLeanAD has its AD rules and `ba` runs on it (E6).
3. **The derivative's overhead growing with the size**: `gmm`'s Jacobian with `k` (F2, F3: fixed by E2 and E3; what
   remains is small allocations per point and component) and `ht`'s Jacobian (forward passes recomputing the primal;
   no tangent sparsity).
4. **No views, whole-tensor rewrites** (NumLean): `det` copies every minor (E4, blocked); `lstm` rewrote the whole
   state per layer (fixed by E10 with `Tensor.set`).
5. **No fusion** (NumLean): `y + c • k` is two kernels, `softmax` evaluates `exp` twice; a fused form of `ode`'s RK4
   helps the primal and hurts the gradient (E7).
6. **Not levers**: `-march=native` (E1); the copies left in `gmm` are one per `ofFn` (the first write into a shared
   constant), not one per update.

## What was changed in the code

| change | where | label |
|---|---|---|
| zero laws of the products and NumLean's `zero_add`/`add_zero` as `@[data_synth_simp]` | `NumLeanAD/Rules/NumLean/MatVecMul.lean`, `Scalar.lean` | E30 (2026-11-06) |
| `Fin.rev_rev` in `ops_simp` | `NumLeanAD/Rules/NumLean/Scalar.lean` | E31 (2026-11-06) |
| every `autodiff` program `@[inline]` for the compiler (irreducible for the elaborator still) | `NumLeanAD/Meta/Autodiff.lean`, `addDefinition` | E32 (2026-11-06) |
| the accumulating rule over a tuple of named arguments | engine (`HasRevFDerivUpdate.restrictLens`) | E17 (2026-11-06) |
| `gmm`'s `triIdx`, `triSize` `@[inline]`; `kmeans`'s `sqDist` a scalar sum, no temporary vector | `Benchmarks/NumLeanADGradBench/Gmm.lean`, `KMeans.lean` | 2026-11-06 |
| AD of `SmallTensor` (the analytic hierarchy, the rules of `⊞`, reads, `dot`, `cross₃`, `•`), and `ba` on small tensors | `NumLeanAD/Rules/NumLean/SmallTensor/`, `Ba.lean` | E5, E6 |
| `gmm`'s `qTimesX` on one component's rows | `Gmm.lean` | F2 / E2 |
| projections of a tuple moved to right after its binding, in every `autodiff` program | `NumLeanAD/Meta/Tactic/DataSynth/HoistProj.lean` | F3 / E3 |
| the rules of `Tensor.set`; `lstm`'s `writeLayer` as a loop of `set`s | `NumLeanAD/Rules/NumLean/Set.lean`, `Lstm.lean` | E10 |
| aliases of the variable (a variable or a projection chain of one) inlined at the reverse engine's top level | `NumLeanAD/Meta/Tactic/DataSynth/Rev.lean`, `inlineDiscrete`, `isAliasValue` | E12 |
| the default discharger's `decide` stage for closed conditions; `autodiff` accepts `SmallTensor` arguments | `Discharge.lean` (`decideDischarge`), `Autodiff.lean` (`isModuleType`) | E6 |

## Open

* NumLeanAD: a rule for a contiguous read `⊞ i => x[off + i]` whose pullback adds the slice at once (`ba`'s
  Jacobian, E6). `qTimesX`'s pullback re-runs the inner sum of every row to rebuild its tape (F2, E9). The
  accumulating form of `writeLayer` through the caller's rule (E10). `ht` in place in `boneStep` and `skinStep`, and
  the global transform on the matched vertices only (2026-11-06). `ht` on `SmallTensor` needs `matMul` and vectorized
  forward rules for small matrices. A recursive primitive whose data binders depend on the level (engine limit E38,
  `det`, E4).
* `ht`'s Jacobian: one vectorized pass for the complicated variant was measured and not merged (E8); `ht` waits for
  NumLean's sparse tensors, to be rewritten as a sparse computation (decision of 2026-11-18).
* NumLean gaps: the decode of `Tensor.ofFn` over a product index in machine words; views with an `axpy` into a view
  and its entry-wise specification; fused kernels (`y + c • k` in place); small tensors beyond a few entries without a
  per-access index decode.

## The investigation of 2026-11-06 (reference inputs)

The generated C of the primals, the programs `autodiff` emits (printed at `Float64`) and their C, timings with
`gradbench-time` against `gradbench_manual_time.py`, and for `gmm` and `kmeans` a sampling profile
(`Benchmarks/scripts/prof/`). Figures marked *measured* were measured; the others are estimates read off the code.

### The baseline (2026-11-06)

Machine not recorded. Quiet, load average 1.0–1.2, pinned to one core, 50 reps, medians in µs.

| eval | input | primal | C++ | grad/jac | C++ |
|---|---|---:|---:|---:|---:|
| llsq | n64-m128 | 8.6 | 4.5 | 28.9 | 9.2 |
| lse | n128 | 0.6 | 0.6 | 1.8 | 0.4 |
| det | l5 | 4.4 | 0.5 | 20.9 | 2.7 |
| gmm | d10-k5-n10 | 15.2 | 2.6 | 95.7 | 4.2 |
| lstm | l4-c16 | 41.0 | 13.0 | 140.6 | 116.3 |
| ba | n1 (one block) | 4140 | 611 | 41888 | 4016 |
| ht | simple | 253 | 58 | 18222 | 243 |
| ht | complicated | 271 | 59 | 23558 | 247 |
| kmeans | k3-n16-d4 | 0.9 | 0.1 | 2.6 | 0.1 |

Not like for like: `ode`'s C++ gradient is a closed form in `O(n)` without RK4 (only the primal's 4.5× means
anything; the AD gradient is 3.3 primals). `kmeans`'s C++ `dir` is the closed-form Newton step in one pass;
NumLeanAD's is the assignment, the AD gradient and a counting pass (2–3× the work).

### NumLean: runtime and kernels

1. Product-index decoding on boxed `Nat`: `ofFn` and `getElem` at `Fin a × Fin b` decode the flat index with
   `lean_nat_div`, `mod`, `mul` and an out-of-line `Fin.succ`, 2.3 ns per element against 0.5 for a flat loop
   (*measured*, `microbench`). About a third of `det`'s primal; also `ht`, `gmm`, `kmeans`, `ba`.
2. `Nat` loop counters in `for_all_fast`: `llsq`'s backward step 2.5 ns against 0.57.
3. Small tensors on the heap with generic strided kernels: `R^[2]`, `R^[3]`, `R^[11]`, each operation a kernel
   call, about 20 per `ba` observation at about 6.5 ns. `ba`'s primal was 6.8× the C++.
4. No views: `det` allocates 205 times at ell = 5 (the minors), `kmeans` 80, the `ba` gathers; `lstm`'s `writeLayer`
   rewrote the whole state `R^[l, 2, b]` to replace one row (512 entries per step at l4-c16 against 32), likely the
   main part of its 3.2× primal gap (counted, not profiled).
5. Unfused kernels: `y + c • k` is `scal` then `axpy` (two allocations; `ode` 18 allocating passes per step against
   the C++'s 8); `softmax` computes `exp` twice per entry (`lse`).
6. NumLean's C without `-march=native` (no AVX): not measured here (E1 below measured it).

### The engine's output

1. Zero cotangents of a primitive with several named arguments (E17; first read as E29, withdrawn): `gmm`'s
   `qTimesX` allocated zeroed cotangents of its three arguments on each of 60 calls, `odeFun` 8 zero tensors per step,
   `ba`'s gathers zero `R^[11]`s. The hand-written tape of `gmm` accumulating into the caller's cotangent was 1.75×
   faster (*measured*, `tapebench`: 56 against 98 µs).
2. Products with a syntactically zero tangent (E30): `vmul A 0 + vmul dA B` in `ht`'s forward programs, a whole
   matrix product on zeros per bone; about 1.3–1.5× on its Jacobian.
3. `(finOfMem k h).rev.rev` in the reversed loops (E31, `llsq`); a single-variable gradient seeded with a zero
   tensor; loop state carrying values that pass through unchanged.

### `autodiff`'s programs

1. Not inlined for the compiler (E32): a program returned `(value, pullback)` from an out-of-line call, so the
   caller could not drop the unused value (about a third of `lse`'s gradient), and every call allocated the closure
   with every captured double boxed (about 7 allocations per call in `ba`, 12–15 heap objects per minor in `det`).
2. Recursion in closure form only: a fresh zero tensor per level (`df dy 0`); `det`'s gradient about 100 ns per minor
   against 21 for the primal.

### Missing features

* Vectorized forward mode (`X → X^[I] → Y × Y^[I]`): `ht`'s Jacobian was 26 forward passes, each recomputing the
  primal (about 36%). Expected about 2–2.5×.
* Tangent sparsity per bone: the C++ keeps the about 20 nonzero (bone, parameter) blocks. About 3–4× more on `ht`.
* Vectorized reverse mode (two cotangents per `ba` observation): about 1.5–2×.

### The primals

* `llsq`: accumulating powers, as the C++ does, gives two one-operation chains instead of Horner's multiply-add:
  primal 8.5 → 5.4 µs, but the engine differentiates and tapes the inactive power (engine limit E34), gradient 27.7
  → 162 µs. Reverted; Horner stays.
* `gmm`: `triIdx` and `triSize` were out-of-line `Nat` functions in the innermost loop (34% of the primal,
  profiled). They are `@[inline]`.
* `kmeans`: `sqDist` through a temporary vector. It is a scalar loop.
* `ht`: accumulate in place in `skinStep` and `boneStep` instead of rebuilding with `ofFn`; the global transform on
  the matched vertices only. Open.

### Step 1: E30, E31, E32 (2026-11-06)

The zero laws of the products and NumLean's `zero_add`/`add_zero` as `@[data_synth_simp]`, `Fin.rev_rev` in
`ops_simp`, the programs `@[inline]`. A/B against `master` (`47fdcef`), AMD Ryzen 9 9950X3D, `taskset -c 3`, three
interleaved rounds of 50 reps, the minimum of the medians; load average 1.2–1.9 (one busy core is about 1.0).

| eval | function | input | master µs | branch µs | master/branch |
|---|---|---|---:|---:|---:|
| llsq | gradient | n64-m128 | 29.0 | 27.7 | 1.05 |
| lse | gradient | n128 | 1.8 | 1.2 | 1.50 |
| ode | gradient | n16-s10 | 6.0 | 5.9 | 1.02 |
| det | gradient | l5 | 21.1 | 18.6 | 1.13 |
| kmeans | dir | k3-n16-d4 | 2.7 | 2.4 | 1.13 |
| gmm | jacobian | d10-k5-n10 | 99.0 | 94.5 | 1.05 |
| lstm | jacobian | l4-c16 | 143.8 | 130.3 | 1.10 |
| ba | jacobian | ba1 | 43407 | 26547 | 1.64 |
| ht | jacobian | simple-small | 18352 | 14049 | 1.31 |
| ht | jacobian | complicated-small | 23785 | 16932 | 1.40 |
| particle | ff / rr | w0 | 7891 / 11556 | 5500 / 8775 | 1.43 / 1.32 |
| saddle | rr / ff | s1 | 2899 / 3386 | 1876 / 2516 | 1.55 / 1.35 |

The primals were unchanged (0.95–1.02, noise). `lse`: the dead `logSumExp` and the closure left the compiled
gradient; the zero seed, the `scal` by the seed `1` and the `axpy` into it stayed. `llsq` gains little: its cost is
the loop bookkeeping, not `rev.rev`.

### Step 3: E17 for several named arguments (2026-11-06)

The accumulating rule over the tuple of the arguments, applied through a lens of disjoint projection chains
(`b05ae81`, against `master` `662c5c6`). 19:23, AMD Ryzen 9 9950X3D, `taskset -c 3`, three interleaved rounds of 10
reps, the medians agreeing within 1% across rounds; load average 1.37 (another session held one core).

| eval | function | input | master µs | E17 µs | master/E17 |
|---|---|---|---:|---:|---:|
| lstm | jacobian | l2-c4 | 11.4 | 10.3 | 1.11 |
| lstm | jacobian | l2-c16 | 53.6 | 48.7 | 1.10 |
| lstm | jacobian | l4-c16 | 130.0 | 111.9 | 1.16 |
| ode | gradient | n4-s10 | 3.6 | 3.3 | 1.09 |
| ode | gradient | n16-s10 | 6.0 | 5.6 | 1.07 |
| gmm | jacobian | d10-k5-n10 | 88.4 | 87.5 | 1.01 |
| kmeans | dir | k3-n16-d4 | 2.0 | 2.0 | 1.00 |
| llsq | gradient | n64-m128 | 27.9 | 28.0 | 1.00 |

`lstm` (the layer body accumulates into the weights in place) and `ode` gain. `gmm` does not: `qTimesX` went through
the tape form, which had no tuple form, so the 1.75× estimated for it was not reached. The 2026-11-17 investigation
took this up (F2).

## The investigation of 2026-11-17 (GradBench's default sizes)

On NumLean `6ed62af` and NumLeanAD `bf02fc4`, at GradBench's default sizes. The work was done on the branch
`perf/investigation`; on 2026-11-18 the `SmallTensor` AD and `ba` on it (E6), `gmm`'s `qTimesX` on rows (E2),
`HoistProj` (E3), the investigation tools and `FinIndexBench` were merged with their tests. E5's benchmark program
(`Scratch/BaSmall.lean`) and the scratch experiments stayed on the branch; they are not in this repository.

### Setup

Every number of this section: AMD Ryzen 9 9950X3D, 2026-11-17 to 2026-11-18.

* GradBench's own runner with the `tools/scilean` and `tools/manual` Docker images, each tool container pinned to CPU
  2 (`--cpuset-cpus=2`, a core of the 3D V-cache die), load average 2–3.8 of 32; every evaluation valid for both
  tools (234). The page: `gradbench_site.py`.
* Replay (`gradbench_replay.py`): one evaluation of a GradBench log, the exact input, sent to a tool binary; it
  reproduces the runner's numbers (`kmeans` cost k=100, n=1000, d=8: 1624 µs replayed, 1630 µs in the run).
* A/B: two binaries interleaved and pinned (`gradbench_ab.py` or by hand); "quiet" where stated.
* Profiles: `prof/sampler.c` and `prof/symbolize.py`, the sampler preloaded into the tool only.

### The gaps at GradBench's sizes

Median NumLeanAD ÷ median `manual`, the runner's run.

| eval | primal | derivative | derivative ÷ primal: NumLeanAD / manual |
|---|---|---|---|
| lse | 1.5–1.7× | 2.0–2.4× | 1.5 / 1.0–1.2 |
| llsq | 1.8–1.9× | 2.9–3.0× | 3.2 / 2.0 |
| lstm | 2.2–3.6× | 0.6–1.2× | 2.8 / 6–16 |
| ht | 3.5× (c=100) – 17× (c=100000) | 45–79× | 55–118 / 4–26 |
| ode | 1.8× (n=10⁵, s=1) – 11× (n=10³) | not comparable | 3.0 / closed form |
| ba | 6.7–7.5× | 4.9–8.3× | 5.6 / 5–8 |
| det | 7.9–8.6× | 4.1–7.1× | 4.4–5.2 / 5–11 |
| gmm | 3.8× (d=2) – 26× (d=64) | 15–153× | 5–20 / 2–3 |
| kmeans | 13–15× | 10–24× | 1.0–1.8 / 1.1–2.5 |

Two kinds of gap: the primals before any AD (`kmeans`, `det`, `ba`, `gmm` at large `d`, `ht` at large `c`, `ode` at
small `n`), and the derivative's overhead over the primal (`gmm`, growing with `k`, and `ht`). `manual`'s `ode`
gradient is the closed form of the exact solution, independent of the steps; the AD of the RK4 steps is 3.0 primals,
its fair ratio.

### F1: `Nat` loop counters and `Nat` row-major offsets in the innermost loops

`kmeans` cost, k=100, n=1000, d=8: 1625 µs against `manual`'s 112. 79% in the `sqDist` loop, 5% in
`lean_float_isnan` (`ROps.min`). In the loop's C the counter is a boxed `Nat`: per iteration `lean_nat_dec_lt` and
`lean_nat_add`, and per read `lean_nat_mul(d, i)`, `lean_nat_add`, `lean_dec`, `lean_unbox`, so two `Nat` products and
four `Nat` sums per `r * r`: about 2 ns per coordinate against the C++'s 0.14 ns.

`microbench`, NumLean `6ed62af`, pinned, ns per element:

| case | NumLean idiomatic | raw `FloatArray`, `Nat` loop | raw `FloatArray`, `USize` loop |
|---|---:|---:|---:|
| 2D sum | 2.20 (pair index) / 0.55 (flat index) | 0.55 | 0.36 |
| `kmeans`' triple loop (`n·k·d`) | 2.03–2.14 | 2.33 | 0.30 |

The `kmeans`-shaped loop is 7× faster with `USize` counters and offsets even on a raw `FloatArray`; with `Nat`
counters the raw array is as slow as the tensor. So `Nat` arithmetic in the hot loop is about 7× of `kmeans`' 14×; the
rest is scalar Lean against vectorized C. NumLean's own measurements of its `Idx64` indices (2026-11-16) agreed: no
faster than `Fin`, because the offset still went through `Nat`. A NumLean gap at the time: offsets and loop counters
in machine words end to end. Not fixable from NumLeanAD idiomatically.

### E1: `-march=native` on NumLeanAD's C (rejected)

A/B against `bf02fc4`, two interleaved rounds: 0.91–1.01 on 17 of 19 messages (`lse` primal 0.91, `ht` 0.91, `lstm`
0.94), 1.14 and 1.06 on `ode`. The scalar `Nat` code does not vectorize either way. `-ffp-contract=off` is kept:
results stay exact.

### F2 / E2: `gmm`'s `qTimesX` over the parameters of every component

`qTimesX qdiag l ik xc` took `qdiag : R^[k, d]` and `l : R^[k, triSize d]`: three named arguments, so no accumulating
form, and its pullback returned fresh zero cotangents of the whole `R^[k, d]` and `R^[k, triSize d]` on every (point,
component), `O(k·d²)` each: `O(n·k²·d²)` against the primal's `O(n·k·d²)`. E2: `qTimesX qrow lrow xc` on the
component's rows, as the C++ passes row pointers, with `compTerm` copying the rows by `ofFn` (their pullback writes row
`ik` of the cotangent in place). Jacobian 1.35× (d=10, k=25), 1.24× (2, 100), 1.16× (64, 10), objective 1.05–1.12×;
0.78× at d=2, k=5, n=1000, where the row copies dominate.

The same pullback re-runs the forward inner sum of every row to rebuild a tape, allocating a `TapeStack` per row:
the tape of the `ofFn`'s entries does not keep the inner fold's tape. Open (E9 tried an alternative).

### F3 / E3: pullbacks projected a tuple cotangent after updating one of its components

`restrict.Prod.fst`'s `(dg dz dxy.1, dxy.2)` was emitted as `let a := dxy.1; let a' := a.set …; let b := dxy.2`:
`dxy` is alive at the `set`, so `a` has two references and the update copies the tensor. Seen in `compTerm`'s
accumulating pullback (`alpha`'s `R^[k+1]`) and in its fold over `d` (`mu`'s `R^[k+1, d]` at every step). E3:
`NumLeanAD/Meta/Tactic/DataSynth/HoistProj.lean`, a pass over every `autodiff` program that moves the projections of
a variable used only through projections to right after its binding; definitionally equal. Measured with E2: `gmm`
Jacobian 1.39× (E2 alone 1.35×), `ode` primal 1.13×, the rest within noise. Most of the `lean_copy_sarray` calls
left in `gmm` (55k at d=2, k=5, n=1000, counted with gdb) are the first write into a buffer initialized from a shared
closed constant (the zero tensor or `ofFn`'s initial buffer): one copy per `ofFn` or zero-seeded fold.

What remained in `gmm`'s Jacobian (d=2, k=100, n=1000: 31 ms against `manual`'s 1.4 ms; objective 3.5 ms against
0.65): allocating and freeing small objects per (point, component), about 28% in `lean_dec_ref_cold`, `mi_free` and
`lean_del_core_other`: the tapes, the row copies, the row-size cotangents of `qTimesX`'s pullback, the `TapeStack` per
row. Small tensors on the heap again.

### E4: `det`'s minor as a column selection (blocked)

`det`'s primal copies every minor (`minor`: an `ofFn` over a pair index, an `if` and an out-of-line `Fin.succ` per
entry; 40% `ofUFn`, 13% the loop, 9% `minor`, profiled), and its gradient writes `O(m²)` entries per minor through
`minor`'s pullback. The C++ copies nothing: the minor is the lists of remaining rows and columns, `O(m)` per minor.
The idiomatic equivalent, `detCols m A rows cols` with `cols : Vector (Fin ell) (m + 1)`, is not accepted by
`autodiff`: a recursive primitive's other binders must not depend on the level (engine limit E38). A level-independent
`Vector (Fin ell) ell` would need unchecked index arithmetic, which this repository does not allow.

### E5: `ba` on `SmallTensor`: 7.25×, the whole primal gap

`ba1`'s 31843 reprojection errors, summed, with `Tensor` (`R^[3]`, `R^[11]`) against the same computation with
NumLean's `SmallTensor Float64 h(3)` (`⊞`, `dot`, `cross₃`, `•`, `+`, `-`), cameras and points gathered by
`⊞ k => cams[obs.cam.get i, k]`:

| representation | µs (min of 30) | sum |
|---|---:|---|
| `Tensor` (the primal served then) | 4420 | -5121541.140855 |
| `SmallTensor` | 609 | -5121541.140855 |
| GradBench `manual` (C++, ba1 objective) | 611 | |

Bit-identical, 7.25× faster, as fast as the C++. What was missing was NumLeanAD's: `SmallTensor R s` in the analytic
hierarchy at a lawful `R`, and the rules of `⊞`, reads, `dot` and `cross₃` (E6).

### E6: AD for `SmallTensor`, and `ba` on it: objective 2.3×, Jacobian 1.65×

* `NumLeanAD/Rules/NumLean/SmallTensor/Basic.lean`: `SmallTensor R s` at an `RCLike R` in the analytic hierarchy, the
  inner product pulled back from `EuclideanSpace` (`NormedAddCommGroup`, `InnerProductSpace`, `FiniteDimensional`;
  `AdjointSpace` by the generic instance). NumLean's own `Inner R (SmallTensor R h(n))` (`dot`) is not definitionally
  the hierarchy's; the lemmas name the instance explicitly, and the rule of `•` at a real scalar has `dot` in its
  pullback.
* `SmallTensor/Rules.lean`, every rule proved: `ofFn1` (`⊞ i => …`), reads at a `Nat` index (the bound a side
  condition) and at a `Fin` index, `dot`, `cross₃`, `•` at a real scalar; forward, closure and accumulating forms.
  Tests: `Tests/NumLeanADNumLeanTests/SmallTensorRuleTest.lean`, `SmallTensorTest.lean`.
* `autodiff` accepts `SmallTensor R s` arguments; the default discharger has a `decide` stage for closed conditions
  (the bound of a read `x[2]`).
* `Ba.lean`: an observation's vectors are `SmallTensor R h(11)`, `h(3)`, `h(2)`, gathered from the `Tensor` data.

A/B against `bf02fc4`, two interleaved rounds, pinned: objective ba1 4505 → 1954 µs (2.31×), ba5 2.35×, ba14 2.31×;
Jacobian ba1 24163 → 14736 µs (1.64×), ba5 and ba14 1.62–1.65×. Against the C++: objective 7.4× → 3.2×, Jacobian 8.0×
→ 4.9×.

Tried and reverted: a `Tensor (SmallTensor R h(2)) (Fin p)` for the objective's assembly and a `SmallTensor R h(2,
15)` block for the Jacobian's: slower (the Jacobian 2×). A `SmallTensor` of 30 entries at `Float64` is not unrolled,
and every access decodes the index (28%): `SmallTensor` pays only for really small shapes. The objective's remaining
gap to E5's 609 µs is the assembly, a 2-entry `Tensor` per observation (about half of the 1.95 ms). In the Jacobian
the pullbacks of `⊞` dominate: a read `cam[k]` of the 11-vector pulls back as `dcam + ⊞ j => if j = k then dr else
0`, 11 operations per read, and the gathers read the camera three entries at a time. Open: a rule for a contiguous
read.

### E7: `ode`'s RK4 stages as fused entrywise passes (reverted)

`rk4Step` with one `Tensor.ofFn` per stage in the C++'s order instead of `y + (h / 2) • k1`: no temporaries, and it
elaborated (16 s). Primal 1.38–1.46× faster on every size; gradient 0.77–0.79× (slower): the reverse `ofFn` rule
folds over the entries with the tuple cotangent and one-entry `set`s, more work than the tensor form's kernels. One
definition serves both, so it was reverted. A fused NumLean kernel (`y + c • k` in place) or a reverse `ofFn` rule
for elementwise bodies that pulls back by whole-tensor operations would give both.

### GradBench run of the branch (`ba`, `gmm`)

The branch's image (E2, E3, E6) through GradBench's runner, pinned to CPU 2 like the run of the released image, every
evaluation valid. Geometric means over the default sizes. The load average was 4–6 during this run against 2–3 during
the released and `manual` runs; the interleaved A/B numbers above are the reliable ones.

| eval · function | released ÷ manual | branch ÷ manual | branch speedup |
|---|---:|---:|---:|
| ba · objective | 7.1× | 3.1× | 2.24× |
| ba · jacobian | 5.7× | 3.3× | 1.72× |
| gmm · objective | 10.2× | 9.9× | 1.03× |
| gmm · jacobian | 41.6× | 27.3× | 1.52× |

### E8: `ht`'s complicated Jacobian in one vectorized pass (branch `perf/ht`, not merged)

`jacobianComplicated` computes its 26 `theta` columns as 26 forward passes, the primal recomputed each time;
`jacobianSimple` uses `vecFwdDeriv` at the identity. With `objectiveComplicated.vecFwdDeriv`, reference check
passing, A/B against `bf02fc4`, quiet: hand1–hand4 (c = 100–400) 0.66–0.68×, hand6–hand8 0.74–0.94×, hand9–hand12
(c = 12800–100000) 1.15–1.94×; the geometric mean over the 12 sizes about 0.93×, the total time lower. The batched
pass is slower on the fixed part (skeleton, skinning of every vertex): its elementwise `ofFn`s run over three-level
indices (`R^[nv, 3, 26]`), whose `Nat` decode is the offset problem of `FinIndexBench` (42% in `ofFn` loops, 31% in
small `gemm`s). Decision (2026-11-18): `ht` waits for NumLean's sparse tensors and will be rewritten as a sparse
computation; `perf/ht` to be re-measured then.

### E9: `gmm`'s `qTimesX` as `q ⊙ x + L *ᵥ x` with `L` unpacked (reverted: 0.44–0.70×)

`qTimesX`'s tape form wasted work twice (printed programs at `843d34c`): the forward pass built per row a `TapeStack`
of the `(l, x)` pairs of the inner sum, which `qTimesX.Tape = Unit` then dropped, and the pullback re-ran each row's
inner sum to rebuild it. The cause is the file-wide `forAllInAcc` stack rule of `Gmm.lean` (a local attribute: the
storage policy is the program's). Tried: the strict lower triangle unpacked into `L : R^[d, d]` and `Qx = q ⊙ x +
L *ᵥ x`, whose derivative is kernels only. Reference check passing; A/B against `843d34c`: Jacobian 0.54–0.70×,
objective 0.44–0.45×. Building `L` entry by entry per (point, component) costs more than it saves. Candidates: the
C++ order (columns of `L` outer, a running position) with in-place `set`s (E11 tried it), or the loop without the
stack rule for this one loop.

### E10: `Tensor.set` rules, and `lstm`'s `writeLayer` as a loop of `set`s: objective 1.3–2.1×

`NumLeanAD/Rules/NumLean/Set.lean`: the rules of `(x, v) ↦ x.set i v` (forward, closure, accumulating; the adjoint
`dz ↦ (dz.set i 0, dz[i])`), tested by `SetRuleTest` and `SetTest` (`Float64` against the exact gradient and central
differences). `writeLayer` writes the layer's `2 b` entries with `set` in a `for_all_fast` loop instead of rebuilding
the whole state `R^[l, 2, b]` with `ofFn`. Reference check passing; A/B against `21e069e`, quiet:

| lstm | l = 2 | l = 4 | l = 6 |
|---|---:|---:|---:|
| objective | 1.28–1.30× | 1.68–1.70× | 2.08–2.09× |
| Jacobian | 1.02–1.08× | 1.24–1.25× | 1.36–1.58× |

Against the C++: the objective from 2.3–3.6× to about 1.7–1.8×, no longer growing with `l`; the Jacobian was already
faster. `writeLayer.revDeriv` is a closure-form loop (a closure per entry) that ends with a zero-seeded full-state add:
still `O(l b)` per call in the pullback. The accumulating form through the caller's rule would remove it.

### E11: `gmm`'s `qTimesX` column by column with `set` loops (reverted)

`qTimesX` in the C++'s order: `res := q ⊙ x`, then per column `i` a primitive writing `res_j += l_{start + (j − i −
1)} · x_i` for `j > i` with `set`, the column's start computed once, so no `triIdx` per entry. Reference check
passing; A/B against master: objective 1.22× (d=10, k=25), 1.48× (32, 25), 1.61× (64, 10), 0.97× (2, 5); Jacobian
0.16–0.66×: the reverse pass of the per-entry `set` loop tapes and replays per entry. Two engine limits met: a `let`
whose value a later proof's type needs was emitted as a `have` (engine limit E39), and a `have` of a proof inside a
loop body is not supported. The right granularity is the view (decision of 2026-11-18): column `i` is one `axpy` from
a contiguous slice of `lrow` into a contiguous slice of `res`, whose pullback is whole-slice kernels. A NumLean gap:
`axpy` into a view and the entry-wise specification of an update of a view.

### E12: aliases of the variable inlined at the top level of the reverse engine

A primitive over the tuple of its arguments sees `let mut s := st` as `have s := p.1`; the reverse engine's top level
made it a level of the chain, with a cotangent of its own seeded with `0` and added back at the end (in
`writeLayer.revDerivUpdate`, the call `df dz (0, dx)` and two whole-state adds per call). `Rev.inlineDiscrete`
substitutes a value that is a variable or a projection chain of one (`isAliasValue`). One add is left (`dx.1 + da`,
the genuine accumulation). A/B against `1d19542`: `lstm` Jacobian 1.02–1.05×, `ode` primal 1.12×, gradient 1.03×, the
rest 0.97–1.01×. `ba`'s objective was 0.89× reproducibly, but its generated C was byte-identical between the two
builds: a code-layout effect of the large executable. A gain or loss of about 10% on code that did not change can be
such an effect.

### NumLean `132b211`: machine-word offsets and a machine counter for `Nat` loops (2026-11-18)

NumLean's fix of F1 (`IndexType.toUSize`, `HasFlatRepr.uget`/`uset`, `Tensor.get`/`set` by proved `@[csimp]`, a
`UInt64` counter for `for_all` over `Nat`); NumLeanAD built unchanged, every evaluation valid.

`FinIndexBench` (`Benchmarks/FinIndexBench.lean`, ÷ raw `USize`, before → after): 1D `Fin` 1.52 → 0.99; 2D `A[i, j]`
5.98 → 1.00 (`Fin` and `Idx64`); `kmeans` distance 5.79 → 1.47 (`Idx64` 7.05 → 1.85); `ofFn` over a product 2.16 →
1.96 (the decode of `ofFn`, still open); 2D `setElem` 2.19 → 0.75.

GradBench suite A/B, before → after, quiet: `kmeans` cost 2.98×, `dir` 2.62×; `lstm` objective 1.43×, Jacobian 1.10×;
`gmm` objective 1.14–1.20×, Jacobian 1.02×; `ht` 1.16–1.19×; `det` primal 1.14×, gradient 1.05×; `ba` 1.06–1.08×;
`llsq` and `lse` 1.00× (1D loops, already fast); `ode` primal 0.94×.

This document records no later run of the whole comparison against `manual`: the gaps of the table above predate
E2–E12 and this change.
