# Where the time goes: NumLean primals and derivatives against GradBench's C++

An investigation of 2026-11-06: the generated C of the primals, the programs `autodiff` emits
(printed at `Float64`), their C, timings with `gradbench-time` against the C++ `manual` tool
(`Benchmarks/scripts/gradbench_manual_time.py`), and for `gmm`/`kmeans` a sampling profiler
(`perf` is not permitted on this machine; the sampler is an `LD_PRELOAD` `SIGPROF` handler
reading the program counter, symbolized with `addr2line`). Figures marked *measured* were
measured; the others are estimates read off the code. Cross-references: `numlean_gaps.md`
(Gxx: NumLean, Exx: engine).

## The baseline (quiet, load 1.0–1.2, pinned to one core, 50 reps, µs)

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

Not like for like: `ode`'s C++ gradient is the closed form in O(n), no RK4 (only the primal
gap, 4.5×, means anything; our gradient is 3.3 primals); `kmeans`' C++ `dir` is the closed-form
Newton step in one pass, ours is `argmin` + the AD gradient + a counting pass (2–3× the work).

## What is fine

At `Float64` the programs are specialized: unboxed doubles in the hot loops, arrays written in
place (exclusivity holds, no copies were found), no dictionary dispatch. The time goes into
index arithmetic, small allocations and work the C++ does not do.

## NumLean: runtime and kernels (every eval)

1. **Product-index decoding on boxed `Nat`** (G27). `ofFn`/`getElem` at `Fin a × Fin b`
   decode the flat index with `lean_nat_div`/`mod`/`mul` and an out-of-line `Fin.succ`:
   2.3 ns/element against 0.5 for a flat loop (`microbench`, measured). About a third of
   `det`'s primal; also `ht`, `gmm`, `kmeans`, `ba`.
2. **`Nat` loop counters** in `for_all_fast` (G27): `llsq`'s backward step 2.5 ns against 0.57.
3. **Small tensors on the heap, generic strided kernels** (G28): `R^[2]`, `R^[3]`, `R^[11]`,
   each operation a kernel call; about 20 such per `ba` observation at about 6.5 ns. `ba`'s
   primal is 6.8×.
4. **No views in the primals** (G22): `det` 205 allocations at ell = 5 (the minors),
   `kmeans` 80, the `ba` gathers; `lstm`'s `writeLayer` rewrites the whole state `R^[l, 2, b]`
   to replace one row (512 entries per step at `l4-c16` against 32 for a slice `set`), likely
   the main part of its 3.2× primal gap (counted, not profiled).
5. **Unfused kernels** (G29): `y + c • k` is `scal` then `axpy` (two allocations; `ode` 18
   allocating passes per step against C++'s 8); `softmax` computes `exp` twice per entry (`lse`).
6. NumLean's C is compiled without `-march=native` (no FMA, no AVX): not measured.

## The engine's output

1. **Zero cotangents of a several-argument primitive** (E17, the cause of what was first read as
   E29, withdrawn): the hand-written tape of `gmm` accumulating into the caller's cotangent is
   **1.75× faster (measured, `tapebench`: 56 against 98 µs)**; `qTimesX`'s tape is already
   `Unit` and its pullback reads its inputs directly.
2. **Zero cotangents and full-size adds for primitives with several named arguments** (E17):
   `gmm`'s `qTimesX` allocates zeroed cotangents of its three arguments on each of 60 calls;
   `odeFun` 8 zero tensors per step; `ba`'s gathers zero `R^[11]`s.
3. **Products with a syntactically zero tangent** (E30): `vmul A 0 + vmul dA B` in `ht`'s
   forward programs, a whole matrix product on zeros per bone; about 1.3–1.5× on its Jacobian.
4. **`(finOfMem k h).rev.rev`** in the reversed loops (E31, `llsq`); a single-variable
   gradient seeded with a zero tensor; loop state carrying values that pass through unchanged.

## `autodiff`'s programs

1. **Not inlined for the compiler** (E32). A program returns `(value, pullback)` as an
   out-of-line call, so the caller cannot drop the unused value (about a third of `lse`'s
   gradient) and every call allocates the closure, every captured double boxed (about 7
   allocations per call in `ba`, 12–15 heap objects per minor in `det`).
2. **Recursion only in closure form**: a fresh zero tensor per level (`df dy 0`); `det`'s
   gradient about 100 ns per minor against 21 for the primal.

## Missing features

- **Vectorized forward mode** (`X → X^[I] → Y × Y^[I]`): `ht`'s Jacobian is 26 forward passes,
  each recomputing the primal (about 36%). Expected about 2–2.5×.
- **Tangent sparsity** (per bone): the C++ keeps the about 20 nonzero (bone, parameter) blocks.
  About 3–4× more on `ht`.
- **Vectorized reverse mode** (two cotangents per `ba` observation): about 1.5–2×.

## The primals (idiomatic changes)

- `llsq` (tried, blocked by E34: the gradient 6× slower): Horner's `acc * t + x` puts a multiply and an add on the loop-carried chain;
  accumulating powers (as the C++ does) gives two one-operation chains: primal 8.5 → 5.4 µs, but
  the engine differentiates and tapes the inactive power `p` (gradient 27.7 → 162 µs). Reverted.
- `gmm`: `triIdx`/`triSize` are out-of-line `Nat` functions in the innermost loop (34% of the
  primal, profiled); inlined or a running index, about 1.4×. `logGammaDistrib` computed once.
- `kmeans`: `sqDist` as a scalar loop, not through a temporary vector; fuse the passes. About
  2× each.
- `ht`: accumulate in place in `skinStep`/`boneStep` instead of rebuilding with `ofFn`; the
  global transform on the 100 matched vertices only.

## Plan

1. Cheap engine and simp work: `Fin.rev_rev` and the zero-product lemmas as
   `@[data_synth_simp]`, the programs inlined for the compiler (irreducible for the kernel
   still). Status below.
2. The primal changes above.
3. E17 for several named arguments (E29 withdrawn, its 1.75× on `gmm` is E17): `gmm` about
   1.75×, `ode` about 25%, `ba`.
4. NumLean (G22, G27–G29): `USize` decoding and counters first, the widest gain.
5. Vectorized forward mode, then sparsity: what closes `ht`.

Rough combined estimates: `gmm` Jacobian from 23× to about 6× C++, `llsq` gradient from 3× to
about 1.5×, `det` gradient about 4× faster; `ht` needs step 5.

## Status of step 1

Done on `perf/cheap-fixes` (E30, E31, E32): the zero laws of the products and NumLean's
`zero_add`/`add_zero` as `@[data_synth_simp]` (G30), `Fin.rev_rev` as `ops_simp`, the programs
`@[inline]` for the compiler. A/B against `master` (`47fdcef`), 2026-11-06, AMD Ryzen 9 9950X3D,
`taskset -c 3`, three interleaved rounds of 50 reps each, the minimum of the medians; load
average 1.2–1.9 (one core busy is about 1.0); a first run while the load was still falling after
the build gave the same ratios within 0.03.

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

The primals are unchanged (0.95–1.02, noise). `lse`: the dead `logSumExp` and the closure are gone
from the compiled gradient; the zero seed, the `scal` by the seed `1` and the `axpy` into it stay
(E32). `llsq` gains little: its cost is the loop bookkeeping (G27), not `rev.rev`.

## Status of step 3 (E17 for several named arguments)

`ad/e17-tuple` (`b05ae81`, the accumulating rule over the tuple applied through a lens of disjoint
projection chains) against `master` (`662c5c6`), 2026-11-06 19:23, AMD Ryzen 9 9950X3D,
`taskset -c 3`, three interleaved rounds of 10 reps, the medians agreeing within 1% across rounds;
load average 1.37 (another session's Xorg holds one core).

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

`lstm` (the layer body accumulates into the weights in place) and `ode` gain; `gmm` does not: its
expensive primitive (`qTimesX`) still goes through the tape form, which has no tuple form yet, so
the 1.75× estimated for it is not reached. Next for `gmm`: the tape form over the tuple.
