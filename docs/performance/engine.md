# The engine's benchmarks: how to run them, and the measurements

What `data_synth` costs as the program grows: synthesis, the kernel check of the proof, and the kernel check of the
statement. The design that these numbers test is `docs/design/engine.md`. The GradBench evals are measured in
`docs/performance/gradbench.md`; where the time of the derivative programs goes is `docs/performance/primals.md`.

## The benchmark families

`Tests/NumLeanADTests/Bench/Generators.lean` builds the inputs at a size `n` (the number of source `let`s):

- Forward mode: `let chain`, `left product`, `balanced product`, `diamond`, `repeated squaring`, `wide projections`,
  `composition chain`; the variants with constants `let chain const`, `diamond const`, `repeated squaring const`,
  `balanced product const`, `zero chain`; and `sum chain` (`fun x : ℝ => ∑ i : Fin 4, vₙ`, a body under a binder).
- Reverse mode: `let chain`, `diamond`, `repeated squaring`, `composition chain`, `sum chain`.

The registry of synthesizers is `Tests/NumLeanADTests/Bench/Synthesizers.lean`: `fast` (the engine), `fast-raw` (the engine without normalization),
`naive` (the reference synthesizer of `Tests/NumLeanADTests/Naive.lean`) and the design spikes of
`Tests/NumLeanADTests/Spike/`.

## The columns

`Benchmarks/Run.lean` writes one Markdown table per synthesizer. The `ms` columns are the timed region: the
synthesizer call, `mkApp pre f'` and the kernel check of the theorem, the median of `BENCH_REPS` runs. Measured
outside the timed region: `statement check` (the kernel check of `pre f'` alone), `synthesis`, and `normalization`
(the emitter's share of the synthesis). `gate` names the quantity that `exponent` (64 → 512), `exponent 512→max`
and `ms/binding` are fitted on: `net` (the time minus the statement check), or `synthesis` for `left product` and
`wide projections`, whose statement is a product of depth `n` that the kernel checks slowly whatever the proof. The
harness runs with `maxRecDepth` 4096 and counts the output's trivial bindings (value zero or an atom), which must be
none.

## Running

All scripts run from the repository root. `Benchmarks/RESULTS.md` has one `## <name>` section per synthesizer or
probe; a run replaces the sections it produced and keeps the others (`Benchmarks/scripts/merge_results.sh`).

```bash
Benchmarks/scripts/bench.sh            # build, run `fast` (both modes, all families), update `## fast`
BENCH_SYNTH="naive" BENCH_SIZES="8 16" BENCH_FAMILIES="let chain,diamond" BENCH_MODES=forward Benchmarks/scripts/bench.sh
BENCH_DRY=1 BENCH_SIZES="8 16 32" BENCH_DEEP_MAX=16 BENCH_REPS=1 BENCH_SECTION=probe Benchmarks/scripts/bench.sh
```

- `Benchmarks/scripts/bench.sh`: the variables are listed at the top of the script (`BENCH_SYNTH`, `BENCH_SIZES`,
  `BENCH_FAMILIES`, `BENCH_MODES`, `BENCH_HEARTBEATS`, `BENCH_REPS`, `BENCH_DEEP_MAX`, `BENCH_SECTION`,
  `BENCH_TASKSET`, `BENCH_DRY`). The section header records the load average at the start and the end, the
  governor and the pinning.
- `Benchmarks/scripts/ab.sh`: the checkout against a reference commit (`AB_REF`), interleaved per family, into
  `## ab-phase4`, with a `### ratio` table. It waits for the load to fall under `AB_MAX_LOAD` and aborts otherwise.
- `Benchmarks/scripts/example_llsq.sh` and `Benchmarks/scripts/scilean_llsq.sh`: GradBench's `llsq` through this
  engine and through SciLean's `data_synth` (`Benchmarks/scilean/LLSQ.lean`, elaborated against a read-only SciLean
  checkout with SciLean's own toolchain), composed into `## example llsq`.
- `lake env lean Benchmarks/Profile.lean`: one cell split into synthesis (with the engine's counters), the kernel
  check of the proof and the statement check, in ms and in heartbeats (`PROF_MODE`, `PROF_FAMILIES`, `PROF_SIZES`,
  `PROF_REPS`, `PROF_WARN_SORRY`).
- `lake env lean Benchmarks/RevProf.lean`: a kernel-only decomposition of the reverse proof of the spike
  `Tests/NumLeanADTests/Spike/Rev.lean`, part by part (`REV_FAMS`, `REV_SIZES`, `REV_VARIANTS`, `REV_REPS`).

Timings are taken on a quiet machine, pinned. Kernel heartbeats are deterministic: they are the same on every run
and machine, so they are the measure to compare when the machine is not quiet.

## The regression test

`Tests/NumLeanADTests/DataSynth/KernelScalingTest.lean` makes a superlinear kernel check an error. It counts the
kernel's heartbeats: the total at `2n` nodes must be at most 2.15 times the total at `n`, and every equation of a
proof checked on its own must cost the same at depth 24 and at depth 96. A body under a binder (`sum chain`) has a
looser bound: its root equation has a term of about `14·n²` heartbeats.

## Measurements

### The kernel check of reverse proofs, in heartbeats (2026-11-10 to 2026-11-12)

Thousands of kernel heartbeats (deterministic) of the reverse proof, before and after the changes that removed the
superlinear parts of the kernel check (one instantiation discipline on the proof side; no dead `let`s in the types of
the proof telescopes; sealed continuations; see `docs/design/engine.md`). Base commit `a4744e9`.

| family | n | kernel, before → after | synthesis, before → after |
|---|---|---|---|
| composition chain | 64 / 128 / 256 / 512 | 652 / 2377 / 9013 / 35382 → 119 / 229 / 482 / 1128 | 332 / 592 / 1146 / 2402 → 369 / 664 / 1287 / 2684 |
| let chain | 64 / 128 / 256 / 512 | 1544 / 4022 / 11988 / 40011 → 1066 / 2068 / 4100 / 8307 | 2857 / 5583 / 11216 / 22798 → 3048 / 5952 / 11947 / 24244 |

After the changes the let chain's kernel cost is linear (16.2 thousand heartbeats per level).

Elaboration of the GradBench primals, thousands of heartbeats of the whole file (one thread, `Elab.async false`; two
runs of one file agree to 0.02 %): base `a4744e9`; with the changes above plus one synthesis and one kernel check per
`autodiff` primitive (`c36088a`); and with the balanced context of a let level (`Rev.Layout`).

| file | base | `c36088a` | balanced context |
|---|---:|---:|---:|
| `Ht` | 1203294 | 404352 | 404332 |
| `Lstm` | 759164 | 551565 | 545182 |
| `Gmm` | 747708 | 598345 | 593431 |
| `Ba` | 472391 | 315476 | 305351 |
| `Particle` | 279917 | 209137 | 198383 |
| `Ode` | 116104 | 96964 | 98433 |
| `KMeans` | 60617 | 53099 | 53084 |
| `Saddle` | 50044 | 38123 | 38134 |
| total | 3689239 | 2267061 | 2236330 |

### The `fast` run of 2026-11-03

`## fast` of `Benchmarks/RESULTS.md`: one run of `bench.sh`, both modes, all families, `n` = 64 … 1024, median of
three. Lean 4.34.1. Machine: AMD Ryzen 9 9950X3D (16 cores / 32 threads, 91 GB RAM), pinned to CPUs 0-7 (one core
complex with the 96 MB V-cache, no hyper-thread siblings), governor `performance`, load 0.16 at the start and 1.08
at the end, nothing else running.

This run predates the changes of 2026-11-10 above, so its reverse rows show the kernel check as it was then; the
section has not been regenerated since. Its forward rows are linear: exponent 64 → 512 between 0.33 and 1.12 on every
family, 0.06 to 0.93 ms per source binding at `n = 512`. The reverse rows had exponents 1.44 to 1.73 (64 → 512) and
1.86 to 1.98 (512 → 1024) on the let families, the kernel check of the proof taking most of the time; `sum chain`
was linear in both modes. On `left product` and `wide projections` the whole time is the kernel's check of the
statement's nested `Prod` instances, which is not charged to the synthesizer.

### `llsq` against SciLean's `data_synth` (2026-11-03)

`## example llsq` of `Benchmarks/RESULTS.md`: GradBench's `llsq` objective with `m` = 4 … 128 coefficients, the
input a right-nested product `ℝ × … × ℝ`, both runs pinned to CPUs 0-7 of the Ryzen 9 9950X3D. NumLeanAD at
commit `67bff87` on Lean 4.34.1; SciLean at `95f8119a` on Lean 4.28.0-rc1. At `m = 32`, the largest size SciLean
finished, NumLeanAD took 160 ms forward against 17,304 ms, and 1,065 ms reverse against 19,011 ms. SciLean timed out
at `m = 64`. NumLeanAD's reverse mode was near-cubic in `m` on this input (exponent 2.93), most of it in the
normalizer: the cotangent of the nested-product input is accumulated as tuple-valued sums `(0, dz) + (ds, 0)`.

### Profiles (2026-10-16)

`## profile` of `Benchmarks/RESULTS.md`: `Benchmarks/Profile.lean` on a 12th Gen Intel Core i7-1280P, pinned to one
performance core. On the reverse let families at that date the kernel check of the proof was 81–82 % of a cell at
`n = 512`, with the synthesis and the size of the proof linear; inside the kernel the time went to `infer_let`
rebuilding the types of the let telescopes, which the changes of 2026-11-10 removed. The forward let chain was
58–60 % synthesis with a linear kernel check.
