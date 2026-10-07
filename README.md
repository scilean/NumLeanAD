# NumLeanAD

A fast `data_synth` tactic for SciLean's `HasFwdFDeriv` / `HasRevFDeriv`, built on
`Lean.Meta.Sym` (Lean 4.34.1). Performance of the tactic is the subject: it synthesizes the
derivative data of a function body with maintained sharing and a linearly growing context, and
leaves the single kernel check to the consumer.

Build (Mathlib is prebuilt and must never be compiled locally):

```bash
lake exe cache get
lake build NumLeanAD NumLeanADTests
```

The `data_synth` tactic proves `HasFwdFDeriv K f f'` for a first-order `f` over `ℝ` (products,
`let`, `+ - * / •`, `Real.exp/sin/cos`, outer variables; rules tagged `@[data_synth]` in
`NumLeanAD/AD/HasFwdFDeriv.lean`). If `f'` is a metavariable it is synthesized, else it must be
definitionally equal to the synthesized one. The tactic checks nothing itself (the declaration's
kernel check is the only one; `set_option data_synth.check true` also runs `Meta.check`). Not yet:
reverse mode, local hypotheses and side-condition discharge, normalization of the output.

```lean
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => let y := x * x; y + Real.sin x) f' := ⟨_, by data_synth⟩
```

Benchmarks (wall clock; one synthesizer per `## <name>` section of `benchmarks/RESULTS.md`, which a run
updates for the synthesizers it ran; registry in `NumLeanADTests/Bench/Synthesizers.lean`):

```bash
scripts/bench.sh                        # builds, runs `fast` (forward, seven families, n = 64…512), updates its section (about 40 min on a quiet machine, 94 min at load 4–14)
BENCH_SYNTH="naive" BENCH_SIZES="8 16" BENCH_FAMILIES="let chain,diamond" BENCH_MODES=forward scripts/bench.sh
BENCH_DRY=1 scripts/bench.sh            # print the sections, leave RESULTS.md alone
```

`BENCH_SYNTH` selects among `naive`, `spike-packing`, `spike-fnvars`, `spike-fnvars-eq`, `fast` and `fast-raw`
(`fast` without let normalization, the Phase 1 output of about 5n bindings, for comparison).
`BENCH_SIZES` defaults to the synthesizer's `defaultSizes` (`fast`: 64 128 256 512; `naive`: 8 16 32 64).
The `ms` columns are the timed region: the synthesizer call, `mkApp pre f'` and the kernel check of the
theorem, median of three; the statement prefix `pre` is built outside it. Two quantities are measured
outside the timed region, per size, median of three: `statement check`, the kernel check of the statement
`pre f'` alone, as a declaration without a proof (the cost of the statement's own instances, not charged to the synthesizer), and
`synthesis`, the synthesizer call alone, and `normalization`, the part of it a synthesizer reports as
spent in let normalization on emit (`–` for one that reports none; `fast` reports its emitter time).
The `gate` column names the quantity the `exponent` (64→512) and
`ms/binding` (at the largest completed size) are computed on: `net`, the time minus the statement check,
or `synthesis` for left product and wide projections, whose statement is a product of depth n (there the
difference of the two medians is noise at n = 512). A run over the heartbeat budget (`BENCH_HEARTBEATS`,
in thousands, default 2000000) is a `timeout`. The section's header line records the load average at
the start of the run.

Measured scaling (`## fast` in `benchmarks/RESULTS.md`: one run of `scripts/bench.sh` on 2026-10-07, forward,
n = 64…512, median of three). The machine was shared with other builds for the whole run (load average 3.9 at
the start, 4–14 during it, the benchmark's core throttled to 400–800 MHz against 2.2 GHz idle), so the absolute
numbers are about twice those of a moderately loaded run, and the verdict against the budgets (exponent ≤ 1.2;
≤ 1 ms per source binding at n = 512, wide projections ≤ 1.5) is deferred to a quiet re-run. Per row, on the
gated quantity:

| benchmark | gate | exponent 64→512 | ms/binding at 512 | full ms at 512 | statement check at 512 | budget on this run |
|---|---|---:|---:|---:|---:|---|
| let chain | net | 0.99 | 1.51 | 812.2 | 38.9 | over on ms/binding |
| left product | synthesis | 0.78 | 0.71 | 238574.8 | 351697.0 | met |
| balanced product | net | 0.93 | 0.27 | 882.0 | 742.5 | met |
| diamond | net | 0.63 | 1.61 | 864.7 | 40.0 | over on ms/binding |
| repeated squaring | net | 0.65 | 1.22 | 655.3 | 29.1 | over on ms/binding |
| wide projections | synthesis | 1.39 | 6.59 | 565557.0 | 519228.3 | over on both |
| composition chain | net | 0.81 | 0.51 | 274.2 | 14.9 | met |

The full time of the two deep-product rows is the kernel's check of the statement's nested-`Prod` instances,
which the proof repeats; it is reported in `statement check` and not charged to the synthesizer (at n = 512
the difference of the two medians is noise: left product's statement check exceeds its full time). Every row
has 0 `isDefEq` fallbacks and 0 instance syntheses; the output has about 5n bindings on the let chain (2564 at
n = 512: the rules' lets, not yet normalized).

What is still `sorry`: the proofs of the rules in `NumLeanAD/AD/HasFwdFDeriv.lean` and
`HasRevFDeriv.lean` (statements ported from SciLean); side conditions of rules (the `x ≠ 0` of `/`)
are discharged with `sorry` by the engine until there is a discharger. The engine itself and the
closing pass contain no `sorry`. The reverse-mode rules are not yet tagged `@[data_synth]`.

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md).
