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
scripts/bench.sh                        # builds, runs `fast` (forward, seven families, n = 64…512), updates its section (about 40 min on a quiet machine)
BENCH_SYNTH="naive" BENCH_SIZES="8 16" BENCH_FAMILIES="let chain,diamond" BENCH_MODES=forward scripts/bench.sh
BENCH_DRY=1 scripts/bench.sh            # print the sections, leave RESULTS.md alone
```

`BENCH_SIZES` defaults to the synthesizer's `defaultSizes` (`fast`: 64 128 256 512; `naive`: 8 16 32 64).
The `ms` columns are the timed region: the synthesizer call, `mkApp pre f'` and the kernel check of the
theorem, median of three; the statement prefix `pre` is built outside it. Two quantities are measured
outside the timed region, per size, median of three: `statement check`, the kernel check of the statement
`pre f'` alone, as a declaration without a proof (the cost of the statement's own instances, not charged to the synthesizer), and
`synthesis`, the synthesizer call alone. The `gate` column names the quantity the `exponent` (64→512) and
`ms/binding` (at the largest completed size) are computed on: `net`, the time minus the statement check,
or `synthesis` for left product and wide projections, whose statement is a product of depth n (there the
difference of the two medians is noise at n = 512). A run over the heartbeat budget (`BENCH_HEARTBEATS`,
in thousands, default 2000000) is a `timeout`. The section's header line records the load average at
the start of the run.

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md).
