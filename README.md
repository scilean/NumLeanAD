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
kernel check is the only one; `set_option data_synth.check true` also runs `Meta.check`). The output
is normalized on emit, not afterwards: every binding goes through one smart constructor, variables
have value classes (atoms, which are never bound; virtual pairs, whose projections are free; closures,
replayed where applied; computations, bound once), `ite` branches and lambda bodies are scopes, and
bindings nothing reaches are dropped when the telescope is closed. Not yet: reverse mode, local
hypotheses and side-condition discharge.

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

Measured scaling (`## fast` and `## fast-raw` in `benchmarks/RESULTS.md`: one run of `scripts/bench.sh` on
2026-10-07, forward, n = 64…512, median of three, 112 minutes). **The machine was loaded** (load average 5.38
at the start and 6.06 at the end, other builds running), so this run gives no verdict against the budgets
(exponent ≤ 1.2; ≤ 1 ms per source binding at n = 512, wide projections ≤ 1.5): the quiet-machine run is still
owed. Per row of `fast` (normalization on), on the gated quantity, with the output bindings of `fast-raw`
(the same engine without normalization, about 5n bindings on the let chain) for comparison:

| benchmark | gate | exponent 64→512 | ms/binding at 512 | normalization at 512 (ms, exponent) | output bindings (`fast` / `fast-raw`) | statement check at 512 (ms) |
|---|---|---:|---:|---:|---:|---:|
| let chain | net | 0.89 | 1.97 | 224.3, 0.79 | 1024 / 2564 | 10.6 |
| left product | synthesis | 1.28 | 2.77 | 991.1, 1.54 | 10 / 3595 | 189231.9 |
| balanced product | net | 0.68 | 0.71 | 76.7, 1.11 | 10 / 196 | 350.9 |
| diamond | net | 0.76 | 1.44 | 206.1, 0.79 | 1024 / 532 | 8.2 |
| repeated squaring | net | 0.98 | 1.39 | 257.4, 1.00 | 1024 / 522 | 5.3 |
| wide projections | synthesis | 1.38 | 3.30 | 243.6, 1.19 | 3066 / 6640 | 293826.9 |
| composition chain | net | 1.01 | 1.01 | 85.8, 1.05 | 1024 / 527 | 7.7 |

The `normalization` column is the time the emitter spent inside the synthesizer call. The full time of the
two deep-product rows is the kernel's check of the statement's nested-`Prod` instances, which the proof
repeats; it is reported in `statement check` and not charged to the synthesizer. The normalized output is
linear, 2n bindings (the primal and the tangent of each source binding) on the chain-like families; on the
diamond, repeated squaring and composition chain that is more than `fast-raw`'s distinct pair-valued `let`s
(about n), because the pairs are split into components; the product families collapse to 10. Every row has 0 `isDefEq`
fallbacks and 0 instance syntheses.

What is still `sorry`: the proofs of the rules in `NumLeanAD/AD/HasFwdFDeriv.lean` and
`HasRevFDeriv.lean` (statements ported from SciLean); side conditions of rules (the `x ≠ 0` of `/`)
are discharged with `sorry` by the engine until there is a discharger. The engine itself and the
closing pass contain no `sorry`. The reverse-mode rules are not yet tagged `@[data_synth]`.

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md).
