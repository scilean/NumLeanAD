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

**Propositional tier.** Constants make the tangent program full of zeros (`x * 0 + x`, `2 * 0`). The default set
(`@[data_synth_simp]`, `NumLeanAD/Tactic/DataSynth/Simp.lean`) holds fourteen zero and identity equations
(`zero_add`, `add_zero`, `mul_zero`, `zero_mul`, `smul_zero`, `zero_smul`, `neg_zero`, `sub_zero`, `zero_sub`,
`zero_div`, `mul_one`, `one_mul`, `one_smul`, `div_one`). Every computation the emitter is about to bind is rewritten
once with the set (`Sym.simp` over the value, lambdas not entered) and the result is classified again by the
same rules as any value: it is an atom (never bound; `x * 0 + x` becomes `x`), a tuple (split into components,
so `(a, b).1` costs nothing), or a computation bound once. A binding that becomes `0` is an atom, so it disappears
together with the bindings that only it reached. The proof stays per node: a rewritten node carries a local
equation `value = result` (built from the rewrite's own proof by `congrArg` and `Eq.trans`), and the one kernel
check at the end checks them all; nothing is normalized afterwards. Users extend the set with any equation,
globally or scoped:

```lean
section
attribute [local data_synth_simp] Real.sin_zero   -- or `@[data_synth_simp] theorem …`
-- here `fun x : ℝ => Real.sin (x * 0) + x` has derivative `fun x dx => (x, dx)`;
end                                                -- outside the section the `Real.sin 0` binding is back
```

`NumLeanADTests/DataSynth/SimpFixturesTest.lean` has the fixtures with their exact outputs. The engine's `Stats`
report the tier: `rewrites` is the number of values rewritten; `isDefEq fallbacks` the entries of `Sym`'s
`isDefEq` cache, i.e. the distinct pairs of terms compared by `Meta.isDefEq` (a firing rewrite compares the
lemma's instance with the value's; 0 on the rules without constants, a size-independent handful with them);
`instance syntheses` the entries added to `Meta`'s instance cache (the lemmas' instance parameters, once per
type and class). Neither grows with the size of the input.

```lean
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => let y := x * x; y + Real.sin x) f' := ⟨_, by data_synth⟩
```

Benchmarks (wall clock; one synthesizer per `## <name>` section of `benchmarks/RESULTS.md`, which a run
updates for the synthesizers it ran; registry in `NumLeanADTests/Bench/Synthesizers.lean`):

```bash
scripts/bench.sh                        # builds, runs `fast` (forward, the families it is registered for, n = 64…512), updates its section (about 40 min on a quiet machine, 94 min at load 4–14)
BENCH_SYNTH="naive" BENCH_SIZES="8 16" BENCH_FAMILIES="let chain,diamond" BENCH_MODES=forward scripts/bench.sh
BENCH_DRY=1 scripts/bench.sh            # print the sections, leave RESULTS.md alone
```

`BENCH_SYNTH` selects among `naive`, `spike-packing`, `spike-fnvars`, `spike-fnvars-eq`, `fast`, `fast-raw`
(`fast` without let normalization, the Phase 1 output of about 5n bindings, for comparison) and `spike-final`
(the final-pass candidate of Phase 3, kept for the comparison in the plan).

The benchmark has twelve families (`NumLeanADTests/Bench/Generators.lean`, `BENCH_FAMILIES` selects by name): the
seven of the table below, `let chain`, `left product`, `balanced product`, `diamond`, `repeated squaring`,
`wide projections` and `composition chain`, and five with numerals mixed in for the propositional tier: `let chain const`,
`diamond const`, `repeated squaring const`, `balanced product const` and `zero chain` (`x * 0` followed by
products with `x`, so everything is zero and the whole output collapses). The benchmark also counts the output's trivial bindings (value
zero or an atom), which must be none.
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
2026-10-07/08, forward, n = 64…512, median of three, 96 minutes). **The machine was loaded** (load average 7.69
at the start and 5.31 at the end, other builds running), so this run gives no verdict against the budgets
(exponent ≤ 1.2; ≤ 1 ms per source binding at n = 512, wide projections ≤ 1.5): the quiet-machine run is still
owed. Per row of `fast` (normalization on), on the gated quantity, with the output bindings of `fast-raw`
(the same engine without normalization, about 5n bindings on the let chain) for comparison:

| benchmark | gate | exponent 64→512 | ms/binding at 512 | normalization at 512 (ms, exponent) | output bindings (`fast` / `fast-raw`) | statement check at 512 (ms) |
|---|---|---:|---:|---:|---:|---:|
| let chain | net | 0.81 | 1.44 | 12.5, 0.44 | 1024 / 2564 | 12.1 |
| left product | synthesis | 0.97 | 1.03 | 39.7, 0.76 | 10 / 3595 | 225727.6 |
| balanced product | net | 0.31 | 0.13 | 3.1, 0.24 | 10 / 196 | 152.6 |
| diamond | net | 1.03 | 1.13 | 9.9, 0.72 | 1024 / 532 | 7.1 |
| repeated squaring | net | 0.96 | 0.74 | 5.4, 0.72 | 1024 / 522 | 7.0 |
| wide projections | synthesis | 1.29 | 3.95 | 161.7, 1.14 | 3066 / 6640 | 220342.6 |
| composition chain | net | 0.89 | 0.93 | 8.7, 0.66 | 1024 / 527 | 10.4 |

The `normalization` column is the time the emitter spent inside the synthesizer call: the emission of a
rule instance's output body is compiled once per shape of its inputs and instantiated by each node, so it is
2–10% of the synthesis time. The full time of the two deep-product rows is the kernel's check of the
statement's nested-`Prod` instances, which the proof repeats; it is reported in `statement check` and not
charged to the synthesizer. The normalized output is linear, 2n bindings (the primal and the tangent of each
source binding) on the chain-like families; on the diamond, repeated squaring and composition chain that is
more than `fast-raw`'s distinct pair-valued `let`s (about n), because the pairs are split into components; the
product families collapse to 10. Every row has 0 `isDefEq` fallbacks and 0 instance syntheses. The `fast` and
`fast-raw` rows were measured 70 minutes apart under a changing load, so they are not comparable cell by cell.

What is still `sorry`: the proofs of the rules in `NumLeanAD/AD/HasFwdFDeriv.lean` and
`HasRevFDeriv.lean` (statements ported from SciLean); side conditions of rules (the `x ≠ 0` of `/`)
are discharged with `sorry` by the engine until there is a discharger. The engine itself and the
closing pass contain no `sorry`. The reverse-mode rules are not yet tagged `@[data_synth]`.

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md) (its predecessor, `data_synth_symm_plan.md`, is archived at tag `archive/data-synth-arena-v1`).
