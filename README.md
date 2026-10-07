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
scripts/bench.sh                        # builds, runs `fast` (forward, seven families, n = 64…512), updates its section (about 45 min)
BENCH_SYNTH="naive" BENCH_SIZES="8 16" BENCH_FAMILIES="let chain,diamond" BENCH_MODES=forward scripts/bench.sh
BENCH_DRY=1 scripts/bench.sh            # print the sections, leave RESULTS.md alone
```

`BENCH_SIZES` defaults to the synthesizer's `defaultSizes` (`fast`: 64 128 256 512; `naive`: 8 16 32 64).
The timed region (`ms`) is the synthesizer call, `mkApp pre f'` and the kernel check of the theorem, median
of three; the statement prefix `pre` is built outside it. Two more columns are measured outside the timed
region, per size: `statement check`, the kernel check of the statement `pre f'` alone as an axiom (the cost
of the statement's own instances, not charged to the synthesizer: the `exponent` and `ms/binding` columns
are of `ms` minus it), and `synthesis`, the synthesizer call alone. A run over the heartbeat budget
(`BENCH_HEARTBEATS`, in thousands, default 2000000) is a `timeout`.

<<MEASURED>>

What is still `sorry`: the proofs of the rules in `NumLeanAD/AD/HasFwdFDeriv.lean` and
`HasRevFDeriv.lean` (statements ported from SciLean); side conditions of rules (the `x ≠ 0` of `/`)
are discharged with `sorry` by the engine until there is a discharger. The engine itself and the
closing pass contain no `sorry`. The reverse-mode rules are not yet tagged `@[data_synth]`.

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md).
