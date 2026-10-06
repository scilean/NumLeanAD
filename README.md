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
scripts/bench.sh                        # builds, runs `fast` (forward, seven families, n = 64…512), updates its section (about 20 min)
BENCH_SYNTH="naive" BENCH_SIZES="8 16" BENCH_FAMILIES="let chain,diamond" BENCH_MODES=forward scripts/bench.sh
BENCH_DRY=1 scripts/bench.sh            # print the sections, leave RESULTS.md alone
```

`BENCH_SIZES` defaults to the synthesizer's `defaultSizes` (`fast`: 64 128 256 512; `naive`: 8 16 32 64).
The timed region is the synthesizer call, `mkApp pre f'` and the kernel check of the theorem, median of
three; the statement prefix `pre` is built outside it. A run over the heartbeat budget
(`BENCH_HEARTBEATS`, in thousands, default 2000000) is a `timeout`.

Measured scaling of `fast` (Phase 1, `## fast` in `benchmarks/RESULTS.md`, 2026-10-07): on the five
scalar-type forward rows (let chain, balanced product, diamond, repeated squaring, composition chain) the
fitted exponent between n = 64 and n = 512 is 0.54 to 1.10 and the time at n = 512 is 0.40 to 0.96 ms per
source binding (synthesis plus the kernel check; about two thirds of it is the interpreted synthesis),
with 0 `isDefEq` fallbacks and 0 instance syntheses. Left product and wide projections take 154 s and
142 s at n = 512: the kernel's check of the statement alone (its nested `Prod` instances, with no proof
at all) is about 140 s there and grows about 4.5× per doubling, so these two rows are open pending a
decision on how to time them; the engine's own synthesis on them is 0.74 and 1.84 ms per binding.

What is still `sorry`: the proofs of the rules in `NumLeanAD/AD/HasFwdFDeriv.lean` and
`HasRevFDeriv.lean` (statements ported from SciLean); side conditions of rules (the `x ≠ 0` of `/`)
are discharged with `sorry` by the engine until there is a discharger. The engine itself and the
closing pass contain no `sorry`. The reverse-mode rules are not yet tagged `@[data_synth]`.

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md).
