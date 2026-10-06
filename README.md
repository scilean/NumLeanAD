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

Benchmarks (wall clock, naive reference synthesizer for now):

```bash
scripts/bench.sh                        # builds, runs the harness, writes benchmarks/RESULTS.md (about 35 min)
BENCH_SIZES="8 16" scripts/bench.sh     # other sizes (default: 8 16 32 64)
```

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md).
