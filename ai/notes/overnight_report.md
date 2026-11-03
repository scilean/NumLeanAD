# Overnight report

In progress. Started 2026-11-03 on the Ryzen 9 9950X3D machine (16 cores, 32 threads, 91 GB RAM).

## 1. Result per goal

- Goal 1: in progress. s5 done (2026-11-03 16:57–17:16, 19 min, quiet, CPUs 0-7, n = 64…1024, all 90 cells, no
  error/timeout; `## fast` in RESULTS.md). A/B against 30ce847 done (`## ab-phase4`, 17:17–17:30, load 1.42 → 1.02, CPUs 0-7): at 512 net 0.72 / 0.72 / 0.80 on the
  reverse let families (the s4 fix is in the current tree, not in the reference), synthesis 1.03–1.07, wide projections 1.07;
  no regression. s6 done (`f6d45fd`): `llsq` family, `LLSQTest` pinned, rows at m = 4…128. Finding: reverse llsq at m = 128 takes 49.8 s,
  24.3 s of it in the normalizer, exponent 2.91 between 64 and 128: the emitter is near-cubic on an m-deep nested-product
  input (the tuple-valued cotangent accumulation), while forward is 1.8 s with the statement check dominating. s7 code committed and smoke-tested (SciLean's data_synth synthesizes the same llsq; at m = 8, 1 rep: 474 / 528 ms
  against our 39 / 79 ms); the quiet run done (`## example llsq`): SciLean finishes m ≤ 32 (17.3 s / 19.0 s at 32 against our 0.16 s / 1.07 s),
  times out at 64 and cannot even elaborate the m = 128 definition at default heartbeats; both engines are superlinear in m on
  the nested-product encoding. s8: README rewritten, record and Status being finished.
- Toolchain: `ad/numlean-rules` (worktree `~/Documents/NumLeanAD-rules`) is on Lean + Mathlib v4.35.0 (`b927626`) with NumLean
  v4.35.0 required (`da09582`); the engine compiled unchanged, no pin changed, sanity rows within noise (23.9 / 237.1 ms at n = 64),
  NumLean's 310 modules build with `-mfma -ffp-contract=off`. 5.5 min, Mathlib from the local cache.
- Goal 2: design note written (`ai/notes/numlean_ad_rules.md`); rules not started.
- Goal 3: not started.

## 2. Goal 1 verdicts (machine: Ryzen 9 9950X3D, CPUs 0-7, load 0.16/0.77 → 1.08/1.06)

All met. Forward: exponent 64→512 0.33–1.12 (budget ≤ 1.2; wide projections 1.12 on synthesis, budget ≤ 1.5),
0.06–0.61 ms per binding at 512 (budget ≤ 1; wide 0.93 on synthesis). Reverse: exponents 1.44–1.73 (≤ 2.0),
3.5–10.1 ms per binding (≤ 40; let chain 9.44, diamond 10.02, repeated squaring 10.11, composition chain 3.51,
sum chain 1.53). Caveat: the budgets were set on the laptop; this CPU is ~3× faster on these cells, so exponents
carry over and the ms verdicts are for this machine. Scaling 512→1024: forward ≈ 1.0 (wide projections 1.68 on
synthesis); reverse let chain 1.86, diamond 1.88, repeated squaring 1.89, composition chain 1.98, sum chain 1.22:
the kernel check of the reverse proof is near-quadratic, the shape Tomáš's deferred review concerns.

## 5. `sorry` count

Before: 65 in `NumLeanAD/AD/*` (20 in `HasFwdFDeriv.lean`, 45 in `HasRevFDeriv.lean`).

## 6. Decisions

See `ai/notes/overnight_decisions.md`.
