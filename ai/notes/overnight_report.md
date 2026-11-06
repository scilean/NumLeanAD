# Overnight report

In progress. Started 2026-11-03 on the Ryzen 9 9950X3D machine (16 cores, 32 threads, 91 GB RAM).

## 1. Result per goal

- Goal 1: **done**, branch `plan/data-synth-fast-plan-phase-6` at the s8 commit (see `git log`), pushed; build green. s5 19 min quiet
  table, all gates met; A/B no regression; s6 llsq rows (reverse normalizer near-cubic on the nested-product input, exponent 2.93);
  s7 SciLean comparison (m ≤ 32 only for SciLean, 0.01 / 0.06 of its time at 32); s8 README + record + Status: met.
- Toolchain: `ad/numlean-rules` (worktree `~/Documents/NumLeanAD-rules`) is on Lean + Mathlib v4.35.0 (`b927626`) with NumLean
  v4.35.0 required (`da09582`); the engine compiled unchanged, no pin changed, sanity rows within noise (23.9 / 237.1 ms at n = 64),
  NumLean's 310 modules build with `-mfma -ffp-contract=off`. 5.5 min, Mathlib from the local cache.
- Goal 2: design note written (`ai/notes/numlean_ad_rules.md`); rules not started.
- Goal 3: primals of hello, llsq, lse, ode, det, kmeans on `gradbench/primals` (worktree `~/Documents/NumLeanAD-gradbench`,
  commits e81e75f…b0ea016), generic over `R`, engine surface (`Fin.foldl` sums, `Tensor.ofFn`), 26/26 reference values from
  GradBench's C++ `tools/manual` match at 1e-4 at `Float64` (`lake build NumLeanADGradBenchTests`). Finding: `Finset.sum` needs
  `AddCommMonoid R`, which `Float64` lacks, so Float64-runnable programs sum with `Fin.foldl` (gap G1). gmm and lstm added (31/31 reference values ok, commits 073db6f…4495015); a timing harness exists
  (`BENCH_REPS=5 lake lean Tests/NumLeanADGradBenchTests/Timing.lean`, run only loaded so far: no numbers recorded). ba and ht added (34/34 reference values ok, commits c402e5f…1b4945f): 10 of 12 evals have primals; particle
  and saddle need nested AD. A GradBench tool `numlean` (`lean_exe gradbench`, commits 24ee862, 4490cdb) speaks the protocol and passes
  GradBench's own evals for all ten primals (`Benchmarks/scripts/gradbench_run.py` shim, no Docker; a scratchpad venv supplies pydantic);
  gradient requests answer `not implemented`. The compiled exe is ~100× faster than the precompiled-generic `#eval` path (ba1
  objective 10 ms vs 1.2 s). particle and saddle primals (hand-written inner gradients as marked stand-ins) complete the twelve (36/36 reference
  values ok); `lean_exe gradbench-time` timed the compiled primals on the quiet machine (CPU 3, load 0.15, 50 reps; in
  `Benchmarks/GRADBENCH.md`): llsq n64·m128 8.5 µs, gmm d10 15 µs, lstm l4-c16 40 µs, ht 0.57 ms, ba1 10.3 ms, particle 5.5 ms. A style review's findings were applied (tests fail the build on a mismatch and pin the 36 `ok` lines,
  one decoding path shared by tests, tool and timing with every size checked, `dot`/`rnorm`/`matMul`/`sumExp` kernels instead
  of index loops, GRADBENCH.md table-first with the prose in `ai/notes/gradbench_tool.md`); branch at 7b3239a. Gradients wait
  for goal 2's rules.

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
