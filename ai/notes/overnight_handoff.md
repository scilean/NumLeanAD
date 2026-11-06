# Overnight handoff: NumLeanAD

Written 2026-11-03 for a fresh agent on a different machine. The machine is free and the owner, Tomáš,
wants as much work as possible done overnight in this direction, without stopping to ask. He reads
`ai/notes/overnight_report.md` in the morning.

Goals, in order:

1. Finish the workflow plan: run the benchmarks and complete Phase 6.
2. Start a library of AD rules for NumLean, modelled on SciLeanLegacy.
3. Start the GradBench benchmarks.

Goals 2 and 3 feed each other: after goal 1, let the GradBench evals decide which rules come next.

## How to work

- **Don't stop for decisions.** Choose, write the choice and why in `ai/notes/overnight_decisions.md`
  (one line or two each), and go on. Stop on an item only if it is truly blocked; record the blocker,
  then move to the next item. Never sit idle while any goal has work left.
- **Report honestly.** Keep `ai/notes/overnight_report.md` current as you go, so a crash loses nothing:
  what is done, what was measured, what failed, what is `sorry`, what you decided, what needs Tomáš's eye.
  A documented stop is a good outcome. A claim you did not check is not.
- **Commit small and often**, each commit building, with this trailer:
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. Push after each commit if this machine has
  push access to `scilean/NumLeanAD`. If it does not, commit locally and say so in the report.
- **Git:** work only on `plan/data-synth-fast-plan-phase-6` (goal 1) and a new branch
  `ad/numlean-rules` from its tip (goals 2 and 3). Never push `master`, never force-push, never move or
  create tags, never open PRs or issues, never fork or post anything publicly. Tomáš reviews the branches.
- **Secrets:** never print or commit tokens or keys.
- **Mathlib:** `lake exe cache get` after any manifest or toolchain change, and never build Mathlib from
  source. Compiling its `:c.o` objects when linking an executable is expected. If `lake build` starts
  compiling Mathlib modules, stop that build and fix the cache. Never `lake clean`; no broad recursive
  deletes.

## Setup on this machine

```bash
git clone -b plan/data-synth-fast-plan-phase-6 git@github.com:scilean/NumLeanAD.git
cd NumLeanAD && lake exe cache get
```

Read `README.md` and `ai/notes/data_synth_fast_plan.md` first. Other sources (clone them next to this repo):

- **SciLeanLegacy:** `git@github.com:lecopivo/SciLean.git`, toolchain `v4.28.0-rc1`. Read-only, never modified.
- **GradBench:** `https://github.com/gradbench/gradbench`. Read-only.
- **NumLean:** `git@github.com:scilean/NumLean.git` (private), tags `v4.34.1` and `v4.35.0`.
- **GradBench primals:** branch `plan/gradbench-primals-plan` of NumLean, `Tests/GradBench/*.lean`. If the
  branch is not on GitHub, see goal 3.

## Goal 1: finish the workflow plan

The plan is `ai/notes/data_synth_fast_plan.md`. Phases 0-5 passed their gates. Phase 6 steps s1-s4 are done;
the tip of this branch has the s4 fix, `c163645`. The workflow engine's state stays on Tomáš's laptop, so do
steps s5-s8 below by hand, in order. Their text is the engine's own and is reproduced in full at the end of
this file.

Adjustments for this machine:

- **Quiet means quiet.** Run nothing else during s5, s6 and the timed part of s7: no other `lean` or `lake`,
  and no parallel agent work. Start them with `nohup` and poll. Use the wait to read SciLeanLegacy, the
  GradBench specs and NumLean, and to write notes. Do not compile.
- **Pinning:** `BENCH_TASKSET=0-11` was that laptop's performance cores. Use a suitable CPU list here and
  record it. Avoid hyper-threads and mixed core types where you can.
- **Record the machine:** put the CPU model, core count, RAM, loads and pinning in the `RESULTS.md` header and
  in the record.
- **Budgets are not adjusted.** They were set on the laptop, and all earlier tables came from it. Exponents
  carry over; ms per binding depends on the CPU. So also run `Benchmarks/scripts/ab.sh` here, reference `30ce847`
  (Phase 4). `s2.1` says the export `/tmp/numleanad-ab/30ce847` exists; it does not exist here, so the script
  re-exports and builds it. Give each `ms` verdict with this caveat.
- **s7:** the script's default `$HOME/Documents/SciLean` becomes your SciLeanLegacy clone (set `SCILEAN_DIR`).
  It needs that toolchain's prebuilt oleans. If that checkout cannot be built in about an hour, without
  building Mathlib from source, skip the comparison and write that down. s7 is a reference, not a gate.
- **The proof shape stays.** Tomáš reviews the reverse proof shape himself when the plan ends. Don't change
  it. Report the numbers he needs: the budget is ≤ 2.0 exponent and ≤ 40 ms per binding, provisional.
- **Done when:** the s8 `Status:` line is written, the build passes, and the branch is pushed.

## Toolchain step, between goals 1 and 2

Goal 1 stays on Lean `v4.34.1`, so the tables remain comparable with the earlier phases. Then, on
`ad/numlean-rules`, move to Lean and Mathlib `v4.35.0` in one commit "Bump to v4.35.0", before adding NumLean,
because NumLean is on 4.35 now. Breakage seen so far: `git show v4.35.0` in NumLean and SciLean, and:
`push_neg` → `push Not`, `dif_neg` → `dite_eq_right`, `Mathlib.Data.Prod.Lex` → `Mathlib.Order.Prod.Lex.Basic`,
`if_true` → `ite_true`, `Mathlib.Topology.Algebra.Module.Equiv` → `.Equiv.Basic`, and an unused-tactic linter
that flags dead `first` alternatives and tactics after a closed goal. Lake warns for each file without a
`module` header that imports a module-system package: migrate, or set `allowNonModules = true` on the narrowest
`lean_lib`. Check `NumLeanADTests` and a small bench still agree. If the SymM engine breaks badly and this eats
more than about two hours, go back: pin NumLean to `v4.34.1` on Lean 4.34.1, do goals 2 and 3 there, and say so.

Add NumLean with `require NumLean from git "git@github.com:scilean/NumLean.git" @ "v4.35.0"`. Every package
depending on NumLean needs `moreLeancArgs := #["-mfma", "-ffp-contract=off"]`; the current `-march=native` lacks
`-ffp-contract=off`, which is mandatory. Read `NumLean/Interfaces/README.md` first. Note that NumLeanAD
deliberately dropped its NumLean dependency on 2026-10-06, and this reverses it because Tomáš now wants rules for
NumLean: keep the engine itself free of NumLean, and put NumLean rules in their own modules.

## Goal 2: AD rules for NumLean

Model: `SciLean/AD/` in SciLeanLegacy (about 6,100 lines): `HasFwdFDeriv`, `HasRevFDeriv`, `Rules/Common`, `Exp`,
`Log`, `MatVecMul`, `VecMatMul`, `IndexType/{Sum,Fold,Min,Max}`, `DataArrayN/{Det,Diag,FromRn,Logsumexp,Minor,
Reshape,RSum,ScalAdd,Softmax,Sum,SumMiddleR,SumRows,ToRn,Trace}`; also `Data/DataArray/Operations`,
`Data/ArrayOperations/Operations`, and `Examples/GMM`. Use it for which rules exist and how they are shaped, not
as code to copy: types differ (`DataArrayN` vs `Tensor`), and it has many `sorry`s.

Target: `HasFwdFDeriv` and `HasRevFDeriv` rules, usable by this repo's `data_synth`, for NumLean's `Tensor`
operations: `x[i]`, `Tensor.ofFn`, `+`, `-`, `•`, `neg`, `dot`, `matVecMul`, `vecMatMul`, `matMul`, `axpy`,
`reshape`, sums, folds, `Tensor.maxEntry`, `logSumExp`, `softmax`, then `det`, `trace` and so on as the evals
need them, and scalar functions: `exp`, `log`, `sqrt`, powers.

Start with a short design note, `ai/notes/numlean_ad_rules.md`, at most 80 lines, answering first:

- **The crux: how does a derivative run at `Float64`?** The relations are stated over `RCLike K` with Mathlib
  spaces, while NumLean programs are generic in `R` with `[RealModelOps R Rs]`, and `Float64` is not a field.
  Read how SciLeanLegacy handles it and how NumLean splits data from laws (`Lawful*`, `ToReal`, `LawfulRounding*`).
  The natural shape is: state and prove at `ℝ`, where `ℝ^[n]` has `NormedAddCommGroup` and `InnerProductSpace`
  (`NumLean/Data/Tensor/Algebra/Lawful.lean`), and synthesize a witness that is generic in `R` and so also runs
  at `Float64`. Test that idea on one operation end to end before writing many rules. If it fails, that is the
  most useful result of the night: write it up clearly.
- Which `AdjointSpace` instance `Tensor` gets, and whether the bridge belongs here (`NumLeanAD/Mathlib/`).
- Known gaps: `FiniteDimensional ℝ (ℝ^[n])` is missing, and `fun_prop` has no theorems for `Tensor.dot`, so
  continuity of `dot` has no `fun_prop` route. Local proof today goes through `inner` (`normal.dot x = inner ℝ
  normal x := rfl`) and `Tensor.euclideanEquiv`.

Rules for the rules:

- **Proofs:** NumLean's standard is no `sorry`. Prove each new rule where you reasonably can. Prefer fewer
  proved rules to many unproved ones, but when an eval needs a rule whose proof is hard, leave one `sorry`
  and list it in the report. Never add `axiom` or `native_decide`.
  Existing `sorry`s in `NumLeanAD/AD/*` (65 today) count as debt: report the count, and reduce it when convenient.
- **Kernels, not loops.** Derivatives and adjoints use NumLean's kernels (`dot`, `axpy`, `matVecMul`, ...), never
  hand-written numeric inner loops. A missing or slow kernel is a NumLean gap: log it, and do not work around it.
- **Multi-index:** `R^[n, m]` and `x[i, j]`, never flat `R^[n * m]` by hand. `x[i]` with `Nat` is the simp
  normal form; never tag `getElem_eq_get` `@[simp]`.
- **Do not edit NumLean.** Log every missing or awkward thing in `ai/notes/numlean_gaps.md`: what, where hit, a
  proposed signature. Search NumLean and Mathlib before defining a helper; a duplicate is a defect. General
  Mathlib facts go in `NumLeanAD/Mathlib/...`.
- **Generic constructions:** rules over general index types and dimensions, not `det2`/`det3`.
- **Style:** named binders before `:`, shared binders in `variable`, `‖x‖` not index sums, spelled-out types
  (no `abbrev` for callback types), dot notation, standalone type names, no history words ("new", "old", "v2")
  in names or comments, no aliases or transitional shims. README stays short; file maps go in an `AGENTS.md`.
- **Tests:** pinned `data_synth` outputs with `#guard_msgs`, as `Tests/NumLeanADTests/DataSynth/PortedTest` does, plus
  a run-time check of derivatives at `Float64` against finite differences or a reference.

## Goal 3: GradBench

GradBench's 12 evals: `hello`, `llsq`, `lse`, `det`, `ode`, `kmeans`, `gmm`, `lstm`, `ba`, `ht`, `particle`, `saddle`.
Spec: `evals/<eval>/README.md`. Reference code: `cpp/gradbench/evals/<eval>.hpp`. Old SciLean tool: `tools/scilean/`
(`hello`, `llsq`, `kmeans`, `gmm`, `lstm`), which also shows the JSON protocol wrapper.

- **Primals:** `plan/gradbench-primals-plan` of NumLean has generic primals of all evals with reference tests,
  written against an older NumLean, and its gap log in `ai/notes/gradbench_primals_plan.md`. Port them to
  `Benchmarks/NumLeanADGradBench/<Eval>.lean` in a new `lean_lib` here, fixing them for the current API. If the branch is not
  on GitHub, write the primals from the spec and say so. `particle` and `saddle` need nested AD; do them last.
- **Goal for each eval:** the gradient comes from `data_synth`, runs at `Float64`, and its value matches the C++
  reference on GradBench's inputs. Order: `hello`, `llsq`, `lse`, `kmeans`, `ode`, `det`, `gmm`, `lstm`, `ba`, `ht`.
  Each failure tells you the next rule or engine feature: record it, implement it when reasonable, and go on.
- **Measure:** one table per eval in `Benchmarks/GRADBENCH.md`: elaboration time and output size of the
  derivative, run time of primal and gradient at `Float64`, gradient/primal ratio, against `tools/manual` if you
  can run it. Timing runs are on a quiet machine, pinned, with the machine recorded. Never present a loaded number
  as a result.
- **Tool wrapper:** a `tools/numlean`-style executable speaking GradBench's protocol is wanted later, in a fork.
  Build it here if evals work and time remains; do not create a fork or upload it anywhere.
- **Known limits to expect** (see the README after s8): no `^`, `match`, `log` or `sqrt` rules yet, no pi-typed
  inputs, and no `let` under a binder in reverse mode. These are the first engine and rule work the evals demand.

## Morning report

`ai/notes/overnight_report.md`, one page, in this order:

1. Result per goal: done, partial or blocked, with branch and commit.
2. The goal 1 verdicts (met or not met) with the numbers, the machine and loads.
3. The answer to the crux: does a synthesized derivative run at `Float64`, and how?
4. Table of evals: primal, gradient, value checked, timing.
5. `sorry` count before and after; rules added, proved and unproved.
6. Decisions you made that he may want to reverse.
7. NumLean gaps found, most important first.
8. What is next.

Keep claims exact: say what you ran, and what you did not.

# Plan steps s5-s8, verbatim from the workflow engine

Read these with the adjustments under goal 1.

## s5: The full table at n = 64…2,048 on a quiet machine and the owed verdict of every gate

Pre-flight first: `BENCH_DRY=1 BENCH_REPS=1 BENCH_SIZES=2048 BENCH_FAMILIES="let chain,sum chain" BENCH_MODES="forward reverse" BENCH_HEARTBEATS=20000000 Benchmarks/scripts/bench.sh` must give no `error`; if the sum chain hits the recursion limit, raise `maxRecDepth` in `withBudget` (`Tests/NumLeanADTests/Bench/Harness.lean`) to 8192 and say so in the record. Then the run: machine quiet (1- and 5-minute loads below 1.5, no other `lean`/`lake` process, and nothing else started for its duration), pinned to the P-cores, `BENCH_SIZES="64 128 256 512 1024 2048" BENCH_HEARTBEATS=20000000 BENCH_DEEP_MAX=512 BENCH_TASKSET=0-11 Benchmarks/scripts/bench.sh` (both modes, all thirteen families; left product and wide projections are synthesis-only above 512), started with `nohup … > /tmp/bench-full.log 2>&1 &` and polled; expect about three hours. If the machine cannot be quiet, do not run loaded: report a blocker. Afterwards `## fast` in `Benchmarks/RESULTS.md` is the new table. Verdicts, in `ai/notes/data_synth_fast_plan.md`: for each deferred gate one sentence appended to its `### Record` in place of the owed-run wording (compress those resolved sentences so the note stays under 400 lines; keep the history, drop only the repetition): Phase 1 (forward rows at 512: exponent 64→512 ≤ 1.2 and ≤ 1 ms per source binding on `net`, wide projections ≤ 1.5 on synthesis), Phase 2 (the same with normalization on, normalization linear), Phase 3 (the constant families, no trivial binding), Phase 4 (reverse let chain, diamond, repeated squaring, composition chain: exponent ≤ 2.0, ≤ 40 ms per binding on `net`), Phase 5 (`sum chain` both modes), each `met`/`not met` with the numbers and the load. The Phase 6 record gets the scaling 512→2048 per family (the new column), which rows were synthesis-only, `error` or `timeout`, and the run's duration and loads. Update the README's `Measured scaling` paragraph and its per-row table to this run (date, loads, pinning, the verdicts, the 512→2048 exponents); the rest of the README is s8. Do not adjust any budget.

## s6: The GradBench `llsq` objective as a generator family and an end-to-end test, with its rows

The example is GradBench's `llsq`: y(x) = ½ ∑_{i<N} (s_i − ∑_{j<m} x_j t_i^j)² with t_i = −1 + 2i/(N−1), s_i = sign(t_i); N = 1024 data points (a literal), m the size (GradBench's default m is 128). Within the supported surface: x ∈ ℝ^m is the right-nested product `ℝ × (ℝ × … × ℝ)` of `wideProjections` (x_j the projection chain `x.2.….1`), the inner sum is unrolled as `x₀ + x₁ * t + x₂ * t ^ 2 + …` (left-nested `+`), the square is `d * d` with `d` repeated syntactically (no `^` rule, and reverse mode takes no `let` under the sum's binder), `t := -1 + 2 * ((i : ℕ) : ℝ) / (N - 1)` built once per term and shared, `s := Real.sign t` (`Mathlib/Data/Real/Sign.lean`), the powers `t ^ j` with literal `j : ℕ` (closed in `x`, so constants to the engine, like `↑↑i` in `sum chain`). (1) `Tests/NumLeanADTests/Bench/Generators.lean`: `llsq (m : Nat) : MetaM Expr` building `fun x : ℝ^m => ∑ i : Fin 1024, (1/2 : ℝ) * (d * d)` directly with loose bound variables as the other generators do, in a new `exampleFamilies : Array Family` that is not part of `families`; `Harness.runAll` admits an example family only when `BENCH_FAMILIES` names it, in both modes (`reverseFamilies` includes `llsq`). (2) `Tests/NumLeanADTests/Bench/GeneratorsTest.lean`: `llsq 4` is defeq to the elaborated source form of (3) and type-checks. (3) `Tests/NumLeanADTests/DataSynth/LLSQTest.lean`, imported by `Tests/NumLeanADTests.lean`: `def llsq₄ (x : ℝ × ℝ × ℝ × ℝ) : ℝ := ∑ i : Fin 1024, …` in source, then `example : ∃ f', HasFwdFDeriv ℝ (fun x => llsq₄ x) f' := ⟨_, by unfold llsq₄; data_synth⟩`, the same for `HasRevFDeriv`, with the synthesized `f'` pinned by `#guard_msgs` as `PortedTest`'s `portOut` does, and one `revFDeriv ℝ llsq₄ = …` through `revFDeriv_simproc` (`by unfold llsq₄; simp only [revFDeriv_simproc]`) with the pinned right-hand side. (4) The rows: on the quiet machine, pinned, `BENCH_SECTION="example llsq" BENCH_FAMILIES=llsq BENCH_SIZES="4 8 16 32 64 128" BENCH_MODES="forward reverse" BENCH_TASKSET=0-11 Benchmarks/scripts/bench.sh` writes `## example llsq` (the gate is `net`; the exponent falls back to the two largest sizes); then add above its table, by hand in `RESULTS.md`, two lines: the formula and the Lean source of `llsq₄`. Record the choice of the example in one paragraph at the end of the plan note's Phase 6 section (why `llsq`, the product encoding, `d * d`, N = 1024), within 400 lines.

## s7: The same `llsq` through SciLean's `data_synth` and the side-by-side section

Reference only, not a gate. Add `Benchmarks/scilean/LLSQ.lean`, a Lean 4.28.0-rc1 file (`import SciLean`) that is run against the read-only checkout by `Benchmarks/scripts/scilean_llsq.sh`: `lake +leanprover/lean4:v4.28.0-rc1 -d "${SCILEAN_DIR:-$HOME/Documents/SciLean}" env lean "$PWD/benchmarks/scilean/LLSQ.lean"` (verified: this runs `data_synth` on an external file in 12 s against the prebuilt oleans and builds nothing; the explicit toolchain is required, the default one cannot read the oleans). SciLean is never modified: the script records `git -C $SCILEAN_DIR status --porcelain` before and after and fails if they differ. The file defines `llsq_m` for m ∈ {4, 8, 16, 32, 64, 128} as the same function as s6 (same product encoding, same unrolled polynomial, `d * d`, N = 1024, `Real.sign`), generated inside the file by a small `macro`/`elab` from m or written out; use Mathlib's `∑ i : Fin 1024` if SciLean's `data_synth` has a `Finset.sum` rule (check `SciLean/AD/HasRevFDeriv.lean` and `AD/Rules/IndexType/Sum.lean`), else SciLean's `∑ᴵ` (`IndexType.sum`; `IndexType (Fin n) n` exists) and state the difference in the section. For each m and each of `HasFwdFDeriv ℝ`, `HasRevFDeriv ℝ`, it times in `CommandElabM` the `elabCommand` of `theorem … : ∃ f', R ℝ llsq_m f' := ⟨_, by data_synth⟩` (synthesis plus the declaration's kernel check, the analogue of our `ms`), median of three, under a `maxHeartbeats` bound so a size SciLean cannot finish prints `timeout` and later sizes are skipped, and counts the `letE` nodes (SciLean emits `have`s) of the witness with a copy of our `countLets`; it prints a Markdown table `| m | forward ms | reverse ms | forward bindings | reverse bindings |` with Lean's version and the load. Then `Benchmarks/scripts/example_llsq.sh`: runs our driver as in s6 (`BENCH_SECTION="example llsq"`, dry) and the SciLean script, composes one `## example llsq` section (header line with both toolchains, loads, pinning; the formula and the source of `llsq₄`; `### NumLeanAD` table; `### SciLean` table; one line comparing, at the largest m both finished, the ms and the bindings in each mode) and merges it with `Benchmarks/scripts/merge_results.sh`, replacing s6's section. Run it on the quiet machine, pinned. Mention the SciLean run in the plan note's Phase 6 record in one sentence (the ratio at the largest common m).

## s8: README: what is supported, the measured scaling, what is still `sorry`; the Phase 6 record

Rewrite the README so that it states, each in its own section: (1) what is supported, audited against the code (relations, operations, products, `let` at the top of the body, pi/sum/fold over `Fin n`, local hypotheses, dischargers, the simproc form, leading lets) and what is not (`^`, `match`, `log`/`sqrt` and other functions without rules, pi-typed inputs, `let` under a binder in reverse mode, the `0 + dy` of a fold's first update), plus the example (`llsq`, pointing at `LLSQTest` and `## example llsq`) and the scripts (`bench.sh`, `ab.sh`, `example_llsq.sh`, `scilean_llsq.sh`, `Profile.lean`, `RevProf.lean`) with their variables; (2) the measured scaling from the quiet run of s5 (the per-row table with exponent 64→512 and 512→2048 and ms per binding at 512, the verdicts against the budgets, the A/B result, the profile's attribution, the SciLean comparison in one sentence); (3) what is still `sorry`: the rule proofs in `NumLeanAD/AD/HasFwdFDeriv.lean` and `HasRevFDeriv.lean`, the `from_has*` theorems, `hp₁` of the lifted levels without a discharger, side conditions without a discharger; the engine and the closer contain none (verify with `grep -n sorry NumLeanAD/Tactic -r`). Remove sentences that describe the loaded runs as current. Finish the Phase 6 record in `ai/notes/data_synth_fast_plan.md` (five lines: modules and files added, the A/B, the profile and the fix or decision, the verdicts and scaling, the example against SciLean; and a `Status:` line against the exit criterion), compressing earlier resolved deferral sentences as needed so the note is under 400 lines.
