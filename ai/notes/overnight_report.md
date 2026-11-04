# Overnight report, 2026-11-03/04

Machine: AMD Ryzen 9 9950X3D (16 cores / 32 threads, 91 GB RAM); timed runs pinned to CPUs 0-7 (one core complex, no
hyper-thread siblings). Work was delegated to subagents and reviewed; every number below was produced by a run named here.
Status at the last update (16:30, paused for a machine restart; `ai/notes/restart_notes.md` says how to resume):
`sorry` in `NumLeanAD/AD` and `NumLeanAD/NumLean/Rules`), the restriction step in the engine (llsq gradient 4× faster);
goal 3 primals done, three gradients done, NumLean-vs-C++ comparison and microbenchmark done (§4b). Morning work after
your return (restriction step, `proj_rule` fix, `ofFn`/`replicate`/`sin`/`cos`/`tanh`/`ite` rules, structure derivation
prototype, E6/E7/n-ary slots) ran as parallel agents on separate worktrees; merged into `ad/numlean-rules` at 47e6d65.
Merged at 90e277d: the `autodiff foo in x y` command (`NumLeanAD/NumLean/Autodiff.lean`, note
`ai/notes/autodiff_command.md`): `foo.revDeriv`/`foo.fwdDeriv` with `foo`'s binders only, uncurried theorems by
`data_synth`, `@[data_synth]` `fn` rules with one premise per named argument via arity lemmas; options `conv`, `disch`,
`assuming`, `rules`; recursion rejected. Ode's gradient is its acceptance test (§4). `for_all_fast` done on `ad/for-all-fast` (pre-merged with
the rules head at 0e87ee0, every target green): rules for `ForAllIn'.forAllIn'` over `Std.Rco` ranges through a `for_all_simp`
set (the `Id` `do` sugar unfolded, `forAllInAcc` with the accumulator first because the engine's packed slot wants it so,
E12), `MProd` in the analytic hierarchy with `Prod`-like rules for two-variable loops, the primals' loops rewritten
(`sum`, Horner, kmeans, ht, det and lstm with two `mut`s; Ba, Gmm, GradientDescent had no fold), reference checks
bit-identical, llsq's gradient synthesized through the new rule. In flight: an engine agent on E9–E11 and the `sorryAx`
discharge default (E9 landed at b25d8b6: side conditions are discharged per node on the source). CI: the workflow fetches
`git@github.com:` dependencies over HTTPS with the secret `NUMLEAN_TOKEN` (falls back to the workflow token, which cannot
read the private NumLean), on every branch; green needs that secret in the repository settings. **What went wrong:** the eval agent's last round
ended at 21:15 waiting on a `lake build` whose `OdeTest` (the Float64 check of the synthesized `ode` gradient) was still
running at 08:05; the machine was idle for 11 hours. Its uncommitted work was sorted in the morning (§6).

## 0. Evening update (2026-11-04, latest; §4b's tables below are older)

`ad/numlean-rules` at fd083e3: ba and ht merged, the `ofFn` sweep done, quiet timings done, every target green. Current quiet numbers,
50 reps, CPU 3, against C++ (`benchmarks/GRADBENCH.md`, last section; C++ under about 1 µs is at the clock's resolution):
ode n16 s10 gradient 6.0 µs (C++ closed form), det l5 20.5 / 2.7, kmeans k3 dir 2.7 / 0.1, gmm d10 188 / 4.2, lstm l4 c16 141 / 116 (1.2×),
ba 42.9 ms / 4.0 ms (10.7×), ht 18.4–23.9 ms / 0.25 ms (74–97×, the largest gap left, not investigated), llsq n64 m128 478 / 9.2 (52×).

**Needs your eye: I reversed E15's default.** The quiet run showed stored pairs on every `ofFn` cost ode 5.8×, lstm 2.7×, det 1.9×, kmeans 1.7×,
ba 1.5× and gained only gmm. The reference checks could not see it, since the results are unchanged. Recomputing is the default again;
`gmm` opts in to the stored rules and keeps its gain; no eval got slower. Undo: give the `*_stored_rule`s `@[data_synth]`.
Also: E22, `shareLets` undoing E18's workaround (`Ba.invNorm`); `HypothesesUseTest` enforces your 16:05 condition over the proof terms, with
limits stated in the file; the E21 engine cache bug remains open, worked around in the rules.

## 1. Result per goal

- **Goal 1: done.** `plan/data-synth-fast-plan-phase-6` at `e6b47c8` (s8) plus report commits, pushed, build green, Phase 6
  `Status: met`. s5 (`## fast`, 19 min, quiet, n = 64…1024, 2048 dropped on your word), A/B (no regression), s6 (`llsq` family,
  `LLSQTest`, rows), s7 (SciLean side by side), s8 (README rewritten, record in five lines).
- **Toolchain: done.** `ad/numlean-rules` (worktree `~/Documents/NumLeanAD-rules`) on Lean + Mathlib v4.35.0 (`b927626`) with
  NumLean v4.35.0 (`da09582`); the engine compiled unchanged, no pin changed; Mathlib from the local cache, 5.5 min.
- **Goal 2: the crux answered positively; a first rule library, proved.** `Tensor.dot` end to end at `Float64` (`08390e3`,
  §3). On `ad/rules-linear` (merged into `ad/numlean-rules` at a4913e2): `matVecMul`, `vecMatMul`, `matMul`, `Tensor.sumExp`,
  `Tensor.logSumExp` (gradient `softmax`), `+ − neg •` on tensors, `Axpy.axpy`, `reshape`/`reindex`, all proved, each with
  pinned engine output and a Float64 finite-difference check (≤ 1e-6; `logSumExp` gradient = `softmax` to 1e-12);
  `FiniteDimensional` of `R^[n]` via `linearEquivFun`; witnesses use `vecMatMul`/`matVecMul` kernels, `ofFn` where NumLean
  has no outer product or transpose. The same agent proved the ported core rules (§5) and wrote `AGENTS.md`. On
  `ad/numlean-rules`: proved `getElem` rules, scalar `exp`/`log`/`sqrt` rules, an `ops_simp` set, the `assuming` command,
  `rclikeOfOps` (instance-reducible wrapper, so Sym does not unfold it), the engine fixes of §3 and an engine extension
  (instance copies from the conclusion's codomain, `Rule.hasCod`) for `Tensor.ofFn`, whose three rules are the one
  `sorry`'d NumLean rule (pi form; missing fact: `ofFn` as a continuous linear map with adjoint `dy ↦ (dy[i])ᵢ`). Engine
  limits logged: 3-argument rules, a rule output cannot use a `Prop` argument, a constant scalar fails `NormedAddCommGroup R`
  synthesis, no `let` under a binder in reverse mode, no `dite` rule. `min`/`maxEntry` have no honest global rule (false at
  ties); none added.
- **Goal 3: primals done, tool done, three gradients, a C++ comparison.** All twelve evals' primals, generic over `R`, in
  the engine's surface; 36/36 reference values from GradBench's C++ `tools/manual` match at 1e-4 at `Float64`; the tool
  `numlean` (`lean_exe gradbench`) passes GradBench's own evals for every primal through `scripts/gradbench_run.py` (no
  Docker). Gradients synthesized and reference-checked at Float64: hello, llsq, lse. `ode`: synthesized (213 bindings) but
  its Float64 check did not finish in 10.9 h; not in the tree (§4). `scripts/gradbench_manual_time.py` times the C++
  reference binaries on the same inputs through the protocol's `evaluate` nanoseconds; the comparison is §4b.

## 2. Goal 1 verdicts (load 0.16 / 0.77 at the start, 1.08 / 1.06 at the end)

All met. Forward: exponent 64→512 0.33–1.12 (≤ 1.2; wide projections 1.12 on synthesis, ≤ 1.5), 0.06–0.61 ms per binding at
512 (≤ 1; wide 0.93 on synthesis). Reverse: exponents 1.44–1.73 (≤ 2.0), 3.5–10.1 ms per binding (≤ 40: let chain 9.44,
diamond 10.02, repeated squaring 10.11, composition chain 3.51, sum chain 1.53). Caveat: the budgets were set on your laptop;
this CPU is ~3× faster on these cells, so exponents carry over and the ms verdicts are for this machine. Scaling 512→1024:
forward ≈ 1.0; reverse let families 1.86–1.98 (the kernel check of the proof, the shape your deferred review concerns). A/B
against Phase 4 at 512: 0.72–0.80 net (the s4 `hp₁` proof), 1.03–1.07 synthesis. `llsq`: forward 1.8 s at m = 128 (statement
check 1.0 s), reverse 49.7 s with 24.2 s in the normalizer, exponent 2.93: near-cubic on the nested-product input (the
tuple-valued cotangent accumulation) — a finding for the proof-shape review, and the argument for tensor-typed inputs. SciLean
finishes m ≤ 32 (17.3 s / 19.0 s against our 0.16 s / 1.07 s), times out at 64, cannot elaborate the m = 128 definition.

## 3. The crux: does a synthesized derivative run at `Float64`?

Yes. Rules are Mathlib-typed theorems at a generic lawful `R`: `letI := rclikeOfOps R` inside the statement, over the
component classes `[ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R] [TensorRingOps Rs R]
[LawfulTensorRingOps Rs R]` (the bundled `RealModelOps` is invisible to the pattern compiler: only its projections occur). The
program is a `def` over `[RealModelOps R Rs]` alone whose body is produced by `assuming [ToReal R] [LawfulRealModelOps R]
(_ : RCLike R := rclikeOfOps R) in <term> rewrite_by simp only [revFDeriv_simproc, ops_simp]`
(`NumLeanAD/Tactic/Assuming.lean`): after the rewrite it re-synthesizes every instance subterm that depends on an assumption
without the assumptions (defeq at instance transparency) and fails naming the first survivor. On `dot` the one offender was
the `Star R` argument of `Tensor.instSMul`; `#print pullbackDot` is `fun … [RealModelOps R Rs] … => dr • y`, checked by
`rfl`; at `Float64` it equals the exact gradient and matches central finite differences (`DotTest.lean`), and
`gradDot_spec : HasRevFDeriv R (fun x => x.dot y) …` closes by `data_synth`. `star x = x` is a law, not `rfl`, so spec
theorems of programs go through `hasRevFDeriv_from_hasRevFDeriv (by data_synth) (by funext; simp only [ops_simp])`. Engine
changes needed: Prop-class hypotheses as pattern variables, instance copies never through a `@[reducible]` head, lambda
arguments as holes, copies from the conclusion's codomain (`Rule.lean`); class-typed side conditions by `synthInstance`, a
throwing discharger counts as failing (`Fwd.lean`); `instantiateMVars` on the simproc input (`Simproc.lean`).

## 4. Evals (details in `benchmarks/GRADBENCH.md` on `ad/numlean-rules`)

| eval | primal | value checked | gradient | checked | elaboration, size |
|---|---|---|---|---|---|
| hello | yes | yes | synthesized (`x + x`) | yes, 2 inputs | 18 ms file, 0 lets |
| llsq | yes (Horner fold) | yes, 12 inputs | synthesized (`getElem` rule, two taped folds) | yes, 12 inputs | 17 ms simp, 44 bindings |
| lse | yes (`logSumExp`) | yes, 3 | synthesized: `x.softmax` | yes, 3 inputs | 1.3 ms simp, 0 lets |
| ode | yes (RK4 fold) | yes, 4 | synthesized through `autodiff rk4Step in x y` and `autodiff odeFun in x y` (one `rk4Step.revDeriv` call per step, stages shared inside it) | yes, 4 inputs (whole build 17 s; the inlined attempt had run 10.9 h) | pinned `#print gradient` |
| det | yes (minors, `sum`) | yes | `det1`…`det5` unrolled, each an `autodiff` primitive calling the previous; `gradient` per size | yes, 3 inputs incl. 5×5 | `Det.lean` builds in 8 s |
| kmeans | yes (cost) | yes | `dir = J / H` as GradBench's C++: argmin on the data, `assignedCost` through the `sqDist` primitive, `H` from the counts | yes, 2 inputs | |
| gmm | yes | yes | `jacobian` w.r.t. `(alpha, mu, q, l)` through 8 `autodiff` primitives (`logWishartPrior`, `pointTerm`, …) | yes, 2 inputs | |
| lstm | yes | yes | `jacobian` w.r.t. `(W, E)` through 9 primitives; the step loop calls `stepBody.revDeriv` per step | yes, 3 inputs | |
| ba | yes | yes | sparse `jacobian`, reverse mode, 7 `autodiff` primitives with hypotheses `0 < rot·rot`, `Xcam₂ ≠ 0` selecting the smooth branch; `domainCheck` refuses degenerate input | yes, ba1 (31,843 observations, 5.7e-14, 0.1 s) | `ad/ba-ht` |
| ht | yes | yes | dense `jacobian`, forward mode, 26 unit directions (+2 columns complicated), 14 primitives with `¬ norm < 1e-4`, `0 < aa·aa` | yes, both files (2e-16) | `ad/ba-ht` |
| particle, saddle | yes (hand-written inner gradient, marked) | yes | nested AD | | |

### 4b. NumLean against hand-written C++ (`tools/manual`), same inputs, CPU 3, 50 runs, quiet (08:41, commit 54fdbea)

Computation only on both sides (the NumLean driver times the JSON encoding apart since c63c187; the C++ tool reports the
protocol's `evaluate` nanoseconds). Medians, µs. Full tables and the microbenchmark: `benchmarks/GRADBENCH.md`.

| eval, function | input | NumLean | C++ | ratio |
|---|---|---:|---:|---:|
| llsq primal | n64 m128 | 8.8 | 4.5 | 2.0 |
| llsq gradient | n16 m4 → n64 m128 | 2.9 → 479 (5.0 → 1955 before the restriction step) | 0.1 → 9.2 | 29 → 52 |
| lse primal | n128 | 0.6 | 0.6 | 1.0 |
| lse gradient (`softmax`) | n128 | 1.0 | 0.4 | 2.5 |
| ode primal | n16 s10 | 1.3 | 0.4 | 3.3 |
| det primal | ell 5 | 6.3 | 0.5 | 12.6 |
| kmeans cost | k3 n16 d4 | 0.9 | 0.1 | 9 |
| gmm objective | d10 | 15.4 | 2.6 | 5.9 |
| lstm objective | l4 c16 | 41.3 | 13.1 | 3.2 |
| ba objective | ba1 | 8910 | 613 | 14.5 |
| ht objective | simple | 581 | 60 | 9.7 |

Three separate causes, each measured:
1. **The llsq gradient was 50–212× because of the AD side; the restriction step (34c19ce) took it to 29–52×.** Inside a
   fold the engine's variable is the rule's pair `xa : X × A`, so `x[j]` was `getElem xa.1 j`, not at `x`; a `simple` rule
   not at `x` went through `comp`, whose `f` premise is the plain `HasRevFDeriv` form: one-hot `(0).set j dr` per read.
   Your design (projections simple-only, domain restriction by a cheap check on the argument) is implemented: proved
   `HasRevFDerivUpdate.restrict_fst/snd`, `tryRule` applies a simple rule at a projection chain of the variable and wraps
   it along the chain; every read is now `dx.set j (dx[j] + dr)`, the gradient is linear in `m` (quiet: 2.9 → 118.8 µs for
   m = 4 → 128 at n = 16). The rest is the tape: one heap closure per fold iteration.
2. **Product indices cost 4× in NumLean** (`microbench`, `NumLeanADMicroBench.lean`, quiet): `Tensor.ofFn` over
   `Fin n × Fin m` 2.43 ns/element against 0.49 flat; `getElem` sum with `A[i, j]` 2.19 against 0.54 flat; raw `USize`
   loop 0.36. `IndexType.instProd` (`NumLean/Interfaces/IndexType.lean`) encodes/decodes in `Fin`, so every element does
   `usize_to_nat`, `nat_div`, `nat_mod`, `nat_mul`, `nat_add`, `unbox` in boxed-`Nat` fast paths. That is most of det,
   kmeans, ba, ht. Your call (08:55): no local fix; `Nat` against `USize` indexing is a general NumLean problem to be
   solved once, everywhere, and this cost stays as a measured, understood constant until then.
3. **Loop counters and temporaries, measured small.** `Fin.foldl`'s counter is a boxed `Nat`: 0.55 against 0.36 ns/element
   for a `USize` loop in the microbenchmark. The primals were rewritten to `for_all_fast` (rules for `forAllIn'`, `MProd`
   rules, `ad/for-all-fast` at 0e87ee0) and re-timed quiet at 11:51: no change within noise (det l5 6.3 → 5.5 µs, llsq
   gradient n64 m128 479 → 474, the rest identical). The loops' bodies are dominated by the pair-index reads, not by the
   counter. `for_all_fast` stays as the primals' loop for NumLean's sake, not as a speed-up. The kmeans `ofFn` temporary
   costs 12% over the fused loop.
4. **The tape form removes the fold closures: 8–31× on llsq, within 1.7× of C++** (`ad/tape-lane`, merged; smoke run, load
   2.9, re-run quiet owed: llsq n64 m128 482 → 15.3 µs against C++ 9.2; n16 m4 2.7 → 0.3; results bit-identical). Relation
   `HasRevFDerivTape K f τ fP fB` with the tape type an output and `fB : τ → Y → X` (no input: `comp`'s tape is `τ_g × τ_f`,
   the fold's `TapeStack τ_step n`), every core rule proved by `exact` of its closure rule, `TapeStack` with stacked-tensor
   storage, hand-written llsq and RK4 gradients, `tapebench`. On ode the closure form already pays one `rk4Step.revDeriv`
   per step and the tape form is 12% slower (five tensor copies per step): tape form for folds, closure form for one-call
   steps. Engine step (your go): emitter output mode `(fP, fB, τ)` from the live set, rule compiler with a `Type` output and
   `TapeStack` synthesis, `autodiff` emitting `foo.Tape`/`foo.revDerivPrimal`/`foo.revDerivPullback`; the emitter must prune
   dead tape slots and hoist loop constants (2× between the two measured tape variants). Regression check on the other
   evals (ca057b9, smoke, bit-identical results): kmeans 1.2×, gmm 2–5× (the closure `ofFn` pullback recomputes each
   component's forward pass, E15), lstm 1.3× copied / 1.5× by reference (the closure form pulls back through the layer loop
   twice, E16), lse neutral; the only losses are slab copies of tensor tapes for one-call steps (ode 0.95, lstm replaying
   the two passes 0.86). Rule for the emitter: scalars by copy in `R^[n]`, tensors by reference (`Vector`), an `ofFn` with a
   forward pass always taped. Independent of the form: accumulate cotangents in place instead of build-from-zero-and-add
   (E17, the dominant cost in kmeans, gmm, lstm).
What the numbers rule out: generic code (the primals are specialized to `Float64` down to `Buffer.ofUFn_loop`, no
dictionary calls, unboxed floats), `softmax` (2.5× with encoding apart; it read 73× with it), and the vector outputs of ode.
Profiling: `perf` needs `kernel.perf_event_paranoid ≤ 1` (it is 4), no valgrind; the IR and the microbenchmark stood in.

## 5. `sorry` count; rules

`NumLeanAD/AD/*`: **65 before → 0 after.** `ad/rules-linear` proved every forward and reverse rule and conversion incl.
`Fin.foldl` except the two reverse `proj_rule`s (8cd849c, 6396135, 39334f6); those two were false as stated (nothing
related `q`, `p₂` to `p₁`; with `q := fun _ _ => 0` the claimed pullback was `0`) and are proved since 9dd46af under
`Decomposition K p₁ p₂ q` (the three re-assembly laws, linearity of `p₁`, `p₂`, `q`, and `adj₁ : HasAdjoint K p₁
(fun a => q a 0)`, the orthogonality in adjoint form, needed because the laws alone admit `X = ℝ²`, `p₁ x = x.1`,
`p₂ x = x.2 − x.1`, `q a b = (a, a + b)`); `liftCont` builds the proof next to `hp₁` (`decompProof`), no emitted program
changed. New general helpers: `HasAdjoint.continuous/clm/sum`, `sum_inner'`, `pi_inner_apply'`, `Fin.foldl_add_eq_add_sum`.
NumLean rules (`NumLeanAD/NumLean/Rules/*`, 3 relations each), **all proved, zero `sorry`**: `dot` (generic index),
`getElem`, `matVecMul`, `vecMatMul`, `matMul`, `sumExp`, `logSumExp` (gradient `softmax`), `+ − neg •`, `axpy`,
`reshape`/`reindex`, `Tensor.ofFn` (pi form, `ofFnCLM`, `hasAdjoint_ofFn`), `Tensor.replicate` (sum of entries as
`dot (replicate 1)`), scalar `exp`/`log`/`sqrt`/`sin`/`cos`/`tanh`, `ite` on an index condition; `dite` proved but the
rule compiler cannot select it (E7). No rule for `maxEntry`/`min` (false at ties), by design.
Decided by you (10:30): the design spike `NumLeanADTests/Spike/Rev.lean` loses its restricted lift (it applied the reverse
`proj_rule` with a non-decomposition `q`, sound only while the rule was false; removal in progress on `ad/numlean-rules`);
`Prod.fst_zero`/`Prod.snd_zero` stay in the `data_synth_simp` tier (a zero component reduces to `0` and its binding goes).
The engine's `discharge` still closes an undischarged side condition with `sorryAx` (the agreed change to an error by
default was not done: no eval needed it).

## 6. Decisions you may want to reverse (full log: `ai/notes/overnight_decisions.md`, 111 lines, same on both branches)

Benchmarks at n ≤ 1024 (your word); `BENCH_TASKSET=0-7`; the bump in a separate worktree; goal 3 on a sub-branch merged back;
GradBench sums as `Fin.foldl` (forced by `Float64`); `kmeans`/`lse` centroids/vectors typed `R^[k+1]` for `maxEntry`; rules over
component classes, `letI := rclikeOfOps R` in statements; `assuming` syntax `assuming binders in term rewrite_by conv`;
gradients synthesized with `simp -zeta` after a `dsimp only` unfolding of the primal; `data_synth.debugMatch` kept;
hand-written inner gradients for particle/saddle as marked stand-ins; red CI on `ad/numlean-rules` (private NumLean over
SSH); `tools/manual` built in the read-only GradBench clone; a scratchpad venv for the eval harness's Python deps. Morning:
the stalled agent's `ofFn` rules and engine extension kept (90f6c4a), its `ode` gradient reverted (patch outside the tree),
the agent stopped when it restarted the same build; `ad/rules-linear` merged; the C++ timing script added.

## 7. NumLean gaps, most important first (`ai/notes/numlean_gaps.md` on `ad/numlean-rules`)

1. Two `AdjointSpace`/`HasAdjoint` classes (NumLeanAD's with data, NumLean's a Prop mixin): unify.
2. No Ops-tier sum: `∑` needs `AddCommMonoid R`, which `Float64` lacks → `Tensor.sum`/`Fin.sumOps` with Lawful lemmas.
3. `RealModelOps` as a bundle is invisible to rule matching; `rclikeOfRCOps` is `@[reducible]` (worked around in NumLeanAD by
   the instance-reducible `rclikeOfOps`; NumLean could carry that attribute itself).
4. No `FiniteDimensional ℝ (R^[n])`, no `fun_prop`/`fderiv` lemma for any tensor op; `continuous_getElem` only.
5. Missing kernels/functions: outer product (`dy ⊗ x`), transpose, elementwise `exp`, `Tensor.minEntry`/`Fin` max-min,
   `ROps.sign`, `ROps.lgamma`, `sigmoid`, `Tensor.ofArray`; `maxEntry` only on `R^[n+1]`; numeric literals in index tuples
   elaborate as `ℕ` (G7); `logSumExp`/`softmax` have no exact Lawful-tier unfolding lemmas.
6. No `DecidableEq` on a generic `R`; `LookupMap` has no ordering invariant for skeletons.
7. Run time (§4b): product-index encode/decode in `IndexType.instProd` runs in boxed `Nat` (4× per element in `ofFn` and
   `getElem`); `Fin.foldl`'s counter is a boxed `Nat` (1.5×); no `for_all_fast` derivative rule yet. The gaps note is one
   list with stable ids (G1–G18, G20; engine limits E1–E5) after the morning consolidation.

## 8. Next

**Done this morning: `proj_rule` (§5), the restriction step (§4b), the `autodiff` command (ode unblocked without `let`
under a binder: a function boundary turns the stages into top-level lets).** **Done (14:00): gmm, lstm, det, kmeans gradients through `autodiff` primitives, reference-checked; `ad/gradients` merged at
ffefe5e + fix 65af6b5.** **E14 landed in the hypotheses form (ba, ht on `ad/ba-ht`, 15:40): the generated theorems take `∀ rot : R^[3],
0 < rot.dot rot`-style hypotheses that are false as universal statements over `R^[3]`, so they are vacuous as propositions
about ℝ³ — honest only because the assumption is explicit, the program is exactly the smooth branch, the tool refuses
degenerate data, and `ai/notes/domain_restricted_ad.md` gives the pointwise design (`HasRevFDerivOn K D f f'`, rules
carrying `D`, `autodiff` emitting `foo.domain`); that design is the proper fix, your call when.** Also landed: E15 (the `ofFn`
rules store each component's `(value, pullback)` once; gmm d10 1.4× smoke), pending its interaction with ba (a fix agent
is on it). **First now: `let` under a binder in reverse mode remains
the general fix; the tape-form engine step (§4b.4)**. `autodiff` now seals its programs irreducible (E13 fixed) and takes
one to four named arguments (`fn_rule_of_uncurried₁…₄`); gmm's `logWishartPrior` ungrouped as the test. — it blocks `ode` (the RK4
stages inline into one another) and therefore gmm/lstm; also a proof-shape item. Done at 11:30 on `ad/numlean-rules`: E6 (root cause: in a file importing NumLean, `assuming bs in t rewrite_by cs`
parsed as `assuming bs in (t rewrite_by cs)` through NumLean's trailing `rewrite_by`, so the engine saw the let-bound
instance; the term now parses at `term:2`; one convention `rclikeOfOps R` everywhere; scalar-domain pullbacks of `exp`,
`log`, `sqrt`, `sin`, `cos`, `tanh`, `replicate` checked at Float64), E7 (a function slot under a `Prop` binder; `dite`
rules select and keep the `dite`, `h` reaches the branch), the two-slot cap of `fn` rules lifted (`congrSlots` up to
eight slots, dispatch by arity, nothing else bounded slots; `axpy` in all three arguments proved and checked, a
three-premise test rule applied; eight is a stated bound, an on-demand congruence would make it unbounded), the design
spike's unsound lift removed. Structure derivation merged (`derive_ad_structure S (scalar := R)`, `Vector3` and
`Particle (X)` end to end at Float64, L2 norm; limits E2's `Prop` part, E8). Then: a `for_all_fast` derivative rule (§4b.3; the `IndexType`
indexing cost is kept as is, your call); the engine's `SymM` caches across
runs (the discharger now runs in `SymM`, b626d88: `Discharger := Expr → SymM (Option Expr)`, default = assumption lookup,
then `Sym.simp` with the `@[data_synth_disch]` set stated on equalities with `NeZero` for numerals because `Sym` unfolds `≠`,
then the user's `(disch := tac)`; `norm_num` is out of the engine; but each synthesis is a fresh `SymM.run`, so `Sym`'s
pointer-keyed caches die with the run — reusing them across the simproc's invocations needs one `SymM` state kept alive
across runs, an engine design item) (needs `ofFn`
as a CLM with its adjoint); `det` unrolling per `ell`, `kmeans` `dir`, nested AD for particle/saddle; unify `AdjointSpace`;
make the engine's `sorryAx` discharge an error by default.
