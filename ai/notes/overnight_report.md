# Overnight report, 2026-11-03/04

Machine: AMD Ryzen 9 9950X3D (16 cores / 32 threads, 91 GB RAM); timed runs pinned to CPUs 0-7 (one core complex, no
hyper-thread siblings). Work was delegated to subagents and reviewed; every number below was produced by a run named here.
Status at the last update (08:30): goal 1 done; goal 2 crux answered, rules proved, `ad/rules-linear` merged; goal 3 primals
done, three gradients done, a NumLean-vs-C++ timing comparison started. **What went wrong:** the eval agent's last round
ended at 21:15 waiting on a `lake build` whose `OdeTest` (the Float64 check of the synthesized `ode` gradient) was still
running at 08:05; the machine was idle for 11 hours. Its uncommitted work was sorted in the morning (§6).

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
| ode | yes (RK4 fold) | yes, 4 | synthesized, 4 stages inlined (no `let` under the fold's binder) | **no: check ran 10.9 h, stopped**; not in tree | 155 ms simp, 213 bindings |
| det | yes (recursive minors) | yes | needs unrolling per `ell` | | |
| kmeans | yes (cost) | yes | `dir` needs J/H, `min` at ties | | |
| gmm, lstm | yes | yes | not started (blocked behind ode's `let` limit) | | |
| ba, ht | yes | yes (ba1: 95,529 values) | later | | |
| particle, saddle | yes (hand-written inner gradient, marked) | yes | nested AD | | |

### 4b. NumLean against hand-written C++ (`tools/manual`), same inputs, CPU 3, 50 runs, quiet (08:11)

Preliminary: the NumLean column still includes encoding the result to JSON (the C++ tool times `compute` only); the driver
is being changed to time the computation alone and this table is re-run afterwards. Scalar-output rows are unaffected.

| eval, function | input | NumLean µs | C++ µs | ratio |
|---|---|---:|---:|---:|
| llsq primal | n64 m128 | 8.8 | 4.6 | 1.9 |
| llsq gradient | n16 m4 → n64 m128 | 6.0 → 2200 | 0.1 → 9.2 | 60 → 240 |
| lse primal | n128 | 0.9 | 0.6 | 1.5 |
| lse gradient (`softmax`) | n128 | 29.3 | 0.4 | 73 |
| ode primal (vector output) | n16 s10 | 5.2 | 0.4 | 13 |
| det primal | ell 5 | 6.4 | 0.5 | 13 |
| kmeans cost | k3 n16 d4 | 1.1 | 0.1 | 11 |
| gmm objective | d10 | 15.8 | 2.6 | 6 |
| lstm objective | l4 c16 | 41.3 | 13.1 | 3.2 |
| ba objective (vector output) | ba1 | 10,745 | 614 | 17.5 |
| ht objective (vector output) | simple | 666 | 60 | 11 |

Reading: det, kmeans, gmm, lstm (scalar outputs) are NumLean's own cost, 3–13×: the first places to look. The llsq gradient
is the AD side: `comp` takes the `HasRevFDeriv` form of `getElem`, so each `x[j]` read pulls back as a one-hot vector add
(`O(m)` per read) instead of the one-entry update rule. The lse gradient is one `softmax` kernel: if it stays high without
encoding, the kernel is slow. Profiling needs `kernel.perf_event_paranoid ≤ 1` (it is 4; no valgrind on the machine).
What the generated C says (`.lake/build/ir/NumLeanADGradBench/Json.c`, the `prepare` specializations): the primals are
specialized to `Float64` down to `Buffer.ofUFn_loop` (no dictionary calls, floats unboxed, buffers exclusive), so the cost is
not generic code. Inside every `Tensor.ofFn` loop over a product index the index decode and encode run in `Nat`:
`lean_usize_to_nat`, `lean_nat_div`/`lean_nat_mod` (row/column of the flat counter), `lean_nat_mul`/`lean_nat_add` (the
re-encode), a non-inlined `Fin.succ` call, then `lean_unbox` back to `size_t` for the load: 7–9 boxed-`Nat` operations per
element against two integer operations in C. Whole file: 167 `lean_nat_mul`, 147 `lean_nat_add`, 57 `lean_nat_mod`,
24 `lean_nat_div`, 72 `lean_usize_to_nat`. Second cost: temporaries. `kmeans` builds a `R^[d]` by `ofFn` per (point,
centroid) pair and then `dot`s it (an allocation per distance; C++ loops), `det` materialises each minor by `ofFn` (C++
uses an index list). These are hypotheses from the IR; a microbenchmark of `Tensor.ofFn` on `R^[n, m]` against `R^[n·m]`
and a raw `Float` loop, or a `perf` profile, decides.

## 5. `sorry` count; rules

`NumLeanAD/AD/*`: **65 before (20 forward, 45 reverse) → 2 after** (`ad/rules-linear` 8cd849c, 6396135, 39334f6; 25 min; no
statement changed, every engine pin unchanged). Proved: every forward rule and conversion incl. `Fin.foldl`; every reverse rule
and conversion incl. `Fin.foldl`, except the two reverse `proj_rule`s. **Those two are false as stated**: nothing relates `q`, `p₂`
to `p₁` (the `Decomposition p₁ p₂ q` hypothesis is commented out), so with `q := fun _ _ => 0` the claimed pullback is `0`
while the adjoint of `dg ∘ p₁` is `p₁† ∘ dg'`. They need `∀ x, q (p₁ x) (p₂ x) = x` with `p₁, p₂` the orthogonal projections,
and the engine's `liftCont` would then have to supply that proof as it supplies `hp₁`. The engine's reverse `let` machinery
uses this rule at every lifted level, so every reverse proof it builds rests on a false lemma; the kernel accepts them only
because the lemma is `sorry`. Left untouched on purpose: it is the reverse proof shape, which you review yourself
(`OVERNIGHT.md`); marked `-- FALSE/INCOMPLETE` in the file. New general helpers: `HasAdjoint.continuous/clm/sum`,
`sum_inner'`, `pi_inner_apply'`, `Fin.foldl_add_eq_add_sum` (`NumLeanAD/Mathlib/...`).
NumLean rules (`NumLeanAD/NumLean/Rules/*`, 3 relations each), all proved: `dot`, `getElem` (`x[i]`), `matVecMul`,
`vecMatMul`, `matMul`, `sumExp`, `logSumExp` (gradient `softmax`), `+ − neg •` on tensors, `axpy`, `reshape`/`reindex`,
scalar `exp`/`log`/`sqrt`. **`sorry` (3, one rule): `Tensor.ofFn` forward, reverse, reverse-update** (`Rules/OfFn.lean`).
The engine's `discharge` still closes an undischarged side condition with `sorryAx` (the agreed change to an error by
default was not done: no eval needed it and it touches the proof side).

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
7. Run time (§4b): the scalar-output primals are 3–13× the hand-written C++. From the IR: product-index decode/encode in
   `Tensor.ofFn`/`getElem` is `Nat` arithmetic per element (`IndexType` `fromFin`/`toFin` not specialised to `USize`),
   `Fin.succ` not inlined; and `ofFn` temporaries where C++ loops.

## 8. Next

**First: the reverse `proj_rule` is false (§5)** — fix the statement with the decomposition hypothesis and make `liftCont`
prove it, as part of your proof-shape review. **Second: `let` under a binder in reverse mode** — it blocks `ode` (the RK4
stages inline into one another) and therefore gmm/lstm; also a proof-shape item. Then: make `comp` prefer the
`HasRevFDerivUpdate` form of `simple` rules (the llsq 240×); re-run the C++ comparison with computation-only timing and
profile det/kmeans/ba at the NumLean level (`perf` once `perf_event_paranoid` allows); prove the `ofFn` rules (needs `ofFn`
as a CLM with its adjoint); `det` unrolling per `ell`, `kmeans` `dir`, nested AD for particle/saddle; unify `AdjointSpace`;
make the engine's `sorryAx` discharge an error by default.
