# Overnight report, 2026-11-03/04

Machine: AMD Ryzen 9 9950X3D (16 cores / 32 threads, 91 GB RAM); timed runs pinned to CPUs 0-7 (one core complex, no
hyper-thread siblings). Work was delegated to subagents and reviewed; every number below was produced by a run named here.
Status at the last update: goal 1 done; goal 2 rules in progress on two branches; goal 3 primals done, gradients in progress.

## 1. Result per goal

- **Goal 1: done.** `plan/data-synth-fast-plan-phase-6` at `e6b47c8` (s8) plus report commits, pushed, build green, Phase 6
  `Status: met`. s5 (`## fast`, 19 min, quiet, n = 64…1024, 2048 dropped on your word), A/B (no regression), s6 (`llsq` family,
  `LLSQTest`, rows), s7 (SciLean side by side), s8 (README rewritten, record in five lines).
- **Toolchain: done.** `ad/numlean-rules` (worktree `~/Documents/NumLeanAD-rules`) on Lean + Mathlib v4.35.0 (`b927626`) with
  NumLean v4.35.0 (`da09582`); the engine compiled unchanged, no pin changed; Mathlib from the local cache, 5.5 min.
- **Goal 2: the crux answered positively; rules in progress.** `Tensor.dot` end to end at `Float64` (`08390e3`, see §3), three
  proved rules, zero `sorry`. Fan-out running: eval-driven rules on `ad/numlean-rules` (`getElem`, `ofFn`, scalar `ROps.*`,
  `ite`, then the gradients of hello, llsq, lse, ode, kmeans, det, gmm, lstm) and `matVecMul`/`vecMatMul`/`matMul`/`sumExp`/
  `logSumExp` on `ad/rules-linear`. `ad/rules-linear` landed (a3da3e7, e1914dc, 75 min): `matVecMul`, `vecMatMul`, `matMul`, `Tensor.sumExp`,
  `Tensor.logSumExp` (gradient `softmax`), all proved, zero `sorry`, each with pinned engine output and a Float64
  finite-difference check (≤ 1e-6; `logSumExp` gradient = `softmax` to 1e-12); `FiniteDimensional` of `R^[n]` proved via
  `linearEquivFun`; witnesses use `vecMatMul`/`matVecMul` kernels, with `ofFn` where NumLean has no outer product or transpose.
  The same agent then proved the ported rules (§5) and added tensor arithmetic (`+ − neg` by the generic rules,
  `•` by a Tensor-specific conj-free rule), `Axpy.axpy` (two-slot: the engine rejects 3-argument rules) and `reshape`/`reindex`
  (59d8c97), `AGENTS.md` (file map) and a README section (c4af0e7); engine limits logged: 3-argument rules, a rule output cannot
  use a `Prop` argument (`reshape`'s size proof), a constant scalar fails `NormedAddCommGroup R` synthesis inside the engine. Eval loop (6c688e8, 49ba79e): hello and llsq gradients synthesized and reference-checked at Float64; proved `getElem`
  rules and an `ops_simp` set (`star x = x` is a law, so spec theorems go through `hasRevFDeriv_from_hasRevFDeriv`); engine
  fixes: lambda arguments are holes, `assuming` runs the conv with the assumptions as let-bound instances, a throwing
  discharger counts as failing. Blockers found and being addressed: scalar rules at generic `R` compile to kind `other`
  (`ToReal R` hidden inside the reducible `rclikeOfRCOps`; fix: an `instance_reducible` wrapper in NumLeanAD), `Tensor.ofFn`
  rules (Tensor classes only in the conclusion's codomain; engine `compileHead` extension), `let` under a binder in reverse
  mode (ode), `min`/`maxEntry` have no honest global rule (kmeans `dir`).
- **Goal 3: primals done, tool done, gradients pending.** All twelve evals' primals, generic over `R`, in the engine's surface
  (`gradbench/primals`, merged into `ad/numlean-rules` at `25aa479`); 36/36 reference values from GradBench's C++
  `tools/manual` match at 1e-4 at `Float64`; the tool `numlean` (`lean_exe gradbench`) passes GradBench's own evals for every
  primal through `scripts/gradbench_run.py` (no Docker); `gradbench-time` gives compiled primal timings on the quiet machine.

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

Yes. Rules are Mathlib-typed theorems at a generic lawful `R`: `letI := rclikeOfRCOps R` inside the statement, over the
component classes `[ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R] [TensorRingOps Rs R]
[LawfulTensorRingOps Rs R]` (the bundled `RealModelOps` is invisible to the pattern compiler: only its projections occur). The
program is a `def` over `[RealModelOps R Rs]` alone whose body is produced by `assuming [ToReal R] [LawfulRealModelOps R]
(_ : RCLike R := rclikeOfRCOps R) in <term> rewrite_by simp only [revFDeriv_simproc]` (`NumLeanAD/Tactic/Assuming.lean`):
after the rewrite it re-synthesizes every instance subterm that depends on an assumption without the assumptions (defeq at
instance transparency) and fails naming the first survivor. On `dot` the one offender was the `Star R` argument of
`Tensor.instSMul` derived from `rclikeOfRCOps`; `#print pullbackDot` is `fun … [RealModelOps R Rs] … => dr • y`, checked by
`rfl`; at `Float64` it equals the exact gradient and matches central finite differences (`DotTest.lean`), and
`gradDot_spec : HasRevFDeriv R (fun x => x.dot y) …` closes by `data_synth`. Engine changes needed: Prop-class hypotheses as
pattern variables and instance copies never through a `@[reducible]` head (`Rule.lean`), class-typed side conditions by
`synthInstance` (`Fwd.lean`), `instantiateMVars` on the simproc input (`Simproc.lean`).

## 4. Evals (details and timings in `benchmarks/GRADBENCH.md` on `ad/numlean-rules`)

| eval | primal | value checked | gradient | checked | timing (primal, quiet, µs) |
|---|---|---|---|---|---|
| hello | yes | yes | synthesized (`x + x`) | yes, 2 inputs | 0.1 (gradient 0.1) |
| llsq | yes (Horner fold) | yes, 12 inputs | synthesized (`getElem` rule, two taped folds, 44 bindings, 17 ms) | yes, 12 inputs | 0.3–8.8 (gradient 6–2136: ratio 20→243, one-hot per read) |
| lse | yes (`maxEntry` shift) | yes | `logSumExp` rule proved; wiring in progress | | 0.1–0.7 |
| ode | yes (RK4 fold) | yes | in progress | | 0.6–3.5 |
| det | yes (recursive minors) | yes | needs unrolling per `ell` | | 0.2–6.5 |
| kmeans | yes (cost) | yes | `dir` needs J/H, min at ties | | 0.2–0.6 |
| gmm | yes | yes | pending | | 2.5–15 |
| lstm | yes | yes | pending | | 3.5–40 |
| ba | yes | yes (ba1, 95,529 values) | later | | 10,300 |
| ht | yes (simple, complicated) | yes | later | | 570 |
| particle | yes (hand-written inner gradient, marked) | yes | nested AD | | 5,500 |
| saddle | yes (hand-written inner gradient, marked) | yes | nested AD | | 1,090 |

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
NumLean rules (all proved, zero `sorry`, 3 relations each): `dot`, `getElem` (`x[i]`), `matVecMul`, `vecMatMul`, `matMul`,
`sumExp`, `logSumExp` (gradient `softmax`), `+ − neg •` on tensors, `axpy`, `reshape`; scalar `ROps.*` and `Tensor.ofFn` in
progress. No honest global rule exists for
`maxEntry`/`min` (false at ties); none added.

## 6. Decisions you may want to reverse (full log: `ai/notes/overnight_decisions.md`)

Benchmarks at n ≤ 1024 (your word); `BENCH_TASKSET=0-7`; the bump in a separate worktree; goal 3 on a sub-branch merged back;
GradBench sums as `Fin.foldl` (forced by `Float64`); `kmeans`/`lse` centroids/vectors typed `R^[k+1]` for `maxEntry`; rules over
component classes, `letI := rclikeOfRCOps R` in statements; `assuming` syntax `assuming binders in term rewrite_by conv`;
`data_synth.debugMatch` diagnostics kept in the engine (timed in the fan-out's step 0); hand-written inner gradients for
particle/saddle as marked stand-ins; red CI on `ad/numlean-rules` (private NumLean over SSH); `tools/manual` built in the
read-only GradBench clone; a scratchpad venv for the eval harness's Python deps.

## 7. NumLean gaps, most important first (`ai/notes/numlean_gaps.md` on `ad/numlean-rules`)

1. Two `AdjointSpace`/`HasAdjoint` classes (NumLeanAD's with data, NumLean's a Prop mixin): unify.
2. No Ops-tier sum: `∑` needs `AddCommMonoid R`, which `Float64` lacks → `Tensor.sum`/`Fin.sumOps` with Lawful lemmas.
3. `RealModelOps` as a bundle is invisible to rule matching; `rclikeOfRCOps` is `@[reducible]` and gets unfolded by Sym.
4. No `FiniteDimensional ℝ (R^[n])`, no `fun_prop`/`fderiv` lemma for any tensor op; `continuous_getElem` only.
5. Missing kernels/functions: outer product (`dy ⊗ x`), `Tensor.minEntry`/`Fin` max-min, `ROps.sign`, `ROps.lgamma`,
   `sigmoid`, `Tensor.ofArray`; `maxEntry` only on `R^[n+1]`; numeric literals in index tuples elaborate as `ℕ` (G7).
6. No `DecidableEq` on a generic `R`; `LookupMap` has no ordering invariant for skeletons.

## 8. Next

**First: the reverse `proj_rule` is false (§5)** — fix the statement with the decomposition hypothesis and make `liftCont`
prove it, as part of your proof-shape review. Then: Finish the eval gradients in GradBench order and record elaboration time, output size and run time per eval; merge
`ad/rules-linear`; the proof-shape review (your item) with the `llsq` cubic finding as its first case; unify `AdjointSpace`;
decide `precompileModules`-free timing vs `#eval`; `kmeans` `dir` and nested AD for particle/saddle; prove the 65 ported rules.
