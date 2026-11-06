# NumLeanAD

A fast `data_synth` tactic for SciLean's `HasFwdFDeriv` / `HasRevFDeriv`, built on `Lean.Meta.Sym` (Lean 4.34.1). The
tactic synthesizes the derivative data of a function body with maintained sharing and a linearly growing context and
leaves the single kernel check to the consumer. Build (Mathlib is prebuilt and must never be compiled locally):

```bash
lake exe cache get
lake build NumLeanAD NumLeanADTests
```

## What is supported

**Relations.** `data_synth` proves `HasFwdFDeriv K f f'`, `HasRevFDeriv K f f'` and `HasRevFDerivUpdate K f f'`
(`NumLeanAD/Meta/Tactic/DataSynth/Elab.lean`: a forward goal goes to `synthFwd`, the two reverse ones to `synthRev`, a goal of
any other relation is an error that names it). If `f'` is a metavariable it is synthesized, else it must be definitionally
equal to the synthesized one; this `isDefEq` and the declaration's kernel check are the only checks (`set_option
data_synth.check true` also runs `Meta.check` on the proof). The simproc form (`Simproc.lean`): `fwdFDeriv_simproc` and
`revFDeriv_simproc` rewrite `fwdFDeriv K f` and `revFDeriv K f` to the engine's `f'` with the proof of
`fwdFDeriv_from_hasFwdFDeriv` / `revFDeriv_from_hasRevFDeriv`, `simp`'s discharger proving the side conditions; an engine
failure is logged with its message (the rule and the premise) and the term is left alone. `simp` zeta-reduces by default,
so the function's `let`s are gone before the simproc sees them; `simp -zeta only […]` keeps them.

```lean
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => let y := x * x; y + Real.sin x) f' := ⟨_, by data_synth⟩
```

```lean
example : fwdFDeriv ℝ (fun x : ℝ => x * x + Real.sin x) =
    fun x dx => (x * x + Real.sin x, x * dx + x * dx + dx * Real.cos x) := by
  simp only [fwdFDeriv_simproc]
```

**Operations with a rule** (the `@[data_synth]` theorems of `NumLeanAD/AD/HasFwdFDeriv.lean` and `HasRevFDeriv.lean`,
statements ported from SciLean, one set per relation, 22 forward and 44 reverse): the structural rules `id`, `const`,
`comp`, `let`, `pi` (`fun x (i : Fin n) => …`) and `proj`; `Prod.mk`, `Prod.fst`, `Prod.snd`; `+`, `-`, `*`, `/`
(`x / y`, and in forward mode also `x / c` with `c` constant, `HDiv.hDiv.arg_a0`), unary `-`, `•`; `Real.exp`, `Real.sin`,
`Real.cos`; `Finset.sum` over `Fin n` (`∑ i, f x i`) and `Fin.foldl n (f x) (init x)`; in reverse mode the conversions
`HasRevFDeriv.toHasRevFDerivUpdate` / `HasRevFDerivUpdate.toHasRevFDeriv`. Hence first-order bodies over `ℝ` and
products of it: tuples and projections, outer variables (`fun x => c * x`), `let`s at the top of the body (a `let`
telescope ending in the body; the output keeps them), premises under binders in all three relations (the pi rule on a
lambda body, the sum rule's `∀ i, R K (f · i) (f' i)`, a fold's premise over the packed domain `X × A`), local
hypotheses (`hf : R K f f'`, quantified ones `∀ i, R K (g · i) (g' i)`, and a `HasRevFDeriv` hypothesis used inside an
accumulating synthesis through `comp`; hypotheses of unrelated relations are ignored; `LocalHypTest`), a discharger
for side conditions (`data_synth (disch := fun_prop)`, run on each side condition in the engine's context), and a
function that is a `let` telescope ending in a lambda (`let c : ℝ := 42; fun x => c * x`: the leading `let`s are
instantiated at the entry of both engines and of the simprocs).

**Output.** Every binding goes through one smart constructor: atoms are never bound, tuples are split into components
(`(a, b).1` costs nothing), closures are replayed where applied, computations are bound once, and bindings nothing
reaches are dropped. The propositional tier (`@[data_synth_simp]`, `Tactic/DataSynth/Simp.lean`: fourteen zero and
identity equations, `zero_add` … `div_one`) rewrites each value once on emit, so a constant leaves no `* 0` and no
`0 +`; a binding that becomes `0` disappears with everything only it reached; the set is extended by `attribute
[local data_synth_simp] Real.sin_zero` or `@[data_synth_simp] theorem …`, globally or in a section
(`SimpFixturesTest`). Forward: about `2n` bindings for `n` source `let`s. Reverse: every node is synthesized in
`HasRevFDerivUpdate` (whose `comp` rule composes with itself; a `HasRevFDeriv` goal gets the conversion at the root), a
node's output is `(y, D)` with the pullback `D` a closure, the top-level `let`s form the Update `let_rule` chain, each
level over the variables the rest of the program uses (the continuation lifted by the `proj_rule`, no context tuple
built), and the pullback chain is forced once under the cotangent binder: `fun x => <primal lets>; (y, fun dy =>
<cotangent lets>)`, about `3n` bindings, a variable used more than once accumulated (`dx := dx + v`), with the exact
outputs pinned in `RevFixturesTest` (canonical case `fun x => let y := Real.exp x; y * y`). A failed synthesis
reports, for the subterm no rule applies to, each rule of its head that was tried, its premise and the subterm it
failed on (`no rule for Real.sqrt`), or that the body does not match; for a local function without a hypothesis, that
there is none (`ElabTest`).

**Not supported** (the pinned errors are in `ElabTest`, `FwdTest`, the header of `PortedTest`): `^` (no `HPow` rule),
`match`, `Real.log`, `Real.sqrt` and every other function without a rule, a `let` of a non-vector type in the body
(`let _ : Nat := 42; x`, no `let_skip_rule`), inputs of a function type (`fun x : Fin n → ℝ => …`: no rule takes `x i`
apart), a `let` under a binder in reverse mode (inside a sum's or a fold's body: `unsupported`; `Rev.lean` takes
top-level `let`s only), and tuple-valued sums in the tape of a product-domain input (`(0, dz) + (ds, 0)`: no
`Prod.mk_add_mk` in the tier). The tier is off inside a materialized lambda, so the `0 + dy` of a fold's first
accumulator update stays (`RevFixturesTest`, case 12). The reverse proof nests one opaque binder per `let` level and
the kernel's recursion limit is `maxRecDepth` (default 512): a program of about a thousand `let`s needs `set_option
maxRecDepth 4096`.

## Example: GradBench `llsq`

`Tests/NumLeanADTests/DataSynth/LLSQTest.lean` differentiates GradBench's least-squares objective: `llsq₄ : ℝ × ℝ × ℝ × ℝ →
ℝ`, `∑ i : Fin 1024` of `½ (sign tᵢ − (x₀ + x₁ tᵢ + x₂ tᵢ² + x₃ tᵢ³))²` with the square written `d * d` (no `^`),
`HasFwdFDeriv` and `HasRevFDeriv` both synthesized by `data_synth` and pinned to their exact outputs, and the simproc
form. The timed rows are `## example llsq` of `Benchmarks/RESULTS.md`, m = 4 … 128, against SciLean's `data_synth` on
the same function (`Benchmarks/scilean/LLSQ.lean`): forward 24 → 1,790 ms at m = 4 → 128 (net exponent 1.40; statement
check 1,032 ms at 128), reverse 37 → 49,722 ms, of which the normalizer 24,207 ms (exponent 2.93): near-cubic in m on the
nested-product input, the tuple-valued cotangent accumulation `(0, dz) + (ds, 0)`, a finding for the proof-shape review
and an argument for tensor-typed inputs.

## Benchmarks and scripts

`Benchmarks/RESULTS.md` has one `## <name>` section per synthesizer or probe; a run replaces the sections it produced
and keeps the others (`Benchmarks/scripts/merge_results.sh <sections-file>`). The driver (`Benchmarks/Run.lean`, registry
`Tests/NumLeanADTests/Bench/Synthesizers.lean`) runs thirteen forward families (`Tests/NumLeanADTests/Bench/Generators.lean`: `let
chain`, `left product`, `balanced product`, `diamond`, `repeated squaring`, `wide projections`, `composition chain`, the
constant variants `let chain const`, `diamond const`, `repeated squaring const`, `balanced product const`, `zero chain`,
and `sum chain`, `fun x : ℝ => ∑ i : Fin 4, vₙ`) and five reverse ones (`let chain`, `diamond`, `repeated squaring`,
`composition chain`, `sum chain`). The `ms` columns are the timed region, the synthesizer call, `mkApp pre f'` and the
kernel check of the theorem, median of `BENCH_REPS`; `statement check` (the kernel check of `pre f'` alone),
`synthesis` and `normalization` (the emitter's share of it) are measured outside it; `gate` names the quantity the
`exponent` (64→512), `exponent 512→max` and `ms/binding` are fitted on: `net`, the time minus the statement check, or
`synthesis` for left product and wide projections, whose statement is a product of depth n. The harness runs with
`maxRecDepth` 4096 and counts the output's trivial bindings (value zero or an atom), which must be none.

```bash
Benchmarks/scripts/bench.sh                        # builds, runs `fast` (both modes, all families, n = 64…512), updates `## fast`
BENCH_SYNTH="naive" BENCH_SIZES="8 16" BENCH_FAMILIES="let chain,diamond" BENCH_MODES=forward Benchmarks/scripts/bench.sh
BENCH_DRY=1 BENCH_SIZES="8 16 32" BENCH_DEEP_MAX=16 BENCH_REPS=1 BENCH_SECTION=probe Benchmarks/scripts/bench.sh
```

- `Benchmarks/scripts/bench.sh`: `BENCH_SYNTH` (`fast`, `fast-raw`, `naive`, the spikes; default `fast`), `BENCH_SIZES` (default
  the synthesizer's `defaultSizes`, `fast`: 64 128 256 512), `BENCH_FAMILIES` (comma-separated), `BENCH_MODES`
  (`forward`, `reverse`, default both), `BENCH_HEARTBEATS` (thousands, default 2000000; over it is a `timeout`),
  `BENCH_REPS` (default 3), `BENCH_DEEP_MAX` (default 512: above it the two deep-product families are synthesis-only, `–`
  in `ms`), `BENCH_SECTION` (the section of a one-synthesizer run), `BENCH_TASKSET` (CPU list for `taskset -c`),
  `BENCH_DRY=1` (print, leave `RESULTS.md` alone). The section header records the load average at the start and the end,
  the governor, the pinning, `BENCH_DEEP_MAX` and a `BENCH_REPS` other than 3.
- `Benchmarks/scripts/ab.sh`: A/B of the checkout against a reference commit, interleaved per family, into `## ab-phase4`
  (reference rows, current rows, `### ratio`, current / reference on the gate quantity and the synthesis). `AB_REF`
  (default `30ce847`, Phase 4), `AB_DIR` (the `git archive` export and its build, `.lake/packages` symlinked), `AB_SIZES`
  (default `64 128 256 512`), `AB_WAIT` / `AB_MAX_LOAD` (wait up to 1800 s for the load to fall under 1.5, else abort),
  `BENCH_TASKSET` (default `0-11`), `AB_DRY=1`.
- `Benchmarks/scripts/example_llsq.sh`: runs the driver dry with `BENCH_SECTION="example llsq"` and `scilean_llsq.sh`, composes the
  `## example llsq` section (both toolchains, loads, pinning, formula, source, `### NumLeanAD` and `### SciLean` tables,
  one comparison line) and merges it. `Benchmarks/scripts/scilean_llsq.sh`: runs `Benchmarks/scilean/LLSQ.lean` against the
  read-only SciLean checkout with `lake +leanprover/lean4:v4.28.0-rc1 -d "$SCILEAN_DIR" env lean`, checking `git status
  --porcelain` before and after. Variables: `SCILEAN_DIR`, `BENCH_TASKSET`, `LLSQ_SIZES` (default `4 8 16 32 64 128`),
  `LLSQ_HEARTBEATS` (thousands), `LLSQ_REPS` (default 3), `EX_DRY=1`.
- `Benchmarks/Profile.lean` (`lake env lean Benchmarks/Profile.lean`): splits one cell into the synthesis (with the
  engine's counters and the sizes of `f'` and the proof), the kernel check of the proof and the statement check, in ms
  and heartbeats, with the exponents between the last two sizes. `PROF_MODE` (default `reverse`), `PROF_FAMILIES`,
  `PROF_SIZES` (default `512 1024`), `PROF_REPS` (default 3), `PROF_WARN_SORRY` (`0` turns `warn.sorry` off, so `addDecl`'s
  scan for a `sorry` is excluded), `BENCH_HEARTBEATS`.
- `Benchmarks/RevProf.lean`: kernel-only decomposition of the reverse proof, per part a variant that replaces it by
  `sorryOf` and the cost attributed to it. `REV_FAMS`, `REV_SIZES` (default `128 256 512`),
  `REV_VARIANTS` (`;`-separated skip lists), `REV_REPS` (default 3), `BENCH_HEARTBEATS`.

## Measured scaling

`## fast` in `Benchmarks/RESULTS.md`: one run of `Benchmarks/scripts/bench.sh`, both modes, the thirteen forward and five reverse
families, n = 64…1024, median of three, 2026-11-03, 16:57–17:16, on a quiet AMD Ryzen 9 9950X3D (16 cores / 32
threads, 91 GB RAM), pinned to CPUs 0-7 (one core complex with the 96 MB V-cache, no hyper-thread siblings), governor
performance, load 0.16 at the start and 1.08 at the end (the run's own core is about 1.0), nothing else running. It is
the verdict of every gate of the plan note (rule 8), and all are met. Forward (exponent 64→512 ≤ 1.2 and ≤ 1 ms per
source binding at n = 512 on `net`, wide projections ≤ 1.5 on `synthesis`): every row, 0.33–1.12 and 0.06–0.93 ms, with
normalization on and its cost linear; the constant families (no trivial binding, asserted by `FwdTest`) 0.89–0.98 and
0.15–0.39 ms. Reverse (provisional budget: exponent ≤ 2.0, ≤ 40 ms per source binding on `net`): let chain, diamond,
repeated squaring and composition chain 1.44–1.73 and 3.5–10.1 ms; `sum chain` 0.94 / 0.61 ms forward (2050 bindings = 2n
+ 2) and 1.02 / 1.53 ms reverse (4100 = 4n + 4). The budgets were set on the owner's laptop, which this CPU beats by
about 3× on these cells: exponents carry over between machines, ms per binding does not. The kernel check dominates
the reverse rows (`net` 4.8–5.2 s at n = 512 and 17.5–19.2 s at 1024 on the three let families, exponent 512→1024
1.86–1.98: the proof shape under the owner's deferred review; the forward rows and the reverse sum chain stay linear).
Per row (`ms/binding at 512` is the gate quantity divided by 512; `normalization` is the emitter time at 512; output
bindings are counted at 1024; the `isDefEq` fallbacks and instance syntheses are constants from the simp lemmas'
instance arguments on the families with constants and none elsewhere, independent of n):

| mode | benchmark | gate | exponent 64→512 | exponent 512→1024 | ms/binding at 512 | normalization at 512 (ms) | output bindings at 1024 | fallbacks / syntheses |
|---|---|---|---:|---:|---:|---:|---:|---:|
| forward | let chain | net | 0.94 | 1.03 | 0.29 | 2.9 | 2048 | 0 / 0 |
| forward | left product | synthesis | 0.91 | 0.96 | 0.24 | 15.0 | 10 | 0 / 0 |
| forward | balanced product | net | 0.33 | 0.51 | 0.06 | 1.3 | 10 | 0 / 0 |
| forward | diamond | net | 0.93 | 1.00 | 0.28 | 2.9 | 2048 | 0 / 0 |
| forward | repeated squaring | net | 0.95 | 1.02 | 0.27 | 2.5 | 2048 | 0 / 0 |
| forward | wide projections | synthesis | 1.12 | 1.68 | 0.93 | 53.4 | 6138 | 0 / 0 |
| forward | composition chain | net | 0.90 | 1.00 | 0.19 | 2.3 | 2048 | 0 / 0 |
| forward | let chain const | net | 0.90 | 1.00 | 0.32 | 5.4 | 1878 | 6 / 2 |
| forward | diamond const | net | 0.89 | 0.99 | 0.32 | 5.6 | 1878 | 6 / 2 |
| forward | repeated squaring const | net | 0.92 | 1.00 | 0.31 | 4.8 | 2048 | 4 / 2 |
| forward | balanced product const | net | 0.55 | 0.46 | 0.15 | 4.5 | 13 | 6 / 2 |
| forward | zero chain | net | 0.98 | 1.19 | 0.39 | 6.2 | 0 | 6 / 2 |
| forward | sum chain | net | 0.94 | 1.05 | 0.61 | 66.8 | 2050 | 4 / 2 |
| reverse | let chain | net | 1.44 | 1.86 | 9.44 | 441.4 | 3072 | 2 / 14 |
| reverse | diamond | net | 1.44 | 1.88 | 10.02 | 447.7 | 3072 | 2 / 14 |
| reverse | repeated squaring | net | 1.46 | 1.89 | 10.11 | 631.5 | 4096 | 2 / 11 |
| reverse | composition chain | net | 1.73 | 1.98 | 3.51 | 53.5 | 2048 | 2 / 1 |
| reverse | sum chain | net | 1.02 | 1.22 | 1.53 | 342.3 | 4100 | 0 / 0 |

The full time of the two deep-product rows is the kernel's check of the statement's nested-`Prod` instances, which the
proof repeats; it is reported in `statement check` and not charged to the synthesizer. `zero chain` collapses to
`(0, 0)`.

**A/B against Phase 4** (`## ab-phase4`, `Benchmarks/scripts/ab.sh`: reverse let chain, diamond, repeated squaring and forward wide
projections, n = 64…512, current / reference on the gate quantity). The A/B of 2026-10-16 found no regression, ratios
1.00–1.08 at n = 512. The A/B of 2026-11-03 (reference `30ce847` = Phase 4 against `938172a`, CPUs 0-7, load 1.42 → 1.02):
at n = 512 the current tree is 0.72 / 0.72 / 0.80 of the reference on `net` for reverse let chain, diamond and repeated
squaring (the s4 `hp₁` proof removed the kernel's sorry scan, which the reference still pays) and 1.03–1.07 on synthesis;
forward wide projections 1.07 on synthesis. No regression.

**Profile** (`## profile`, `Benchmarks/Profile.lean`, the Phase 6 record of the plan note): on the reverse let families
the kernel check of the proof dominates, 81–82 % of the cell at n = 512 and 91 % at 1024, with heartbeat exponent
512→1024 1.84–1.88, while the proof's `Expr` objects and the synthesis are linear (exponents 0.7–1.1 in ms, 1.00 in
nodes, visits and bindings); inside the kernel the time is `infer_let` rebuilding the let telescopes' types under each
opaque continuation binder, no `isDefEq`. The `hp₁` of every lifted level is a proof term (s4 of Phase 6), so the
proof of a program without other side conditions has no `sorry` and `addDecl`'s scan for one (26–29 % of the kernel
column when it ran) does not run. The forward let chain is 58–60 % synthesis with a linear kernel check (exponent
0.98); on wide projections the statement's `Prod` instance tower is the whole cost (synthesis under 1 %).

**SciLean** (`## example llsq`, SciLean 95f8119a, Lean 4.28.0-rc1): at m = 32, its largest completed size, NumLeanAD / SciLean
is 0.01 forward (160 vs 17,304 ms) and 0.06 reverse (1,065 vs 19,011 ms); it times out at m = 64 in both modes, and at 128 the
definition `llsq_128` fails to elaborate at the default 200,000 heartbeats. Binding counts (1152 / 1797 vs 514 / 419) are
skewed (ours at m = 128, theirs at 32); its exponent 16→32 is 2.9: both are superlinear in m on this encoding.

## NumLean rules

The derivative rules of NumLean's `Tensor` live in `NumLeanAD/Rules/NumLean/` (library `NumLeanADNumLean`), stated
at a generic lawful real scalar `R` through `rclikeOfRCOps R` and proved; `ai/notes/numlean_ad_rules.md` is the
design. `assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in e rewrite_by …`
(`NumLeanAD/Meta/Tactic/Assuming.lean`) runs the engine under the lawful instances and returns an Ops-tier program
that runs at `Float64`; `Tests/NumLeanADNumLeanTests/` pins the outputs and checks them against finite differences.
The GradBench primals and tool are `Benchmarks/NumLeanADGradBench/`, `Benchmarks/NumLeanADGradBenchTool.lean` and
`Benchmarks/GRADBENCH.md`; the file map of the whole tree and the working rules are in `AGENTS.md`.

## What is still `sorry`

- The proofs of the rules in `NumLeanAD/AD/HasFwdFDeriv.lean` and `HasRevFDeriv.lean` (statements ported from SciLean):
  `grep -c sorry` gives 20 and 45. Forward, every rule except `id_rule`, `const_rule` and `comp_rule`; reverse, every
  rule and both conversions. Of the `from_has*` theorems, `hasFwdFDeriv_from_hasFDerivAt`, `hasFwdFDeriv_from_hasFwdFDeriv`,
  `hasRevFDeriv_from_hasRevFDeriv` and `hasRevFDerivUpdate_from_hasRevFDerivUpdate` are proved; the simprocs'
  `fwdFDeriv_from_hasFwdFDeriv` and `revFDeriv_from_hasRevFDeriv` are `sorry`.
- Side conditions of rules (the `x ≠ 0` of `/`, `log`, `sqrt`): `discharge` in `NumLeanAD/Meta/Tactic/DataSynth/Fwd.lean`
  runs the caller's discharger (`data_synth (disch := tac)`; the simproc form uses `simp`'s) on the condition stated
  over the source, then instance synthesis for a `Prop` class, and otherwise fails the rule, naming the condition.
  `set_option data_synth.sorrySides true` restores the exploration behaviour: the condition is closed with `sorryAx`
  and the declaration gets the `declaration uses sorry` warning (`Tests/NumLeanADNumLeanTests/RealFunRuleTest.lean`,
  `RealFunTest.lean` and the division inputs of `Tests/NumLeanADTests/DataSynth/FwdTest.lean`, `RevTest.lean` set it).
  The engine's and the closer's source contain no `sorry` term (grep finds only comments).
- The `hp₁ : IsContinuousLinearMap K p₁` of the reverse `proj` rule, which every lifted `let` level of a reverse proof
  uses: `clmProof` (`Rev.lean`) proves it as a term over `IsContinuousLinearMap.{id_rule, fst_rule, snd_rule, prod_mk_rule}`
  when `p₁` is a lambda of projection chains into a tuple (every lift the engine builds; `RevTest` asserts the reverse
  families' proofs have no `sorry` term), and goes to `discharge` for a `hp₁` of any other form, which fails
  without a discharger (or is `sorry` under `data_synth.sorrySides`).

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md) (its predecessor,
`data_synth_symm_plan.md`, is archived at tag `archive/data-synth-arena-v1`).
