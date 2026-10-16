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

The `data_synth` tactic proves `HasFwdFDeriv K f f'`, `HasRevFDeriv K f f'` and
`HasRevFDerivUpdate K f f'` for a first-order `f` over `ℝ` (products, `let`, `+ - * / •`,
`Real.exp/sin/cos`, outer variables; rules tagged `@[data_synth]` in `NumLeanAD/AD/HasFwdFDeriv.lean` and
`HasRevFDeriv.lean`; a goal of another relation is an error that names it). Supported beyond that:
functions of an index (`fun x (i : Fin n) => …`, the pi rule), sums `∑ i : Fin n`, folds `Fin.foldl n`
(premises under binders, in all three relations; `∀ i, R K (f · i) (f' i)` is a family over `i` in the proof, and a fold's
premise is over the packed domain `X × A`), local hypotheses (`hf : HasRevFDerivUpdate K f f'`, quantified ones
`∀ i, R K (g · i) (g' i)`, and a `HasRevFDeriv` one used inside an accumulating synthesis), a discharger
for side conditions (`data_synth (disch := fun_prop)`), the simprocs `fwdFDeriv_simproc` / `revFDeriv_simproc`,
and a function that is a `let` telescope ending in a lambda. If `f'` is a metavariable it is
synthesized, else it must be definitionally equal to the synthesized one. The tactic checks nothing itself (the declaration's
kernel check is the only one; `set_option data_synth.check true` also runs `Meta.check`). The output
is normalized on emit, not afterwards: every binding goes through one smart constructor, variables
have value classes (atoms, which are never bound; virtual pairs, whose projections are free; closures,
replayed where applied; computations, bound once), `ite` branches and lambda bodies are scopes, and
bindings nothing reaches are dropped when the telescope is closed. Not yet: `let`s below the top of the
body in reverse mode (a `let` inside a sum's or a fold's body), `^` and `match`.

**Reverse mode.** Every node is synthesized in `HasRevFDerivUpdate`, the accumulating relation whose `comp` rule
composes with itself (a `HasRevFDeriv` goal gets the conversion `toHasRevFDeriv` at the root), so a node's output
is `(y, D)` with the pullback `D` kept as a closure value and never built by the node. The top-level `let`s of the
body are the Update `let_rule` chain, each level over the variables the rest of the program uses (domain
restriction: the continuation is lifted from its live context to `Y × T(L)` by the `proj_rule`, with `p₁`, `p₂`,
`q` replayed on virtual tuples, so no context tuple is built). The primal bindings stay in the outer scope; the
pullback chain is forced once, level by level, under the cotangent binder `dy` (`dy dx` for an Update goal), with the
propositional tier on there: a variable used more than once is accumulated (`dx := dx + v`, the first update of a
zero accumulator binds nothing), a constant contributes no `* 0` and no `0 +`, and the closures of the primal side
are inlined where they are applied. The output is `fun x => <primal lets>; (y, fun dy => <cotangent lets>)` with
about `3n` bindings for `n` source `let`s. The proof side is kept behind one interface (`Tape`, `revProof`):
opaque continuation binders, per-level equalities of the output and the cotangent telescope; its shape is
provisional, and its review by the owner is deferred until all phases are done (decision 2026-10-15).
`NumLeanADTests/DataSynth/RevFixturesTest.lean` has the canonical case `fun x => let y := Real.exp x; y * y` and
five more, with their exact outputs.

**Propositional tier.** Constants make the tangent program full of zeros (`x * 0 + x`, `2 * 0`). The default set
(`@[data_synth_simp]`, `NumLeanAD/Tactic/DataSynth/Simp.lean`) holds fourteen zero and identity equations
(`zero_add`, `add_zero`, `mul_zero`, `zero_mul`, `smul_zero`, `zero_smul`, `neg_zero`, `sub_zero`, `zero_sub`,
`zero_div`, `mul_one`, `one_mul`, `one_smul`, `div_one`). Every computation the emitter is about to bind is rewritten
once with the set (`Sym.simp` over the value, lambdas not entered) and the result is classified again by the
same rules as any value: it is an atom (never bound; `x * 0 + x` becomes `x`), a tuple (split into components,
so `(a, b).1` costs nothing), or a computation bound once. A binding that becomes `0` is an atom, so it disappears
together with the bindings that only it reached. The proof stays per node: a rewritten node carries a local
equation `value = result` (built from the rewrite's own proof by `congrArg` and `Eq.trans`), and the one kernel
check at the end checks them all; nothing is normalized afterwards. Users extend the set with any equation,
globally or scoped:

```lean
section
attribute [local data_synth_simp] Real.sin_zero   -- or `@[data_synth_simp] theorem …`
-- here `fun x : ℝ => Real.sin (x * 0) + x` has derivative `fun x x' => (x, x')`;
end                                                -- outside the section the `Real.sin 0` binding is back
```

`NumLeanADTests/DataSynth/SimpFixturesTest.lean` has the fixtures with their exact outputs. The engine's `Stats`
report the tier: `rewrites` is the number of values rewritten; `isDefEq fallbacks` the entries of `Sym`'s
`isDefEq` cache, i.e. the distinct pairs of terms compared by `Meta.isDefEq` (a firing rewrite compares the
lemma's instance with the value's; 0 on the rules without constants, a size-independent handful with them);
`instance syntheses` the entries added to `Meta`'s instance cache (the lemmas' instance parameters, once per
type and class). Neither grows with the size of the input.

```lean
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => let y := x * x; y + Real.sin x) f' := ⟨_, by data_synth⟩
```

The simproc form (`NumLeanAD/Tactic/DataSynth/Simproc.lean`): `fwdFDeriv_simproc` and `revFDeriv_simproc` rewrite
`fwdFDeriv K f` and `revFDeriv K f` to the engine's `f'` with the proof of `fwdFDeriv_from_hasFwdFDeriv`/
`revFDeriv_from_hasRevFDeriv`; `simp`'s discharger proves the side conditions (those it does not prove stay
`sorry`). An engine failure is logged with its message (the rule and the premise) and the term is left alone.
`simp` zeta-reduces by default, so the `let`s of the function are gone before the simproc sees it; `simp -zeta only
[…]` keeps them. The tactic takes a discharger, `data_synth (disch := fun_prop)`; a function that is a `let` telescope
ending in a lambda has its leading `let`s instantiated at the entry of the engines.

```lean
example : fwdFDeriv ℝ (fun x : ℝ => x * x + Real.sin x) =
    fun x dx => (x * x + Real.sin x, x * dx + x * dx + dx * Real.cos x) := by
  simp only [fwdFDeriv_simproc]
```

Benchmarks (wall clock; one synthesizer per `## <name>` section of `benchmarks/RESULTS.md`, which a run
updates for the synthesizers it ran; registry in `NumLeanADTests/Bench/Synthesizers.lean`):

```bash
scripts/bench.sh                        # builds, runs `fast` (forward and reverse, all families, n = 64…512), updates its section (about 70 min at load 3, 94 min at load 4–14)
BENCH_SYNTH="naive" BENCH_SIZES="8 16" BENCH_FAMILIES="let chain,diamond" BENCH_MODES=forward scripts/bench.sh
BENCH_DRY=1 scripts/bench.sh            # print the sections, leave RESULTS.md alone
BENCH_DRY=1 BENCH_SIZES="8 16 32" BENCH_FAMILIES="let chain,left product" BENCH_DEEP_MAX=16 BENCH_REPS=1 BENCH_SECTION=probe scripts/bench.sh
```

`BENCH_MODES` (`forward`, `reverse`, default both) selects the modes; `fast` is registered for both, the reverse
rows being the five families of `Bench.reverseFamilies` (`let chain`, `diamond`, `repeated squaring`,
`composition chain`, `sum chain`).

`BENCH_SYNTH` selects among `naive`, `spike-packing`, `spike-fnvars`, `spike-fnvars-eq`, `fast`, `fast-raw`
(`fast` without let normalization, the Phase 1 output of about 5n bindings forward, the oracle's raw output
in reverse, for comparison) and `spike-final`
(the final-pass candidate of Phase 3, kept for the comparison in the plan).

The benchmark has thirteen families (`NumLeanADTests/Bench/Generators.lean`, `BENCH_FAMILIES` selects by name): the
seven of the table below, `let chain`, `left product`, `balanced product`, `diamond`, `repeated squaring`,
`wide projections` and `composition chain`, and five with numerals mixed in for the propositional tier: `let chain const`,
`diamond const`, `repeated squaring const`, `balanced product const` and `zero chain` (`x * 0` followed by
products with `x`, so everything is zero and the whole output collapses), and `sum chain`
(`fun x : ℝ => ∑ i : Fin 4, vₙ` with the let-free chain `v₁ := x * ↑↑i`, `vₖ₊₁ := vₖ ⊙ x`, `*` and `+`
alternating: a function-valued premise under a binder, forward and reverse). The benchmark also counts the output's trivial bindings (value
zero or an atom), which must be none.
`BENCH_SIZES` defaults to the synthesizer's `defaultSizes` (`fast`: 64 128 256 512; `naive`: 8 16 32 64).
The `ms` columns are the timed region: the synthesizer call, `mkApp pre f'` and the kernel check of the
theorem, median of three; the statement prefix `pre` is built outside it. Two quantities are measured
outside the timed region, per size, median of three: `statement check`, the kernel check of the statement
`pre f'` alone, as a declaration without a proof (the cost of the statement's own instances, not charged to the synthesizer), and
`synthesis`, the synthesizer call alone, and `normalization`, the part of it a synthesizer reports as
spent in let normalization on emit (`–` for one that reports none; `fast` reports its emitter time).
The `gate` column names the quantity the `exponent` (64→512) and
`ms/binding` (at the largest completed size) are computed on: `net`, the time minus the statement check,
or `synthesis` for left product and wide projections, whose statement is a product of depth n (there the
difference of the two medians is noise at n = 512). A run over the heartbeat budget (`BENCH_HEARTBEATS`,
in thousands, default 2000000) is a `timeout`; a failure that is not the budget (the kernel's deep recursion,
`maxRecDepth`, any other exception) is an `error` cell whose first message line goes to stderr, and the larger
sizes of such a row are skipped as after a `timeout`. The harness raises `maxRecDepth` to 4096, in `MetaM` and as
the option `addDecl` passes to the kernel (default 512): the reverse proof at n = 1024 is deeper than that, so a
user's `data_synth` call on such a program needs `set_option maxRecDepth`.
`benchmarks/Profile.lean` (`lake env lean benchmarks/Profile.lean`, `PROF_MODE`, `PROF_FAMILIES`, `PROF_SIZES`,
`PROF_REPS`, `PROF_WARN_SORRY`) splits one cell into the synthesis, the kernel check of the proof and the
statement check, with the engine's counters, the sizes of `f'` and the proof, and the heartbeats of the checks.
`BENCH_REPS` (default 3) is the number of runs per cell; all medians are over it.
`BENCH_DEEP_MAX` (default 512) is the size above which left product and wide projections are measured
synthesis-only: `–` in the `ms` column, no kernel check, their synthesis the gate quantity.
The column `exponent 512→max` is the exponent fitted on the gate quantity between n = 512 and the largest
completed size above it (`–` if there is none).
`BENCH_SECTION` names the section (`## <name>`) of a run of one synthesizer, so that a probe does not replace
the synthesizer's section.
`BENCH_TASKSET` is a CPU list (`taskset -c`) the driver is pinned to.
`scripts/merge_results.sh <sections-file>` is the merge of a run's sections into `RESULTS.md` that
`bench.sh` calls (it replaces the sections it names, appends new ones and keeps the others).
The section's header line records the load average at the start and at the end of the run, the cpufreq
governor of CPU 0, the pinning, `BENCH_DEEP_MAX` and `BENCH_REPS` when it is not 3.

Measured scaling (`## fast` in `benchmarks/RESULTS.md`: one run of `scripts/bench.sh`, both modes, the thirteen
forward and five reverse families, n = 64…512, median of three, on 2026-10-16, 70 min). **The machine was loaded** (load
average 3.16 at the start, 2.74 at the end, another project's tests on one core throughout), so this run gives no verdict
against the budgets (forward: exponent ≤ 1.2, ≤ 1 ms per source binding at n = 512, wide projections ≤ 1.5; reverse,
provisional, set by the owner on 2026-10-15: exponent ≤ 2.0, ≤ 40 ms per source binding net); the verdict is deferred
under rule 8 (`loaded, verdict owed`). Read against the budgets anyway: `sum chain` is far inside the reverse budget
(exponent 0.95, 5.14 ms per binding, 2052 bindings = 4n + 4; forward 0.86 / 2.00 ms, over the 1 ms of a plain forward row
because of its constant and its scope, 2n + 2 bindings; the other forward rows are 0.20–1.43 ms except wide projections, 3.48 on `synthesis` against 1.62 in the previous run); the three let families of reverse mode are over 40 ms per
binding at this load (42.3–47.1, exponents 1.41–1.57; 29.0–36.9 in the previous run at load 6, the kernel's share of the
time grew by about a fifth at the same synthesis time; a second probe of the let chain gave 47.2; cause not identified,
an A/B on a quiet machine is owed). The kernel check dominates reverse rows (`net` is 22–24 s at n = 512). Per row, on the
gated quantity (`normalization` is the last size's emitter time, which includes the rewriting; rewrites are asserted
linear-or-constant by `FwdTest` and `RevTest`, not tabulated):

| mode | benchmark | gate | exponent 64→512 | ms/binding at 512 | normalization at 512 (ms) | output bindings | fallbacks / syntheses |
|---|---|---|---:|---:|---:|---:|---:|
| forward | let chain | net | 1.01 | 1.06 | 10.2 | 1024 | 0 / 0 |
| forward | left product | synthesis | 0.72 | 0.61 | 38.8 | 10 | 0 / 0 |
| forward | balanced product | net | 0.38 | 0.20 | 5.3 | 10 | 0 / 0 |
| forward | diamond | net | 0.84 | 0.96 | 10.1 | 1024 | 0 / 0 |
| forward | repeated squaring | net | 0.93 | 0.82 | 7.5 | 1024 | 0 / 0 |
| forward | wide projections | synthesis | 1.18 | 3.48 | 206.6 | 3066 | 0 / 0 |
| forward | composition chain | net | 0.85 | 0.57 | 7.1 | 1024 | 0 / 0 |
| forward | let chain const | net | 0.91 | 1.05 | 18.0 | 939 | 6 / 2 |
| forward | diamond const | net | 0.92 | 1.04 | 19.0 | 939 | 6 / 2 |
| forward | repeated squaring const | net | 0.94 | 1.19 | 19.9 | 1024 | 4 / 2 |
| forward | balanced product const | net | 0.51 | 0.45 | 14.1 | 13 | 6 / 2 |
| forward | zero chain | net | 1.08 | 1.43 | 20.5 | 0 | 6 / 2 |
| forward | sum chain | net | 0.86 | 2.00 | 210.0 | 1026 | 4 / 2 |
| reverse | let chain | net | 1.57 | 45.46 | 1421.8 | 1536 | 2 / 10 |
| reverse | diamond | net | 1.51 | 47.09 | 1680.6 | 1536 | 2 / 10 |
| reverse | repeated squaring | net | 1.41 | 42.29 | 2070.5 | 2048 | 2 / 7 |
| reverse | composition chain | net | 1.63 | 11.40 | 163.0 | 1024 | 2 / 1 |
| reverse | sum chain | net | 0.95 | 5.14 | 1041.3 | 2052 | 0 / 0 |

The emission of a rule instance's output body is compiled once per shape of its inputs and instantiated by
each node. The full time of the two deep-product rows is the kernel's check of the statement's nested-`Prod`
instances, which the proof repeats; it is reported in `statement check` and not charged to the synthesizer.
On the families with constants the isDefEq fallbacks and instance syntheses are constants (they come from the
simp lemmas' instance arguments), independent of n; the other rows have none. Those with constants and
`zero chain` end with no atom-valued binding (`FwdTest`); `zero chain` collapses to `(0, 0)`.

What is still `sorry`: the proofs of the rules in `NumLeanAD/AD/HasFwdFDeriv.lean` and
`HasRevFDeriv.lean` (statements ported from SciLean); side conditions of rules (the `x ≠ 0` of `/`)
are discharged with `sorry` by the engine unless the caller gives a discharger, `data_synth (disch := fun_prop)`
(the tactic is run on each side condition in the engine's context; one it does not prove stays `sorry`, not an error).
The `hp₁ : IsContinuousLinearMap K p₁` of the reverse `proj` rule, which every lifted `let` level of a reverse proof
uses (the projection onto the live context), is proved by the engine itself as a term over the `fst`, `snd`, `Prod.mk`
and identity lemmas of `IsContinuousLinearMap`, so a reverse proof of a program without other side conditions has no
`sorry` term and `addDecl` does not scan it for one. The engine itself and the closing pass contain no `sorry`.

A synthesis that fails reports, for the subterm no rule applies to, each rule of its head that was tried: the rule,
the premise (`hf`, `hg`, `hf (∀ i, …)` under binders) and the subterm it failed on, with the reason, or that the body
does not match the rule; for a local function without hypothesis, that there is none in the context.

The plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md) (its predecessor, `data_synth_symm_plan.md`, is archived at tag `archive/data-synth-arena-v1`).
