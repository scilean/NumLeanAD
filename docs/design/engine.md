# The `data_synth` engine: decisions and open items

The engine synthesizes a derivative program `f'` of a function `f` together with a proof of `R K f f'`, for the
relations below, from theorems tagged `@[data_synth]`. It lives in `NumLeanAD/Meta/Tactic/DataSynth/` and is written
against `Lean.Meta.Sym` (`SymM`). The file map is `docs/STRUCTURE.md`; the first stop is `docs/design/overview.md`.
This document holds the decisions behind the engine, the alternatives that were rejected and why, what is proved and
what is open. Its history is in git.

Elsewhere: the rules of NumLean's `Tensor` and `assuming` (`docs/design/tensor-rules.md`); `autodiff`,
`derive_ad_structure` and the notation (`docs/design/autodiff.md`); the limits of the engine met by the rules, E1–E39
(`docs/design/engine-limits.md`); vectorized and sparse forward mode (`docs/design/vectorized.md`); monadic functions
(`docs/design/monadic.md`); the tape form (`docs/design/tape.md`); kernels (`docs/design/kernels.md`). Measurements:
`docs/performance/engine.md`.

## Relations

All three are structures over `RCLike K` and normed spaces (`AD/HasFwdFDeriv/Basic.lean`, `AD/HasRevFDeriv/Basic.lean`),
with statements taken from SciLean:

* `HasFwdFDeriv K f f'`, `f' : X → X → Y × Y`: `(f' x dx).1 = f x`, and `(f' x dx).2` is the Fréchet derivative of
  `f` at `x` applied to `dx`.
* `HasRevFDeriv K f f'`, `f' : X → Y × (Y → X)`: the value, and a pullback that is the adjoint (`HasAdjoint`) of the
  derivative. The reverse relations need `Inner K` and `AdjointSpace K` on every space.
* `HasRevFDerivUpdate K f f'`, `f' : X → Y × (Y → X → X)`: the accumulating pullback, `(f' x).2 dy dx = dx + df'† dy`.
  Its `comp` rule composes with itself, which is why the reverse engine works in it (below).

`fwdFDeriv`, `revFDeriv` and `revFDerivUpdate` are the functions the relations characterize;
`fwdFDeriv_from_hasFwdFDeriv`, `revFDeriv_from_hasRevFDeriv` and `revFDerivUpdate_from_hasRevFDerivUpdate` turn a proof of a relation into an equation,
which is what the simprocs return. `HasRevFDeriv.toHasRevFDerivUpdate` and `HasRevFDerivUpdate.toHasRevFDeriv` are the
two conversions, both `@[data_synth]` rules.

`AD/HasRevFDeriv/Decomposition.lean` holds the structures behind a part of the variable:

* `Decomposition K p₁ p₂ q`: an orthogonal split `X ≃ X₁ × X₂`, the hypothesis of the two `proj_rule`s. It includes
  the adjointness `adj₁ : HasAdjoint K p₁ (fun a => q a 0)`, not only the laws of the pairing: the laws alone do not
  give the pullback `dy ↦ q (g† dy) 0` that the rules state (`p₁ x = x.1`, `p₂ x = x.2 - x.1`, `q a b = (a, a + b)` on
  `ℝ × ℝ` satisfy them).
* `Lens K get set`: a part of `X` with its update, linear and adjoint to each other.
* `Reassoc K r r'`: a re-bracketing of a tuple and its inverse.
* `HasRevFDerivUpdate.restrict`, `restrictLens` and the steps `restrict.Prod.fst`, `restrict.Prod.snd`: a rule
  applied to a part of the variable, its pullback updating that part of the cotangent.

## Principles

* **One kernel check, by the consumer.** The engine runs no `Meta.check` and no kernel check. The declaration or tactic
  that takes the proof checks it once. `set_option data_synth.check true` adds `Meta.check` for debugging.
* **Rules are compiled once**, when `@[data_synth]` is applied, never per call.
* **Matching a rule creates no metavariable, synthesizes no instance and calls no `Meta.isDefEq`** (`Pattern.match?`
  against a key, below). Subterms are memoized by pointer. The exceptions are counted (`Stats.isDefEqFallbacks`,
  `Stats.instSyntheses`): a firing rewrite of the tier, the codomain instances of a rule, the type of a constant.
* **Maximal sharing.** One `SymM.run` per call; the input is hash-consed once at entry and every term the engine matches
  or memoizes is built with the sharing builders. Terms that only the kernel reads (the proof, the equation telescopes)
  are built with plain `instantiateRev` and not hash-consed.
* **One local context that grows linearly.** Each binder is entered once; telescopes are closed once at the end
  (`closeTelescope`). Nothing substitutes into, or abstracts over, the rest of the body per binding.
* **The output is normalized while it is emitted**, never built and normalized afterwards.
* **A side condition that nothing proves fails the rule.** It is never closed with `sorry` silently.

## Rules: registration and compilation (`Attr.lean`, `Rule.lean`, `Struct.lean`)

`@[data_synth out f' in f] structure R …` registers a relation: one output argument and the function argument, the
last two. `@[data_synth (prio)?]` on a theorem whose conclusion is a registered relation compiles it into a `Rule`. An
error at that point says why the engine could never use the rule.

The kinds (`RuleKind`): `id`, `const`, `comp`, `letE`, `pi`, `proj`, `conv` (the lambda rules of a relation; the first
of each kind is used), `fn` (`fun x => c … (fᵢ x) …` with a premise `hfᵢ : R K fᵢ fᵢ'` per function argument),
`simple` (`fun x => c … x …`, no function argument, applied through the `comp` rule) and `other` (stored, never
selected). `fn` and `simple` rules are indexed by the head constant of the body. Selection order: priority (higher
first, default 1000), then fewer function arguments, then declaration order.

* **The pattern is over the function body, not the whole function.** The stock discrimination tree does not index
  inside lambdas, so a pattern on `R K (fun x => …) _` would not discriminate between operations.
* **The pattern is matched against a key** (`mkKey`): the body and, per argument that depends on the variable, the
  prefix `@R K _ X _ _ Y _ _` of its proof's type and that prefix's instance arguments as ordinary arguments.
* **Holes instead of unification.** An instance argument that is not a bare variable, a proof argument, a universe
  level that is not `u + k`, and a closed lambda argument (`GetElem.getElem`'s `valid := fun _ _ => True`) become
  fresh pattern variables (`holeify`). A rule is `fn` or `simple` only if the rest still determines all its variables.
  That a hole agrees with the instance the rule states is left to the final kernel check: a disagreement is a kernel
  error, not a wrong result.
* **Instances of the codomain.** A class that occurs only in the conclusion's codomain (`TensorRingOps Rs R` of
  `Tensor.ofFn`) is copied into the key (`Rule.hasCod`, `RelDecl.codInstArgs`) and synthesized on the target side, once
  per type and class; rules without such a class pay nothing.
* **The raw output template is kept apart** from the pattern, since pattern preprocessing zeta-reduces and the output's
  `let`s are its sharing.
* **Slots.** A premise under binders (`∀ i, R K (f · i) (f' i)`: the sum rule) is a slot with binders
  (`Rule.slotBinders`); a fold's premise over the packed domain `X × A` is a packed slot (`Rule.slotPacked`); `dite`'s
  premise with the branches under the proof binder is a binders-first slot (`Rule.slotFirst`).

`@[data_synth_struct]` makes the engine see through a structure as it does `Prod`: a constructor application is a
virtual value, a projection of one is the field, and a projection chain of the variable is a step of the restriction
(below). The lemmas `<rel>.restrict.<proj>` and `Lens.step.<proj>` are found by name. `Prod` and `MProd` are
registered; `derive_ad_structure` registers its structure. Registration is opt-in: a structure with proof fields
(`Fin`, `Subtype`) or with an invariant of its own (`Tensor`) must stay opaque. A class, a non-structure inductive, a
dependent field and a proof field are rejected.

## The forward engine (`Fwd.lean`)

`synthFwd goal` takes the relation prefix (the relation applied to all but the output) and returns `f'` and the proof.
It also serves `HasVecFwdFDeriv` (`docs/design/vectorized.md`).

A *node* is `x`, a constant or one subterm of the body. Subterms are visited bottom-up and memoized by the pointer of
the shared open term. One rule application appends O(1) declarations to four telescopes, each closed once:

* the proof: `F := rule.fn args`, `F' := rule.out args`, `h := thm args : R K F F'`;
* `f'`: the bindings the emitter produces for the rule's output;
* `A`, under `x`: `let y := v` in atom form and `e : F x = y`, a congruence of the operands' equations;
* `B`, under `x dx`: the emitted bindings and `e' : F' x dx = qv`.

The proof ends in `fwdTransport R h A B`. The kernel checks an equation by one unfolding of each side and identifies
the `let` telescopes of `f` and `f'` with `A` and `B` by zeta. This is the *function-variables* strategy with
per-binding equalities. Rejected:

* SciLean's packing, the `let_rule` with the context as a product and projection chains: every `let_rule` carries the
  rest of the program over a context type of depth `k`; it was superlinear with exponent above 2.5 and out by two to
  three orders of magnitude at a few hundred bindings (measured 2026-10-07).
* Function variables connected to the statement by one kernel def-eq (`Fₙ ≡ f`): the smallest proof, but the def-eq is
  as deep as the program, quadratic on a `let` chain, and hits the kernel's recursion limit.

A node's output tuple never appears on the proof side: `B` binds a kernel-only `qv` to it, so no proof term grows with
a node's depth on a product-typed program. A rule is instantiated from a template built once per rule and universe
levels (`InstTmpl`); the emission of a rule instance is compiled once per shape of its slots' outputs and instantiated
for later nodes (`emitNode`).

A `simple` rule on an argument other than `x` goes through the `comp` rule. If the argument is a projection chain of
the variable (`x.2.1`, `Node.chain`) and the relation has `restrict.<proj>` lemmas, the rule applies at the component
and is wrapped along the chain (`restrictPieces`), so a read of one entry of a tensor in a pair writes one entry of
its cotangent. Projection functions have `simple` rules only; deciding that an argument is a projection chain is a
cheap syntactic check.

**Premises under binders.** A lambda body (the `pi` rule), a slot with binders (the sum) and a packed slot (the fold)
are visited in a *scope* whose parameters are the binders. Every declaration created inside is a *family* over the
scope's parameters (`∀ i, …`), pushed onto the same flat telescopes, so the context stays one telescope. A node
created in a scope is never reused outside it. A packed slot's scope has the packed domain `xa : X × A` as a value
parameter, the body's `x` and `acc` replaced by `xa.1` and `xa.2` once.

**`let`s.** The forward engine walks every `let` (`visit`). A `let` whose type has no `NormedAddCommGroup` instance (a
`let n : ℕ := …`) is inlined (`isDiscrete`). The leading `let`s of `f` itself (`let c := 42; fun x => c * x`) are
instantiated at the entry of both engines (`zetaLeading`).

## Output: normalization on emit (`Emit.lean`, `Simp.lean`, `Close.lean`, `HoistProj.lean`)

Every binding goes through one smart constructor, `emitValue`, which gives every variable a value class:

* an **atom** (a variable, a literal, a numeral) is never bound;
* a **constructor** of a registered structure is virtual: its fields are values, a projection is free, and the tuple
  is rebuilt only where it escapes into an opaque position;
* a **closure** is never bound: an application *replays* its body into the current scope, every replayed binding
  going through the smart constructor again (this is the beta reduction, and where the body is simplified by what is
  known of its arguments). A closure is replayed at every application; there is no size threshold. Where a term is
  needed it is materialized in a child scope;
* a **computation** is bound once, where it is emitted. There is no CSE and no hoisting out of `ite` branches or
  lambda bodies, which are scopes.

Dead bindings are dropped once, when a scope is closed. Every template node is visited once per emission. A pure
reference, SciLean's `normalizeCore` ported to `Tests/NumLeanADTests/DataSynth/Oracle.lean`, checks the result on
fixtures. Rejected: SciLean's normalization after every rule application, by `instantiate1` and `liftLooseBVars` over
the remaining body per binding (quadratic).

**The propositional tier.** A computation is rewritten once with the `@[data_synth_simp]` set (`rewriteValue`: one
traversal, lambdas not entered), and the result re-enters the definitional tier, so a value that becomes `0` is an
atom and its binding disappears with everything only it reached. The default set is sixteen zero and identity
lemmas (`zero_add` … `div_one`, `Prod.fst_zero`, `Prod.snd_zero`); `attribute [local data_synth_simp] …` extends it.
The proof is local to one emission: the emission runs a second time with the tier off into *twins*, and `congrArg`
chains over the twins prove `raw = result` (`withTwins`). A value where nothing fires costs one traversal and no
`Meta.isDefEq`; a firing rewrite compares instance terms through `Sym.isDefEqI`, cached per pointer pair. Child scopes
run with the tier off. Rejected: one final `Sym.simp` pass over the whole output followed by re-normalization: a zero
reaches its dependents only through one re-normalization round per step, so a chain of zeros needs `n` rounds
(quadratic).

**The closer** (`closeTelescope`) closes a mixed lambda/`let` telescope in one pass, `let`s staying `let`s, with
optional liveness (`dropUnused`). `Sym.mkLambdaFVarsS` was not used: it turns `let`s into lambdas and fails on
dependent domains, and abstracting the suffix once per binder is quadratic. With `split := true` a proof telescope
puts the data its last equation's statement mentions first and the rest inside `@id T (…)`, so the kernel removes no
dead `let` from a large type (below).

**`hoistProjections`** runs on the programs `autodiff` defines (`addDefinition`): in each straight-line `let`
telescope the projections of a variable used only through projections move to right after its binding, so the tuple
dies before a component is updated in place (otherwise the update copies a shared tensor). The result is
definitionally equal.

## The reverse engine (`Rev.lean`)

`synthRev` serves `HasRevFDeriv` and `HasRevFDerivUpdate`. It shares the node machinery of `Fwd.lean`, with outputs of
one binder.

* **Everything is synthesized in `HasRevFDerivUpdate`.** A `HasRevFDeriv` goal gets the conversion
  `HasRevFDerivUpdate.toHasRevFDeriv` at the root (`convNode`). A `simple` rule goes through `comp` with the `simple`
  rule of the `f` premise's relation (`HasRevFDeriv`), unless the argument is a projection chain of the variable.
* **A node's output is `(y, D)`** with the pullback `D` a closure, never materialized by the node. Chains of pullbacks
  stay lazy; the root's pullback is forced once under fresh cotangent binders, with the tier on.
* **Top-level `let`s are the chain of the Update `let_rule`** (`letChain`). Each level is over its live context, the
  variables the rest of the program uses (`liveSets`); where the live contexts of two levels differ the continuation is
  lifted by the `proj_rule` (`liftCont`), with `p₁`, `p₂`, `q` closed lambdas the emitter replays on virtual tuples,
  `hp₁ : IsContinuousLinearMap K p₁` proved as a term over the projection chains (`clmProof`), and `hdec :
  Decomposition K p₁ p₂ q` from the `Decomposition` lemmas. A `let` of a type that is not a normed group, and an
  alias or projection chain of a variable, are inlined, not levels (`inlineDiscrete`).
* **The context tuple is a balanced tree** (`Layout`): the right-nested tuple up to three entries; from the fourth on a
  new entry is pushed down into the smaller component (`Layout.push`, a `Reassoc`), a dead entry leaves along its path
  (`Layout.split`), and an unchanged subtree is one node in both levels' layouts, with its instances built from a
  template (`blockInstsOf`). An entry is reached in logarithmic depth. Rejected: the right-nested tuple of all live
  variables (the cost of an access grew with the width, tenfold per doubling); one fixed balanced frame of all `n`
  variables per telescope (no type per level, but a narrow chain pays `log n` at every access where it pays 1).
* **Shared values are let-bound** (`shareLets`, E16): a value that depends on the variables and occurs more than once
  is let-bound before the telescope, since the rules compose pullbacks along the rule tree and a shared node would be
  pulled back once per use.
* **A `let` under a binder** (inside a sum's or a fold's body) is the application `letIn v (fun y => b)`
  (`AD/HasRevFDeriv/Basic.lean`) through two ordinary rules: `letIn_rule` (the body at a packed slot over `X × Y`, so
  the cotangent of `y` is summed before it is pulled back through `v`, once) and `letIn_const_rule` (a value that does
  not depend on the variable, a parameter of the body). An alias and `let y := v; y` are no levels.
* **A primitive with several named arguments** at disjoint projection chains is applied through a `Lens`
  (`restrictLens`, E17), so its accumulating pullback updates those components in place.

The output is `fun x => <primal lets>; (y, fun dy => <cotangent lets>)`; a variable used more than once is
accumulated (`dx := dx + v`).

**The proof side.** The data side (`forceLevel`, `forceChain`, `closeOut`) and the proof side (`cotangent`, `rootEq`,
`revProof`) are separate behind one interface, so the proof shape can change without touching the emitter. The proof
ends in `revTransport R h A B`. Each continuation `Fₖ` of the `let` chain is an opaque alias, `let F := (sealed v).1`
with `let dF : F = v := (sealed v).2` (`sealed` is an `opaque` constant). The per-level equations are built so that at
every `Eq.trans` junction and in every declared type the two sides are syntactically equal after the kernel's top-level
beta and zeta, or differ only by a let-bound variable against its value or a projection of a known pair. Rejected:

* `Fₖ` let-bound to its value: the kernel unfolds it through the whole chain wherever `Fₖ c` meets a term that is not
  structurally equal.
* The nest `(fun F dF => rest) v (Eq.refl v)`: the kernel instantiates the rest of the proof once per level.
* Proofs as beta-redexes: the kernel's recursion limit.
* An opaque `F'ₖ`: more kernel work than a let-bound one (measured 2026-10-10).
* An auxiliary constant per level: `n` kernel checks instead of one.
* The closed form `F' x = f' x` for the last equation: the kernel would compare the cotangent program over free
  variables with its inlined form, and skips its cache when the hashes differ.

## Side conditions (`Discharge.lean`)

A side condition is a hypothesis of a rule that is neither a premise nor an instance (`∀ x, g x ≠ 0` of a division).
`discharge` (`Fwd.lean`) states it over the source (the engine's functions unfolded, `∀ x, 2 ≠ 0`) and tries, in order:
the discharger, then instance synthesis for a `Prop` class (`CompleteSpace X`). `defaultDischarger`, which the tactic,
the term, the simprocs and `autodiff` install, is: a hypothesis of the context (also under the condition's binders);
`Sym.simp` with the `@[data_synth_disch]` set, closing a condition that rewrites to `True` (numeral facts: `a = 0` is
`False` for `NeZero a`, `a * b = 0` splits, `a⁻¹ = 0` and `a ^ n = 0` reduce to `a = 0`); `decide` on a closed
decidable condition (a read's bound `2 < 3`); the user's tactic (`data_synth (disch := tac)`, or `simp`'s own
discharger in the simprocs). A condition none of them proves fails the rule with a message naming the condition and the
rule. `set_option data_synth.sorrySides true` closes it with `sorry` instead, for exploration;
`trace.data_synth.discharge` shows the first stages.

## Entry points (`Elab.lean`, `Simproc.lean`, `Memo.lean`)

* **The tactic** `data_synth (disch := tac)?` on `R K f f'`: `HasFwdFDeriv` (and `HasVecFwdFDeriv`) go to `synthFwd`,
  `HasRevFDeriv` and `HasRevFDerivUpdate` to `synthRev`, any other relation is an error naming it. A metavariable
  `f'` is assigned; a given `f'` must be definitionally equal (`isDefEq`, the only `Meta` check).
* **The term** `data_synth% (R … f)`: the synthesized output alone, its proof checked by `Meta.check` and dropped; for
  a relation with no function behind it (a sparse batch, `docs/design/vectorized.md`).
* **The simprocs** `fwdFDeriv_simproc`, `vecFwdFDeriv_simproc`, `revFDeriv_simproc`, `revFDerivUpdate_simproc` rewrite
  `fwdFDeriv K f` (etc.) to `f'` with the proof of the `*_from_*` theorem. An engine failure is logged with its message
  and the term is left alone. `simp` zeta-reduces by default, so the function's `let`s are gone before the simproc sees
  them; `simp -zeta only […]` keeps them.
* **Memoization.** Inside `withMemo` (`autodiff` opens one per primitive) a derivation is kept by its goal, its proof
  abstracted as an auxiliary theorem: the program's simproc and the theorem's `data_synth` share one synthesis and one
  kernel check. Outside `withMemo` nothing is kept. `trace.data_synth.memo` shows hits.
* **Preprocessors** (`Preprocess.lean`). Every entry runs the registered `@[data_synth_preprocess]` meta-programs on
  the function of the goal first (`withPreprocess`): each may replace `f` by an equal `f̃` with the proof `f = f̃`, and
  the engine's proof is carried back along it. They run by priority, the higher first, each on what the one before left. The engine has one rule per head constant; a preprocessor is for a
  term whose derivative is decided by the term and not by its head. The users are the kernel sites: `NumLeanADKernel`
  turns a `Tensor.ofFnK f c` into a named launch of **its** kernel, with rules generated for that launch, and the
  core's `ofFnKSpec` (priority 100) rewrites the sites that are left to `Tensor.ofFn f`
  (`docs/design/kernels.md`, "Kernel sites"). `Tensor.map` and `Tensor.zipWith` are sites too (the kernel of their
  tree), and core's `mapSpec` (priority 100) rewrites the ones that are left to `⊞ i => f x[i]`. The other user is `untypedReads` (priority 50, last): a read at an
  untyped index, `x[i, 0]`, becomes the read at the typed index `x[(i, ⟨0, _⟩)]` that the rules of `x[i]` are
  stated for. A rule for the untyped read cannot be compiled: its class `UntypedIndex` occurs only in an instance
  and in a proof, which the pattern of a rule does not read (and `@[data_synth]` registers such a theorem without
  a word, as a rule that is never tried). A preprocessor runs on every goal and must return `none` fast. A rule
  with the kernel as a function argument was rejected: the derivative kernel is a closed program that is computed
  and checked once per site (`Kernel.Closed`, smoothness, independence, by evaluation), which a rule schema over all
  kernels cannot carry.
* **Local hypotheses** of the relations (`hf : R K f f'`, `∀ i, R K (g · i) (g' i)`) are compiled once per call from
  the context (`collectLocalRules`) and tried before the global rules; hypotheses of other relations are ignored.
* **Failures** name the subterm no rule applies to and, per rule of its head that was tried, the premise and the
  subterm it failed on, or that the body does not match; a local function without a hypothesis says so.
  `set_option data_synth.debugMatch true` logs every rule tried with its key.

## The kernel's cost

The proofs are built so that the kernel's check is linear in the number of nodes: equations closed by local
unfolding, no tuple growing with depth on the proof side, sealed continuations, and split telescopes. Without the split,
the kernel removed each dead `let` of a proof telescope by lowering the loose bound variables of the whole type built so
far (`local_ctx::mk_binding`), quadratic in the bindings. `Tests/NumLeanADTests/DataSynth/KernelScalingTest.lean`
makes a breach an error, counting kernel heartbeats (deterministic): the check at 128 nodes is at most 2.15 times
the check at 64 on the narrow families in both modes; every equation of a reverse proof but the root's costs the
same (within 5 %) at depth 96 as at 24; synthesis and check of a telescope whose bindings all stay live cost at most
3.5 times more at 32 bindings than at 16. `FwdTest` and `RevTest` assert that the output's bindings are linear in the source bindings and that the counted `isDefEq` fallbacks
and instance syntheses do not grow with the size.

These shapes answer what the kernel does with a dead `let` and a let-bound function. After a toolchain change,
`KernelScalingTest` says whether they are still needed and still enough.

Deep inputs meet `maxRecDepth`: `Sym.shareCommon` refuses a term nested deeper, and `addDecl` passes the option to
the kernel as its recursion limit. The benchmark harness sets 4096; a large program may need `set_option
maxRecDepth`.

## What is supported

Rules of `NumLeanAD/AD/` (the Tensor rules are in `docs/design/tensor-rules.md`): `HasFwdFDeriv` has 24, the two
reverse relations 48 together. They cover: `id`, `const`, `comp`, `let`, `pi` (`fun x (i : Fin n) => …`), `proj`, and
in reverse mode `letIn`; `Prod.mk`, `Prod.fst`, `Prod.snd`; `+`, `-`, unary `-`, `•`, `*`, `/` (forward also `x / c`),
`x⁻¹`, `x ^ n` with `n : ℕ`; `Real.exp`, `Real.sin`, `Real.cos`; `∑ i : Fin n, f x i` and `Fin.foldl n (f x) (init
x)`; the two conversions. In reverse mode `x⁻¹` and `x ^ n` have only the `HasRevFDerivUpdate` rule, which serves both
relations.

Hence: first-order bodies over normed spaces and their products, tuples and projections, outer variables, `let`s at any
depth, premises under binders in all three relations, local hypotheses, registered structures, side conditions through
the discharger.

## What is not supported

* Functions without a rule: `Real.log`, `Real.sqrt` and every other (the pinned errors are in `ElabTest`, `FwdTest`).
* `match` (no rule).
* Inputs of a function type (`fun x : Fin n → ℝ => …`): no rule takes `x i` apart.
* Tuple-valued sums in the cotangent program of a product-typed input (`(0, dz) + (ds, 0)`): the tier has no
  `Prod.mk_add_mk`.
* The tier is off inside a materialized lambda, so the `0 + dy` of a fold's first accumulator update stays
  (`RevFixturesTest`, case 12).

## What is proved

* Every rule of `NumLeanAD/AD/HasFwdFDeriv/` and `NumLeanAD/AD/HasRevFDeriv/`, the conversions, the `*_from_*`
  theorems, and the `Decomposition`, `Lens` and `Reassoc` lemmas: these directories contain no `sorry`.
* The engine's sources contain no `sorry` term; the one `sorryAx` is built only under `data_synth.sorrySides`.
* `hp₁` of every `proj_rule` lift the reverse engine builds is a proof term (`clmProof`); `RevTest` asserts that the
  reverse proofs of the benchmark families contain no `sorry`. A `hp₁` of another form goes to `discharge`.
* What the engine trusts: nothing beyond the kernel. A hole in a pattern that disagrees with the rule's instance is a
  kernel error.

## Rejected designs of the whole engine

* A relation with a symbolic input and a separate dual program (`HasFwdDeriv f x y xdx ydy` over the torsor calculus
  `HasTDerivAt`), driven by the syntax of `y`: rejected for SciLean's `HasFwdFDeriv` over normed spaces, whose function
  argument is the source of the search.
* A metavariable-driven recursive proof builder (`fwd_deriv`): it telescoped and unified each theorem afresh and
  snapshotted the metavariable context and tactic state per candidate; its cost was dominated by the construction and
  final closure of projection certificates.
* One generated declaration per projection shape, reused across theorems: Lean allows auxiliary declarations during a
  theorem's elaboration only under that theorem's name, so no cross-declaration reuse is possible.
* A long-lived arena of shared terms with matching through `MetaM.isDefEq`, a full state snapshot per candidate and a
  kernel call per appended `let`: slow and superlinear.
* `precompileModules` for the engine: no measurable gain against several minutes of native compilation.

## Open

* **Wide contexts.** The kernel's share still grows faster than the synthesis on an all-live context, not located. Per
  level the engine walks the whole context a few times (`Layout.split`, the projection chains, the value tree), so a
  wide telescope is `n · w` small steps, not `n · log w`; these passes can become incremental without changing the
  proof.
* **A body under a binder** (`sum chain`): the root equation has a term quadratic in the size of the body;
  `KernelScalingTest` gives it a looser bound. Not located.
* **Tensor instance shortcuts.** High-priority instances `NormedSpace`/`InnerProductSpace`/`AdjointSpace R (Tensor R I)`
  at `rclikeOfOps R` cut the instance problems of elaboration, but the rules then fail with "the body does not match":
  the engine compares instance arguments structurally and the two forms meet. Withdrawn until the cause is found.
  Shortcuts for `Inner` alone are in (`Rules/NumLean/Basic.lean`, E44): they unfold to NumLean's instances and stand
  below every rule, so rules and goals have the same form.
* **Tuple-valued cotangent sums** (`Prod.mk_add_mk` in the tier); the normalizer grows superlinearly on nested-product
  inputs.
* **The `0 + dy` inside a materialized lambda** (the tier off in child scopes).
* **`blockInstsOf`** reads every argument between the domain and the codomain of the relation as an instance of the
  domain. That holds for `HasRevFDerivUpdate`, its only use; it does not hold for `HasVecFwdFDeriv` (the batch type).
* **The memo is keyed by the goal alone.** Right inside `autodiff`, where the consumers share the local context and the
  discharger; a caller with another context under the same goal would get a proof over variables it does not have (an
  error, not a wrong result).
* **Printed names.** The names of the cotangent variables follow the context's layout, so a change of the layout policy
  changes pinned outputs.
