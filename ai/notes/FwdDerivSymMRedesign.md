# `fwd_deriv` SymM redesign

> Historical design record: the mode matrix and synthetic/proofless measurements below describe the
> superseded legacy proposal, not the implemented `FwdDerivSym` interface. The shipped symbolic
> interface has only full tactic execution and checked-command execution; both realize and check
> the complete proof.

## Executive decision

Redesign `fwd_deriv` as a small symbolic compiler rather than continuing to optimize the current
metavariable-driven recursive proof builder. The compiler should have four explicit products:

1. a maximally shared, normalized symbolic goal;
2. a precompiled rule database;
3. a pure solution recipe containing output assignments and rule choices; and
4. a separately realized proof, or a call to a reusable generated declaration.

The proof split is justified, but it must not be an unchecked split between output generation and
correctness. Search returns a typed recipe, not only an `Expr` for `ydy`. Every recipe constructor
records enough type information and side-condition evidence to be realized deterministically. Full
mode realizes and checks that recipe once. Synthetic mode validates the same recipe and output but
intentionally does not realize a proof, retaining its current profiling-only status. This removes
large proof terms and their metavariables from recursive search while keeping one correctness path.

The first implementation experiment should be narrower than the complete rewrite: introduce a
typed `ProductProjection` theorem and generate one reusable projection declaration for each
shape/mask/type/instance key. Replace only projection certificate construction with an application
of that declaration. This has the best risk/reward because the phase profile identifies projection
closure and recursive construction as the dominant costs, the mathematical API can be tested in
isolation, and the existing search can remain unchanged for the experiment.

Do not upgrade Lean for this work. Lean 4.30 provides `ReaderT`, `StateRefT`, pointer identity,
environment extensions, and the meta APIs needed here. No demonstrated 4.31 feature offsets a
dependency upgrade and benchmark reset.

## Current baseline and diagnosis

The current implementation is split across:

- `NumLeanAD/Meta/Tactic/FwdDeriv/Types.lean`: `Goal`, `Result`, caches, statistics, and
  `ReaderT Context (StateT State MetaM)`;
- `NumLeanAD/Meta/Tactic/FwdDeriv/Decl.lean`: goal recognition, universe closure, and transactional final
  commit;
- `NumLeanAD/Meta/Tactic/FwdDeriv/Database.lean`: environment registration plus runtime
  `RefinedDiscrTree` lookup;
- `NumLeanAD/Meta/Tactic/FwdDeriv/Core.lean`: theorem preparation, recursive metavariable discharge,
  candidate rollback, and result caches;
- `NumLeanAD/Meta/Tactic/FwdDeriv/Dependency.lean`: right-associated context flattening and occurrence
  masks;
- `NumLeanAD/Meta/Tactic/FwdDeriv/Projection.lean`: structural instance synthesis, primal projection,
  tangent CLM, nested `HasTDerivAt` proof construction, and projection theorem application;
- `NumLeanAD/Meta/Tactic/FwdDeriv/Structural.lean`: let and Pi structural rules;
- `NumLeanAD/Meta/Tactic/FwdDeriv/Elab.lean`: tactic/command entry points, final closure, commit, and phase
  reporting;
- `NumLeanAD/AD/HasFwdDeriv.lean`: the current general `hasFwdDeriv_proj` theorem.

The current monad and candidate protocol make Lean's metavariable context part of the search state.
`Core.attemptTheorem` telescopes and unifies each theorem afresh, recursively assigns theorem
argument metavariables, and snapshots both `MetavarContext` and tactic state. Projection is more
expensive: `buildLeafProjection` constructs a primal function, tangent CLM, and nested
`HasTDerivAt` certificate for each selected path; `mkTDerivComp`, `mkTDerivProd`, and
`mkProjectionTheorem` then infer and constrain theorem applications with structural instances.
Finally, `Elab.finalize` closes the complete expression and `Decl.commit` infers and compares the
proof type again.

The phase profile in `ai/notes/FwdDerivBenchmarks.md` makes the priorities concrete:

| Case | Search | Final closure/type validation | Planning | Structural instances |
|---|---:|---:|---:|---:|
| projection-one-16 full | 3.259 s | 2.389 s | 0.662 s | included in planning |
| projection-one-16 synthetic | 3.507 s | 0.161 s | 0.667 s | 0.319 s |
| projection-sparse-16 full | 5.492 s | 4.353 s | 0.792 s | included in planning |
| projection-sparse-16 synthetic | 6.135 s | 0.286 s | 0.798 s | 0.338 s |

Thus full projection is dominated by final closure/type validation, while synthetic projection is
dominated by recursive search that still constructs and validates projection machinery. Planning is
only 0.66-0.80 s, including 0.32-0.34 s of structural instance work. Optimizing the structural
instance cache again cannot plausibly produce the desired order-of-magnitude improvement.

Left-mul-65 is a useful control: total recursive search is 0.62-0.69 s, database lookup is about
0.29 s, theorem application about 0.21 s, and full final validation 0.376 s. Database plus theorem
application therefore costs about 0.51 s. A precompiled rule IR is justified for warm latency, but
projection proof representation is the first-order problem.

## Performance contract

### User-visible target

The long-term target is hundreds-of-milliseconds warm tactic latency for representative inputs after
imports and reusable generated declarations are already present:

- projection-one-16 full: <= 500 ms tactic time;
- projection-sparse-16 full: <= 750 ms tactic time;
- projection-one/sparse-16 synthetic: <= 350 ms tactic time;
- left-mul-65 full: <= 500 ms tactic time;
- left-mul-65 synthetic or data-only: <= 300 ms tactic time.

These are warm targets, not fresh-process wall targets. The existing roughly 3.2 s startup/import
floor must not be charged to the tactic. A cold cache may spend up to 1.5 s generating and validating
a reusable projection declaration at dimension 16, provided the second use meets the warm target.

### Benchmark contract

Retain the existing four modes and source families in `benchmarks/FwdDeriv/run.py`:

- `full`: sound proof committed and normally kernel checked;
- `skip-kernel`: diagnostic only, identical generated term to `full`;
- `synthetic`: complete recipe validation, no retained proof, synthetic closure only for the tactic;
- `data`: same recipe/output semantics as synthetic, no declaration or goal commit.

Add an in-process warm suite because separate `lake env lean` processes cannot measure declaration
or compiled-rule reuse. Each warm case must run once to populate caches and then run at least five
times in the same environment; report median, p90, cold first use, cache hit/miss, generated
declaration count, recipe nodes, and realized proof DAG size. Continue the existing fresh-process
suite to catch import, environment, and declaration-generation regressions. Report tactic phase time
separately from wall time. Timing thresholds belong in an opt-in benchmark gate, not ordinary
correctness tests.

Semantics are part of the benchmark contract: full, synthetic, and data modes must produce
definitionally equal `ydy`; full and skip-kernel must choose the same recipe and generated
declaration; repeated warm runs must not add declarations or mutate outputs.

## Proposed layers

### 1. Recognition and reflection

Recognize the `HasFwdDeriv` declaration once and reflect its stable fields into `SymGoal`. Normalize
only enough to expose rule heads and structural forms. Do not zeta-expand user lets or unfold the
complete `xdx`; preserving sharing is a correctness-of-cost requirement.

Suggested data boundary:

```lean
structure SymGoal where
  scalar       : Expr
  fn           : SharedExpr
  point        : SharedExpr
  primal       : SharedExpr
  dualInput    : SharedExpr
  outputType   : SharedExpr
  localContext : ContextId
```

`SharedExpr` should be an interned node handle plus its already inferred type handle. It is not a
new untrusted expression language for all Lean terms: unsupported subterms remain opaque `Expr`
atoms. Reflection runs in `MetaM`; traversal, dependency analysis, matching, and memoization run on
handles afterward.

### 2. Pure planning and search

Search consumes `SymGoal`, precompiled rules, and projection descriptors. It returns `Solution`, a
tree/DAG of rule applications, output assignments, recursive children, and already solved external
obligations. It must not construct theorem applications, allocate theorem-binder metavariables, call
`inferType` per candidate, or mutate `MetavarContext`.

### 3. Recipe validation

Validate local invariants while creating each recipe node: arity, binder kinds, assignment-vector
coverage, output type, child goal types, and side-condition evidence. This phase may invoke narrowly
scoped `MetaM` services through an interface, but it returns immutable evidence handles and never
leaves search metavariables alive.

### 4. Realization and declaration reuse

Full mode lowers a validated recipe to a proof exactly once. Projection nodes preferably lower to a
call to a generated reusable declaration rather than rebuilding the nested certificate. Synthetic
and data modes stop after recipe validation. Final commit checks one small application type and
unifies the caller output transactionally.

## SymM and state discipline

Use the following shape:

```lean
abbrev SymM := ReaderT Context <| StateRefT State MetaM
```

This is deliberately `StateRefT`, not the current persistent `StateT`. The redesign seeks maximal
sharing and uses mutable intern tables, pointer caches, phase counters, and monotone memo tables.
Copying or restoring the complete symbolic state per candidate would defeat those properties.

`Context` contains configuration, the environment identity/revision observed at entry, compiled
rule-set handle, local-context lineage, discharger, and read-only generated-declaration registry.
`State` contains expression/type interners, pointer-keyed normalization/dependency caches, solution
memo tables, assignment-vector scratch storage, statistics, and recipe arena.

Important consequences:

- There is no automatic transaction rollback in `SymM`.
- Contexts are monotone. A child context extends a parent and receives a lineage token; it never
  removes or changes an existing local declaration.
- Cache entries carry the minimum context lineage at which they are valid. A result may be reused
  only in that lineage or a descendant, unless it is explicitly closed/context-free.
- Pointer equality is the fast path only after interning. Structural hashes and a final structural
  equality guard establish correctness when importing an `Expr` into the interner.
- Metavariable-bearing `Expr` values are never interned as stable keys. They must be instantiated and
  either closed or represented as scoped placeholders first.

Use explicit checkpoints only for small ephemeral fields such as the assignment vector and recipe
arena cursor. A failed candidate restores those cursors, not global interners, compiled rules,
statistics, or valid memo entries. Search errors should be values (`Reject`) rather than exceptions;
exceptions are reserved for resource limits and internal invariant failures.

## Normalized and shared expression contract

Normalization must be specified narrowly to avoid both accidental exponential expansion and cache
unsoundness.

1. Instantiate assigned metavariables at the `MetaM` boundary.
2. Strip metadata and normalize projections of explicit constructors.
3. Reduce only reducible wrappers required to expose `HasFwdDeriv`, `Prod`, literal `let`, lambda,
   and registered rule heads.
4. Preserve `letE` nodes and intern their type, value, and body; never zeta-reduce by default.
5. Eta-normalize only where the rule registration process already proves the eta variant equivalent.
6. Represent free variables by stable local-context slots, not raw pretty names.
7. Hash-cons application spines and product shapes. Equal normalized nodes have one handle within a
   run.
8. Store the inferred type handle with each node. Creating a node with a non-definitionally-equal
   second type is an invariant error.
9. Permit opaque atoms for syntax the compiler does not inspect. Their key is expression structure,
   universe levels, and local-context slots.
10. Never unfold typeclass instances during symbolic normalization.

The resulting contract is maximal sharing within a run, not global pointer stability across
environments. Persistent generated-declaration keys use canonical structural descriptors, never raw
pointer addresses.

## Precompiled rule IR

Replace registration of only `TheoremInfo` with compilation of each theorem into `BackwardRule`.
Compilation occurs in `Database.theoremEntry` after normal registration validation.

```lean
structure BackwardRule where
  name          : Name
  priority      : Nat
  order         : Nat
  pattern       : Pattern
  binders       : Array BinderPlan
  conclusion    : ConclusionPlan
  premises      : Array PremisePlan
  outputProgram : OutputProgram
  theoremTypeId : UInt64
```

`Pattern` is a precompiled matcher over normalized shared nodes. It contains constants, application
arity, product/projection structure, repeated-variable constraints, and wildcard slots. A
`BinderPlan` classifies each theorem binder once as fixed-from-goal, pattern assignment,
forward-derivative child, forall child, instance, auto-param, proposition, or generated output.
`ConclusionPlan` and `OutputProgram` describe how assignments produce child goals and `ydy` without
re-telescoping the theorem. `theoremTypeId` fingerprints the declaration type so stale compiled data
is rejected if the environment changes.

Keep `RefinedDiscrTree` initially as a coarse candidate index to reduce migration risk, but store
`BackwardRule` entries in it. The warm target requires eliminating repeated `forallMetaTelescope`,
fresh theorem metavariables, and conclusion `isDefEq` for candidates that a pure matcher can reject.
After measurements, replace the runtime refined tree only if its roughly 0.29 s left-mul-65 cost
remains material; a head-symbol/arity index over `Pattern` may be sufficient.

Registration must reject rules whose output cannot be represented by `OutputProgram` or mark them
`metaFallback`. Fallback rules retain the current application path and remain correct but are counted
separately. The go criterion for the IR is that all production rules in `Rules.lean` compile without
fallback, except deliberately broad composition if necessary in the first stage.

## Pure assignment-vector matching

Candidate matching uses a fixed-size `Array NodeId` plus an initialized bitset. Pattern variables
refer to integer slots assigned at registration. Matching is a pure recursive/iterative operation:

- an unassigned slot receives the candidate node;
- an assigned slot requires pointer equality, falling back to structural equality only for imported
  opaque atoms;
- constants, arity, and binder structure compare directly;
- no `Expr` metavariable is created;
- no assignment escapes a rejected candidate;
- rollback resets only slots listed in the candidate's write log.

After a pattern match, execute the precompiled output and premise programs over the assignment
vector. Structural `isDefEqS` should handle only the small set of equations the reflected language
permits: identical handles, alpha-equivalent binders, reducible wrapper aliases, explicit product
projection reductions, and registered eta forms. Anything outside that relation is not guessed: it
crosses into one explicit `MetaM.isDefEq` obligation and is recorded in the recipe. This keeps the
fast path pure without silently weakening Lean definitional equality.

## Solution tree and proof realization

Suggested recipe nodes are:

```lean
inductive SolutionNode where
  | identity
  | constant (zeroEvidence : EvidenceId)
  | rule (rule : RuleId) (assignments : AssignmentSlice)
      (children : Array SolutionId) (evidence : Array EvidenceId)
  | projection (projection : ProductProjectionId) (child : SolutionId)
  | leadingLet (value : NodeId) (valueChild bodyChild : SolutionId)
  | leadingPi (indexType : TypeId) (body : SolutionId)

structure Solution where
  goal       : GoalId
  output     : NodeId
  node       : SolutionNode
  outputType : TypeId
```

Recipes form a DAG through `SolutionId`, allowing repeated left-multiplication and balanced
subexpressions to reuse one solution without copying proof expressions. A successful memo entry is a
solution ID; failures are cached only when rejection is context-stable.

Splitting realization is recommended for three measured reasons:

- synthetic projection currently spends 3.507 s/6.135 s in recursive search even though it retains
  no proof, showing that proof machinery contaminates search;
- full projection then spends another 2.389 s/4.353 s closing and validating the retained term;
- left-mul success-cache behavior already showed that separating proofless validated output from
  proof payloads can remove duplicate recursion.

The split is safe only under these constraints:

- A recipe is not “proof found later.” It identifies a registered theorem or structural theorem,
  complete assignments, all recursive recipes, and all external evidence.
- Recipe construction verifies output and child types against reflected theorem plans.
- Realization is total for every validated recipe constructor. Failure is an internal compiler bug,
  not ordinary backtracking.
- Full mode performs one final `inferType`/`isDefEq` on the compact root application before commit.
- Synthetic remains explicitly unsound as a tactic because it closes with `sorry`; data mode remains
  sound as computation because it modifies no declaration or goal.

Do not first implement a mode that computes only `ydy` and reruns search to build a proof. That would
duplicate work, permit rule-choice drift, and make the cache semantics harder to reason about.

## Reflected `ProductProjection`

### Mathematical requirement

Projection needs parallel primal and tangent interpretations. For a product context the point type
`X` and tangent type `TX` are related by torsor instances but need not be definitionally equal.
Therefore the primal projection is not itself a continuous linear map and must not be coerced or
pretended to be one.

Reflect a product shape once and interpret the same mask twice:

```lean
inductive ProductShape
  | leaf (primal tangent : Type)
  | prod (left right : ProductShape)

structure ProductProjection (𝕜 : Type*) (shape : ProductShape) (mask : SelectionMask shape) where
  PrimalIn  : Type
  TangentIn : Type
  PrimalOut : Type
  TangentOut : Type
  primal    : PrimalIn → PrimalOut
  tangent   : TangentIn →L[𝕜] TangentOut
```

In production Lean, `ProductShape` should likely live in `Type`/`Type u` with typed leaf
descriptors rather than the pseudocode's universe-erasing `Type`. `SelectionMask` must be nonempty
and preserve source order. The reflected object should also expose interpreters for constructing the
selected right-associated primal and tangent product values.

The one correctness theorem should have the shape:

```lean
theorem ProductProjection.hasTDerivAt
    (p : ProductProjection 𝕜 shape mask)
    (x : p.PrimalIn) :
    HasTDerivAt p.primal p.tangent x
```

Its proof is by induction on the typed shape/mask, using identity, `fst`/`snd`, composition, and
product derivative lemmas internally. This proof is compiled once in the library or once per
generated specialization, not reconstructed by the tactic for every leaf path.

Then the projection bridge should consume the reflected object directly:

```lean
theorem hasFwdDeriv_productProjection
    (p : ProductProjection 𝕜 shape mask)
    (hg : HasFwdDeriv 𝕜 g (p.primal x) e
      (p.primal xdx.1, p.tangent xdx.2) ydy)
    (hf : f = fun z => g (p.primal z)) :
    HasFwdDeriv 𝕜 f x e xdx ydy
```

The exact theorem may retain the existing separate point equality if required by current callers,
but there should be one projection correctness theorem exposed to the tactic. The theorem must make
the primal/tangent distinction explicit and derive the `HasTDerivAt` certificate from
`p.hasTDerivAt`; the tactic must not assemble `mkTDerivComp` and `mkTDerivProd` chains.

### Reflected API

At meta level, use a compact descriptor:

```lean
structure ReflectedProductProjection where
  shape       : ProductShapeId
  mask        : BitArray
  primalType  : TypeId
  tangentType : TypeId
  outputPrimalType  : TypeId
  outputTangentType : TypeId
  declaration : Name
```

Reflection validates that primal and tangent trees have the same product topology while allowing
different leaf types. It resolves required structural instances once and stores their canonical
parameter positions. Applying a projection is then a small declaration application plus selected
arguments, rather than a large nested proof expression.

## Reusable generated declaration cache

Generated declarations fit the requested reuse model and directly reduce final proof size. The
cache key must be structural and environment-safe:

```text
ProjectionDeclKey =
  schema version
  + Lean/compiler version
  + scalar type descriptor
  + primal product shape and leaf types
  + tangent product shape and leaf types
  + ordered nonempty mask
  + required class/instance types
  + selected instance implementation identities
  + transparency/configuration version
```

Do not key by points, tangent values, free-variable IDs, raw `Expr` pointers, or local instance
values. Generate a declaration universally quantified over runtime points and, where possible, over
leaf types and class instances. If selected local instances affect definitional equality, make them
explicit declaration parameters and key by their types and parameter positions. Closed global
instances may be keyed by declaration name and universe instantiation.

Use an environment extension mapping `ProjectionDeclKey` to generated declaration name and a
fingerprint of its type. Environment safety rules:

- Lookups use the current environment extension only; no process-global cache crosses unrelated
  environments.
- Before reuse, verify the declaration exists and its type fingerprint matches the current schema.
- Add the declaration and cache entry atomically through the command/tactic environment API. A
  failed generation must add neither.
- Names derive from a stable key hash plus a schema namespace, for example
  `_fwdDeriv.projection.v1.<hash>`, with collision resolution by full key comparison.
- Never mutate an existing declaration. A theorem/API change increments the schema version and
  generates a new name.
- A tactic context in which environment modification is unavailable may use an in-memory recipe and
  library theorem fallback, but it must not claim a persistent cache hit.
- Parallel requests for the same key recheck the environment after generation and accept the
  already-added equivalent declaration rather than producing divergent names.

The generated declaration should package the specialized `ProductProjection`, its correctness
theorem, and preferably the `hasFwdDeriv_productProjection` bridge as one reusable theorem whose
application is small. Measure two variants in the first experiment: a generated projection
certificate called by the existing bridge, and a generated complete bridge theorem. Keep the latter
only if it materially reduces closure/validation without excessive cold generation cost.

## MetaM boundaries

Keep `MetaM` calls at explicit compiler boundaries:

| Boundary | Allowed work |
|---|---|
| recognition | `whnf` the goal head, instantiate assigned metavariables, infer stable field types |
| reflection/import | infer each unique node type once, map fvars to context slots, normalize approved wrappers |
| rule registration | telescope and validate theorem once, compile `Pattern`/`BackwardRule` |
| obligation solving | typeclass synthesis, local proof lookup, discharger calls; results become evidence handles |
| projection generation | elaborate/check one generated declaration on a cache miss |
| realization | instantiate a known theorem plan or generated declaration from a validated recipe |
| final commit | close universe metavariables, one root type check, output unification, goal assignment |

The pure core must not call `inferType`, `whnf`, `isDefEq`, `synthInstance`, or allocate Lean
metavariables. Structural `isDefEqS` is part of the reflected core and is intentionally weaker than
Lean's full `isDefEq`; uncertain cases become explicit obligations rather than hidden calls.

## Transaction strategy

The current implementation assumes failed candidates can restore both `MetavarContext` and full
`StateT` state. `SymM` does not provide that automatically.

Use three transaction levels:

1. **Pure candidate checkpoint:** save assignment write-log length and recipe arena cursor. Rejection
   truncates those two structures. Interners, compiled patterns, timing, and context-stable caches are
   monotone and remain.
2. **Meta obligation sandbox:** each fallback `isDefEq`, typeclass, auto-param, or discharger attempt
   runs under `saveState`/`restoreState`. On success, instantiate and close the resulting evidence
   before returning it to `SymM`; on failure restore all meta state. Do not cache evidence containing
   unresolved metavariables.
3. **Commit transaction:** retain `Decl.commit`'s caller-output and proof assignment transaction.
   Generated environment declarations use a separate atomic add protocol because `MetaM` state
   rollback does not remove environment declarations.

Statistics should count attempted work even when a candidate rejects. This differs from current
`StateT` rollback, which loses some recursive counters, and produces more useful profiles.

## Full and synthetic semantics

Full mode:

- compiles/loads rules;
- produces and validates a recipe;
- realizes the recipe or applies a generated declaration;
- closes all expression and universe metavariables;
- checks the root proof against the expected `HasFwdDeriv` proposition;
- transactionally unifies `ydy` and assigns the proof.

Synthetic tactic mode:

- runs the same reflection, matching, child recursion, side-condition solving, and recipe validation;
- computes the same `ydy` and diagnostic recipe fingerprint;
- does not realize proof expressions or generate a declaration solely for proof retention;
- closes the goal with synthetic `sorry` and remains loudly profiling-only/unsound.

Data mode:

- has the same recipe/output semantics as synthetic;
- neither assigns a goal nor adds a `sorry` or environment declaration;
- may report that full realization would require a projection declaration cache miss.

“Validated” in synthetic/data mode means that all registered-rule plans, reflected type equations,
recursive recipes, typeclasses, and side conditions succeeded. It does not mean Lean kernel-checked a
proof term that was intentionally never materialized. Tests and documentation must preserve this
distinction.

## Phase instrumentation

Replace nested aggregate names with non-overlapping phases and explicit counts:

- `recognize`;
- `reflectImport`;
- `normalizeIntern`;
- `dependencyAnalyze`;
- `ruleIndexLookup`;
- `patternMatch`;
- `recipeBuild`;
- `metaObligations`, subdivided into `typeclass`, `defEq`, `discharger`, and `autoParam`;
- `projectionReflect`;
- `projectionDeclLookup`;
- `projectionDeclGenerate`;
- `recipeRealize`;
- `rootClose`;
- `rootTypeCheck`;
- `goalCommit`;
- `dagSizing`.

Record calls, elapsed nanoseconds, cache hits/misses, unique normalized nodes, pointer-equality hits,
structural-equality fallbacks, assignment writes/rollbacks, recipe nodes/reuse hits, compiled/fallback
rules, generated declaration bytes, and root proof DAG size. Keep timing disabled at zero overhead
apart from one configuration branch. Parent totals may be reported, but benchmark analysis should use
non-overlapping leaf phases to avoid attributing planning work twice.

The immediate proof of success is not only lower wall time: projection synthetic should show near
zero `recipeRealize`, full should show a small `rootTypeCheck`, and warm projection should show a
`projectionDeclLookup` hit with no `projectionDeclGenerate`.

## Staged migration

Every stage has an independent feature flag or separate entry point, runs the existing correctness
suite, and can be reverted without changing persisted user data.

### Stage 0: benchmark contract and phase cleanup

Changes:

- update `benchmarks/FwdDeriv/run.py` with an in-process warm suite and cold/warm cache columns;
- update `benchmarks/FwdDeriv/README.md` with warm methodology;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Types.lean` with non-overlapping counters;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Elab.lean` to report them;
- update `ai/notes/FwdDerivBenchmarks.md` with baseline warm results.

No semantic changes. Go if warm measurements are repeatable enough that median phase totals vary by
less than 20% across five runs. Stop and stabilize the harness otherwise.

### Stage 1: typed projection theorem and generated-declaration experiment

Changes:

- add `NumLeanAD/AD/ProductProjection.lean` with typed primal/tangent shape, mask, interpreter, and
  one `ProductProjection.hasTDerivAt` theorem;
- update `NumLeanAD/AD/HasFwdDeriv.lean` with `hasFwdDeriv_productProjection` or move the bridge into
  `ProductProjection.lean` if that avoids an import cycle;
- add `NumLeanAD/Meta/Tactic/FwdDeriv/ProjectionDecl.lean` for keying, environment extension, generation,
  and lookup;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Projection.lean` behind `Config.generatedProjection` to apply the
  generated theorem instead of `buildLeafProjection`/`mkTDerivComp`/`mkTDerivProd`;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Types.lean` with the flag and cache counters;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/ProjectionTest.lean` and
  `NumLeanAD/Meta/Tactic/FwdDeriv/CorrectnessTest.lean`;
- update `NumLeanAD/Meta/Tactic/FwdDeriv.lean` imports only if the new module is not reached through
  `Elab.lean`.

Benchmark old and new paths in the same binary. Go if warm projection-16 full improves by at least
2x, final closure/type validation falls below 1.0 s for one and 1.5 s for sparse, generated root proof
DAG size falls by at least 50%, and cold generation is <= 1.5 s. Stop if theorem applications remain
large, cache keys depend on local values, or full/synthetic outputs diverge.

### Stage 2: shared expression substrate and `SymM`

Changes:

- add `NumLeanAD/Meta/Tactic/FwdDeriv/Sym.lean` with `NodeId`, interners, normalized import, context
  lineage, `ReaderT Context (StateRefT State MetaM)`, and explicit checkpoints;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Types.lean` to separate legacy and symbolic state during the
  migration;
- add `NumLeanAD/Meta/Tactic/FwdDeriv/SymTest.lean`;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Dependency.lean` with a reflected dependency path behind
  `Config.symbolicCore`;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Elab.lean` to initialize `SymM` and emit sharing metrics.

Do not change rule search yet. Go if normalized output remains definitionally equal in every
correctness fixture, nested lets remain shared, repeated-node pointer-hit rate exceeds 80% on
left-mul-65/balanced-32, and reflection plus dependency time is <= 100 ms warm. Stop for any cache
reuse across incompatible contexts or metavariable-bearing stable key.

### Stage 3: precompiled `Pattern`/`BackwardRule`

Changes:

- add `NumLeanAD/Meta/Tactic/FwdDeriv/Pattern.lean`;
- add `NumLeanAD/Meta/Tactic/FwdDeriv/BackwardRule.lean`;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Database.lean` to compile and store rules in its environment
  extension;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/DatabaseTest.lean` and
  `NumLeanAD/Meta/Tactic/FwdDeriv/RulesTest.lean`;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Rules.lean` only if registrations need explicit annotations;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Core.lean` to select legacy or compiled lookup/application by
  configuration.

Go if every production rule compiles (composition may temporarily use a measured fallback), rule
choice matches the legacy path, and left-mul-65 database plus candidate application drops from about
0.51 s to <= 200 ms warm. Stop if registration accepts a rule whose output program cannot be
validated or if fallback frequency exceeds 5% in representative benchmarks.

### Stage 4: pure recipe search

Changes:

- add `NumLeanAD/Meta/Tactic/FwdDeriv/Solution.lean` with recipe arena and output programs;
- add `NumLeanAD/Meta/Tactic/FwdDeriv/Search.lean` with assignment-vector matching, memoization, explicit
  checkpoints, and stable rejection values;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Structural.lean` to emit recipe nodes for let/Pi;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Projection.lean` to emit a projection recipe reference;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Core.lean` to adapt legacy `Result` callers to a realized recipe;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/CoreTest.lean`,
  `NumLeanAD/Meta/Tactic/FwdDeriv/StructuralTest.lean`, and
  `NumLeanAD/Meta/Tactic/FwdDeriv/CorrectnessTest.lean`.

Go if legacy and symbolic paths choose equivalent outputs/rules on all fixtures, synthetic performs
zero proof realization, left-mul-65 recursive search is <= 250 ms warm, and projection-16 recipe
search excluding declaration generation is <= 200 ms. Stop if ordinary candidate rejection can
leave a MetaM assignment or if recipe realization can fail after recipe validation.

### Stage 5: one-shot realization and default switch

Changes:

- add `NumLeanAD/Meta/Tactic/FwdDeriv/Realize.lean`;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Decl.lean` so finalization accepts a realized root and performs
  exactly one root validation;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Elab.lean` for final full/synthetic/data semantics;
- update `NumLeanAD/Meta/Tactic/FwdDeriv/Core.lean` to make symbolic search the default and retain the
  legacy path behind a temporary flag;
- update all tests under `NumLeanAD/Meta/Tactic/FwdDeriv/*Test.lean` and
  `benchmarks/FwdDeriv/run.py`.

Go if all soundness tests pass, warm targets are met or projection is at least 5x faster with no
phase above 500 ms, and the fresh-process suite has no >20% regression outside import noise. Keep
the legacy flag for one release/benchmark cycle, then remove it in a separate revertible change.

### Stage 6: cleanup and optional index replacement

Changes:

- remove legacy search/projection certificate code from `Core.lean`, `Projection.lean`, and
  `Types.lean`;
- update `Database.lean` only if measurements justify replacing `RefinedDiscrTree` with a simpler
  compiled index;
- consolidate tests and update `ai/notes/FwdDerivBenchmarks.md`.

Do not replace the index merely for architectural purity. Go only if rule lookup remains above 100 ms
warm or profiling shows allocation in `RefinedDiscrTree`; otherwise retain it.

## Correctness tests

Retain every current test and add the following groups.

### Product projection mathematics

- primal and tangent leaf types differ while product topology matches;
- one-leaf, contiguous, sparse, first, last, and all-but-one masks;
- dimensions 1, 2, 8, 16, and 32;
- rejected empty mask and mismatched primal/tangent topology;
- `ProductProjection.hasTDerivAt` typechecks without tactic-generated nested certificates;
- the bridge theorem reproduces explicit expected `ydy` values.

### Recipe and matcher

- compiled pattern matching agrees with legacy theorem unification on every registered rule;
- repeated pattern variables reject unequal nodes;
- assignment vectors are clean after rejection;
- side-condition, typeclass, forall-recursive, local-assumption, auto-param, and broad fallback rules;
- cyclic search, depth, and step limits;
- identical subgoals reuse one solution ID;
- leading lets remain visible in output and are not duplicated;
- realization of every accepted recipe has exactly the expected root type.

### Context and cache safety

- sibling local contexts cannot reuse context-bound evidence;
- descendants can reuse parent-safe normalized nodes and closed solutions;
- changed local instances produce a distinct projection key or explicit declaration parameters;
- equal shape/mask/types/instances hit the generated declaration cache;
- changed mask, tangent leaf type, scalar type, selected instance implementation, or schema version
  misses;
- environment lacking the cached declaration cannot reuse a process-global entry;
- declaration type fingerprint mismatch is rejected;
- two requests for the same generated declaration add at most one equivalent declaration.

### Mode equivalence

- full, skip-kernel, synthetic, and data yield definitionally equal outputs and the same diagnostic
  recipe fingerprint; exact equality additionally compares structural reports and outputs because
  fingerprints can collide and are not cache keys or security identities;
- synthetic/data contain no realized proof and do not generate a declaration only needed by full;
- data does not modify the environment;
- a synthetic run cannot satisfy a later full request from a proofless cache entry;
- full root proof has no expression or universe metavariables and is accepted by normal kernel
  checking.

## Performance hypotheses and gates

| Hypothesis | Measurement | Go threshold | Stop/reconsider threshold |
|---|---|---:|---:|
| Generated projection theorem removes the closure tail | projection-16 full `rootClose + rootTypeCheck` | <= 1.0 s one, <= 1.5 s sparse in Stage 1; <= 250 ms warm finally | < 2x full speedup or proof DAG reduction < 50% |
| Recipe split removes proof work from synthetic search | projection-16 synthetic `recipeRealize` and total tactic | realization = 0; <= 350 ms warm | proof construction appears in synthetic or speedup < 3x |
| Precompiled IR removes repeated theorem elaboration | left-mul-65 lookup + match + recipe | <= 200 ms Stage 3; <= 100 ms finally | remains > 350 ms |
| Assignment matching is effectively pure | `MetaM` calls during candidate matching | zero on compiled rules | any untracked mvar mutation |
| Maximal sharing controls repeated expressions | unique nodes and solution reuse | balanced-32 retains logarithmic distinct solutions; >80% pointer fast-path hits | node count scales with duplicated syntax rather than DAG |
| Generated declarations provide requested reuse | second projection with same key | no generation; >= 5x generation-phase reduction | duplicate declarations or unsafe cross-environment hit |
| Structural instances cease to dominate | projection-16 obligation phase | <= 100 ms warm | remains > 300 ms after declaration specialization |
| Whole redesign reaches user latency goal | warm suite median | targets in Performance contract | no representative case below 1 s after Stage 5 |

If Stage 1 removes most projection cost, continue with Stages 2-5 primarily for left-mul and general
warm latency. If Stage 1 does not reduce final validation despite a small root application, inspect
whether generated declaration bodies are being unfolded by transparency or copied into the proof;
do not proceed to a broad SymM rewrite until that representation problem is understood.

## First experiment

Implement only the Stage 1 vertical slice behind `generatedProjection := false` by default:

1. Define typed product shape/mask data with separate primal and tangent leaf types.
2. Prove one generic `ProductProjection.hasTDerivAt` theorem and one `HasFwdDeriv` bridge.
3. Generate a dimension-16 shape/mask specialization in an environment extension, parameterized by
   scalar/type/instance arguments and runtime point/tangent values.
4. Make the existing `Projection.dispatchStructural` call the generated bridge while leaving
   dependency analysis, recursive child search, `FwdDerivM`, rule database, and commit unchanged.
5. Compare cold first use and warm second use for projection-one-16 and projection-sparse-16 in full
   and synthetic modes. Also rerun left-mul-65 as a non-projection control.

This experiment isolates the highest measured costs with limited production surface. It tests the
hard mathematical issue, the declaration-cache safety model, and whether Lean treats the generated
theorem application as compact during final validation. A successful result de-risks the complete
recipe architecture; a failure supplies specific evidence before replacing the search monad.

## Concrete parallel implementation plan (post-`ProductProjection`, Lean 4.30)

This section supersedes the earlier Stage 2 proposal to add a private `NodeId` interner under the
legacy `FwdDeriv` tree. `NumLeanAD/AD/ProductProjection.lean` and the reflected path in
`NumLeanAD/Meta/Tactic/FwdDeriv/Projection.lean` now exist. The next experiment must be a parallel tactic,
not a flag, fallback, or mutation of legacy `FwdDerivM`, `Core.synthesize`, `Dependency`, `Projection`,
or `Elab`.

### Public surface and ownership

Use the module prefix `NumLeanAD.Meta.Tactic.FwdDerivSym` and namespace
`NumLean.Tactic.FwdDerivSym`. The only user-facing import is:

```lean
import NumLeanAD.Meta.Tactic.FwdDerivSym
```

It exposes exactly the independent syntax (the existing `optConfig` grammar may be reused, but not
legacy `Config`):

```lean
fwd_deriv_sym (profile := true)       -- tactic
#fwd_deriv_sym (profile := true) <HasFwdDeriv proposition> -- command
```

Declare syntax names `fwdDerivSym` and `fwdDerivSymCommand`. The implemented config supports
profiling and bounded search controls and rejects legacy proof-mode keys. `fwd_deriv_sym` requires
one goal, realizes and root-checks a complete proof, then commits it transactionally.
`#fwd_deriv_sym` realizes and root-checks the same proof and restores caller state without committing
the goal or output. Neither entry point uses `sorry` or a proofless validation path. Do not import
`NumLeanAD.Meta.Tactic.FwdDeriv` from the new umbrella and do not add the new umbrella to the legacy one.

The finalized S5 implementation intentionally supports only the families proven by
`S5CoverageTest.lean`; registration alone is not a support claim:

| Registered rule/family | S5 status |
|---|---|
| `prod`, `fst`, `snd`, `add`, `sub`, `mul`, `inner`, `norm_sq`, `smul_const`, `apply` | full tactic realization, exact root check, and commit tested |
| `smul_prod_search`, `smul_search` | full tactic realization, exact root check, and commit tested |
| base `smul` | superseded by the higher-priority `smul_search` recipe for the covered syntax |
| `neg` | unsupported; exact production result is `patternMismatch` |
| `const_smul` | unsupported for captured-left scalar syntax; exact production result is `patternMismatch` |
| `norm` | unsupported; derivative map binder 14 is undetermined, and the rule additionally needs external derivative proposition evidence |
| `sum`, `sum_search` | unsupported; forall-recursive premise binder 18 is not implemented |
| `comp` | unsupported; hidden intermediate/data binder 2 is undetermined before recursive premises can be formed |

Structural identity, structural constant, and the explicit-product projection bridge have separate
full realization/commit probes. `S5CoverageTest.lean` also checks that its table exactly equals the
registered rule set, so adding a registration requires adding either a successful full probe or a
precise expected rejection. All Sym tests are imported by `NumLeanAD.Meta.Tactic.FwdDerivSym.Test` and the
default `NumLeanADTests` Lake target.

The theorem attribute remains `@[fwd_deriv]`. Reuse registration data through a new read-only public
query in the existing leaf module `NumLeanAD/Meta/Tactic/FwdDeriv/Database.lean` (for example
`registeredTheorems : CoreM (Array TheoremInfo)`, in priority/order order). S1/S2 may inspect these
records but must not call `lookupM`, alter `databaseExt`, compile a second registration extension, or
run legacy candidate search. This is the sole planned edit to legacy production code and belongs to
S2, not S1; if strict zero-production-edit isolation is required, defer rule enumeration to S3.

### Use Lean's `SymM`, do not wrap or duplicate it

Import `Lean.Meta.Sym` and use `Lean.Meta.Sym.SymM` directly. In particular use
`Sym.shareCommon` for a complete imported expression, `Sym.shareCommonInc`/`Sym.share` only for a
small expression built from already shared children, `Sym.ExprPtr` as pointer-map keys, and
`Sym.isSameExpr` only after sharing. Run one request with `SymM.run`; do not define another
`ReaderT ... (StateRefT ... MetaM)`, `NodeId`, hash-cons table, or expression arena.

Register one domain extension at initialization:

```lean
structure DomainState where
  nextContext       : Nat := 0
  contexts          : Array ContextLineage := #[]
  dependencies      : PHashMap (Sym.ExprPtr × ContextId) DependencyAnalysis := {}
  reflectedGoals    : PHashMap Sym.ExprPtr ReflectedGoal := {}
  recipes           : Array OutputRecipe := #[]
  sharingChecks     : SharingStats := {}

initialize domainExt : Sym.SymExtension DomainState ←
  Sym.registerSymExtension (pure {})
```

Access it only with `domainExt.getState` and `domainExt.modifyState`. Lean's `Sym.Context` remains
Lean-owned; tactic configuration and read-only request inputs are explicit function arguments or
immutable fields copied into `DomainState` at request start. Do not modify `Sym.State`, especially
`share`, `inferType`, `maxFVar`, or `extensions`, directly.

### S1 data and APIs

Place the following minimal types in `NumLeanAD/Meta/Tactic/FwdDerivSym/Types.lean`:

```lean
structure Config where profile : Bool := false
structure ContextId where index : Nat
structure ContextLineage where
  parent? : Option ContextId
  maxFVar? : Option FVarId
structure SharedTerm where
  expr : Expr                 -- guaranteed maximally shared
  type : Expr                 -- guaranteed maximally shared
structure ReflectedGoal where
  target scalar fn x y xdx outputType : SharedTerm
  outputMVar : MVarId
  context : ContextId
structure ProductContext where
  root : SharedTerm
  leaves : Array SharedTerm   -- nonempty, source order
  leafIds : Array FVarId
structure DependencyAnalysis where
  bits : Array Bool
  kind : DependencyKind
inductive OutputRecipe where
  | pending (goal : ReflectedGoal) (context : ProductContext)
```

`SharedTerm` is a contract wrapper, not an interner or stable ID. Equality/cache identity is
`Sym.ExprPtr` over its `expr`; types are cached by Lean's `Sym.inferType` and shared before storage.
`ReflectedGoal.target` is the shared, fully applied `HasFwdDeriv` proposition containing the original
unassigned output metavariable; the six stable fields are recognized from it. No metavariable may
occur in stable fields except that designated output occurrence. `OutputRecipe.pending` is an
intentional typed stub: S2 proves preprocessing and product reflection can feed later search without
claiming a solution.

APIs and contracts:

```lean
def preprocess (goal : MVarId) (config : Config) : MetaM Preprocessed
-- MetaM: enter goal context; instantiate assigned mvars; recognize HasFwdDeriv;
-- verify one unassigned generated output mvar; consume metadata; perform only reducible head
-- exposure needed for recognition; reject every other unresolved expr/level mvar.

def reflect (p : Preprocessed) : Sym.SymM ReflectedGoal
-- shareCommon each imported root, use Sym.inferType once per shared root, share returned types,
-- allocate a lineage record, and preserve letE (no zeta) and typeclass terms (no unfolding).

def reflectProductContext (x : SharedTerm) : Sym.SymM ProductContext
-- flatten only explicit right-associated Prod.mk; every non-final left and final leaf is a distinct
-- fvar; product-valued fvars remain leaves; reject empty, duplicate, or malformed contexts.

def dependencies (ctx : ProductContext) (term : SharedTerm) : Sym.SymM DependencyAnalysis
-- traverse the already shared DAG, reject mvars, and cache by (ExprPtr term.expr, ctx.context/root
-- identity); leaves are matched by FVarId, never names or structural Expr hashing.

def stageS2 (p : Preprocessed) : Sym.SymM OutputRecipe
-- reflect goal/context, analyze y, return .pending.
```

`Preprocessed` is MetaM-only and must not escape with live temporary metavariables. Preprocessing may
use `instantiateMVars`, `whnf` at reducible transparency, `inferType`, and local-context inspection;
it must not zeta-reduce `xdx`/`y`, synthesize instances, assign the output, or invoke theorem search.
`MetaM` is otherwise crossed only through documented `Sym` operations. A tactic request snapshots the
caller metavariable context before preprocessing and restores it on every S1/S2 failure; successful
S1/S2 is observationally read-only.

Context lineage is monotone: allocate a root from the goal local context; an eventual child may only
append declarations and records `parent?`. Reuse context-bound cache data only when its owner is the
same context or an ancestor. S1/S2 need only `isAncestor`; no sibling reuse and no context removal.
Closed terms may use a distinguished root-independent owner later. `maxFVar?` records the newest
visible declaration as an audit check; rely on public `Sym.getMaxFVar?` behavior rather than reading
Lean's internal cache.

### Maximal-sharing and pointer-key acceptance checks

After `reflect`, recursively audit every stored `SharedTerm`: re-running `shareCommon` must return a
root pointer satisfying `Sym.isSameExpr`; repeated structurally equal subterms in the fixture must
have the same pointer. Cache lookup is permitted only with `Sym.ExprPtr` produced after that audit.
Never construct keys with `mkApp`, raw `Expr` hash maps, points, or pretty names. Add debug counters
for imported roots, visited DAG nodes, repeated nodes, pointer hits, and failed audits. A debug audit
failure is an internal error, not a fallback to legacy code.

The product descriptor deliberately reuses the mathematics already in
`NumLeanAD/AD/ProductProjection.lean`: `ProductContext` records parallel point leaves now; S2 also
reflects tangent leaves by projecting `xdx.2`, checks identical product topology, and records a
nonempty ordered mask. A later lowering module will build `NumLean.ProductSpace.of/prod` and
`NumLean.ProductProjection.id/fst/snd/comp/prodMk`; S1/S2 must not duplicate those mathematical
structures or construct a derivative certificate.

### Exact files, imports, and compile order

1. Existing leaves: `NumLeanAD/AD/HasFwdDeriv.lean`, then
   `NumLeanAD/AD/ProductProjection.lean`.
2. `NumLeanAD/Meta/Tactic/FwdDerivSym/Types.lean`: imports `Lean.Meta.Sym` and
   `NumLeanAD.AD.ProductProjection`; owns config, extension state, reflected records, and recipe stub.
3. `NumLeanAD/Meta/Tactic/FwdDerivSym/Preprocess.lean`: imports `Types`; the only ordinary `MetaM`
   recognition boundary.
4. `NumLeanAD/Meta/Tactic/FwdDerivSym/Reflect.lean`: imports `Preprocess`; sharing, lineage, and reflected
   goal.
5. `NumLeanAD/Meta/Tactic/FwdDerivSym/Dependency.lean`: imports `Reflect`; pointer-keyed DAG traversal.
6. `NumLeanAD/Meta/Tactic/FwdDerivSym/ProductContext.lean`: imports `Dependency`; context/tangent topology,
   mask, and `ProductProjection` lowering descriptor (not a proof).
7. Optional S2 read-only adapter `NumLeanAD/Meta/Tactic/FwdDerivSym/Rules.lean`: imports
   `NumLeanAD.Meta.Tactic.FwdDeriv.Database` and `ProductContext`; no reverse import is allowed.
8. `NumLeanAD/Meta/Tactic/FwdDerivSym/Elab.lean`: imports `ProductContext` (and `Rules` only when added);
   owns both new elaborators.
9. `NumLeanAD/Meta/Tactic/FwdDerivSym.lean`: imports only `FwdDerivSym.Elab`.
10. Tests compile afterward and separately:
    `NumLeanAD/Meta/Tactic/FwdDerivSym/PreprocessTest.lean`, `ReflectTest.lean`,
    `DependencyTest.lean`, `ProductContextTest.lean`, and `ElabTest.lean`; each imports the narrow
    module under test, while end-to-end syntax tests import `NumLeanAD.Meta.Tactic.FwdDerivSym`.

This direction prevents cycles: the new implementation points down to AD mathematics and, optionally,
sideways to the legacy database leaf; no AD, legacy database, legacy umbrella, or legacy test imports
any `FwdDerivSym` module. Tests comparing tactics import both umbrellas in a test-only
`NumLeanAD/Meta/Tactic/FwdDerivSym/ComparisonTest.lean`.

Benchmarks live in a new `benchmarks/FwdDerivSym/` directory with their own `run.py`, `README.md`, and
sources importing only `NumLeanAD.Meta.Tactic.FwdDerivSym`. Do not add `fwd_deriv_sym` cases to the legacy
runner during S1/S2. A separate comparison script may invoke both runners/processes; this keeps import
cost and initialization attributable and proves the symbolic module is not reached by legacy imports.

### S1/S2 acceptance gates

**S1 (boundary and reflection):** all new modules through `Reflect.lean` compile on pinned Lean
4.30.0; importing the legacy umbrella does not initialize `domainExt`; malformed/non-`HasFwdDeriv`
goals and non-generated outputs are rejected; successful preprocessing leaves environment, goal, and
metavariable assignments unchanged; stored terms/types contain no unsupported mvars; explicit lets
remain; every sharing audit passes; same shared roots yield pointer hits; sibling lineage reuse is
rejected and descendant reuse is accepted. No legacy search/projection function appears in the import
or runtime call graph.

**S2 (dependencies/product/recipe stub):** exact dependency bits agree with current
`DependencyTest` fixtures for singleton/right-associated contexts; cache keys are audited
`ExprPtr + ContextId`; duplicate/malformed/empty contexts and topology mismatches fail; point/tangent
leaf types may differ; masks are nonempty and source ordered; descriptors map directly to existing
`ProductProjection` combinators; `#fwd_deriv_sym` is environment/read-only and deterministic;
`fwd_deriv_sym` fails without closing the goal; theorem registrations, if exposed, have identical
name/priority/order and no legacy lookup/search state changes. Warm reflection plus dependency analysis
is <= 100 ms for projection-16 and balanced-32, with >= 80% pointer hits on repeated-node fixtures.

### Lean 4.30 API availability/risk

The supported import is `Lean.Meta.Sym`, which publicly re-exports `SymM`, `SymM.run`,
`SymExtension`, `registerSymExtension`, extension accessors, `shareCommon`, `shareCommonInc`,
`ExprPtr`, `isSameExpr`, symbolic `inferType`, and max-fvar utilities. `Sym.Context` is constructible but fixed to Lean's fields; there is no public `SymM.run` variant
returning `Sym.State` and no context-extension mechanism,
and the `SymExtension` constructor/id, global extension registry, `mkSharedExprs`, and raw extension
cast/access implementations are private or opaque. Do not depend on them. `Sym.State.share` and the
`AlphaShareCommon` implementation are implementation state, even though source declarations are
visible through public modules; direct access is not a supported interning API. `Lean.Meta.Sym.Offset`
is not re-exported by `Lean.Meta.Sym` and is unnecessary. If a required operation cannot be expressed
with the umbrella's APIs above, stop and document the gap rather than importing an internal source
module or cloning its interner.
