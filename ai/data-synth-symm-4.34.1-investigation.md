# Reimplementing `data_synth` with Lean 4.34.1 `SymM`

Investigation date: 2026-10-02. Status: source investigation, executable API probes, and proposed implementation plan. The synthesis engine described below is not implemented by this report.

**Execution decision (2026-10-02):** Tomáš selected NumLeanAD as the implementation host, with the upgrade to Lean 4.34.1 as the first phase and substantial retirement of failed attempts permitted. The authoritative execution sequence is now [notes/data_synth_symm_plan.md](notes/data_synth_symm_plan.md), registered in PersonalManager. This supersedes the standalone-package/integration-host recommendations below; the technical findings remain applicable. The plan makes the separate property-name/body index explicit.

## Executive summary

**Recommendation:** implement `data_synth` as a theorem-guided, proof-producing transformation of shared open expressions, with one append-only program arena in a long-lived `Lean.Meta.Sym.SymM` invocation.

Keep three concepts separate:

1. **Physical local context:** the declarations under which expressions are well-typed; persistent declarations only accumulate.
2. **Lexical scope:** where a binding or assumption belongs in the eventual lambda/let expression.
3. **Differentiation frame:** the independent formal inputs of the particular function being differentiated, its ordered domain layout, and its calculus structures.

The central representation should be an open function body plus a frame/scope identifier. The output should be emitted incrementally into the arena. Reconstructing an entire function or let telescope should be an explicit, cached boundary operation.

The second investigation changes or sharpens several points from the preliminary discussion:

- **The stock discrimination tree does not index inside lambdas.** Two different non-eta-reducible lambda bodies receive the same `Key.other` key. Merely replacing SciLean's refined tree with `Sym.insertPattern` on whole functions would lose useful discrimination.
- **Stock Miller unification is not a matcher for arbitrary already-open bodies.** Its abstraction path requires arguments introduced during the current structural equality call. We need an explicit capture mechanism for the fast path, or closed-lambda matching at a compatibility boundary.
- **An evaluation let-variable must not become an independent proof variable merely by changing metadata.** Give the independent variable a fresh value-free `cdecl`; retain a separate map to its evaluation value.
- **Preserve the raw output template before pattern preprocessing.** `mkPatternFromDeclWithKey` normally zeta-reduces the whole theorem type. Its `zetaReduceLHSOnly` option specially handles `Eq`/`Iff`, not arbitrary synthesis relations.
- **`shareCommon` is not ANF normalization.** It restores sharing and some representation invariants; it preserves let syntax. `isDefEqS`, on the other hand, rejects raw `letE` terms when they reach structural comparison.
- **A mixed, scope-aware closer is essential.** `mkLambdaFVarsS` turns even let declarations into lambdas and, in the installed 4.34.1, fails the dependent-domain closure probe described below.
- **Metavariable rollback and arena growth need separate ownership.** Do not restore an old `MetaM`/`SymM` snapshot across persistent arena appends, or retain cache entries involving discarded metavariables.

The recommended first milestone is a small standalone 4.34.1 core proving ordinary toy transformation theorems, including nested output lambdas and lets. Then integrate SciLean's derivative rules. This tests the difficult infrastructure before a library migration or a broad AD rewrite.

## Scope and evidence

### Sources inspected

| Source | Inspected revision/version | Relevant facts |
|---|---|---|
| `~/Documents/SciLean` | HEAD `3fca0edea2fa904ecfca7a5df34c0c75b8d3dc28` | `lean-toolchain` is `v4.28.0-rc1`; inspected working-tree `DataSynth` implementation and AD rules/tests |
| `~/Documents/NumLeanAD` | HEAD `156457c5df5b74300d760b5dd4968ca4651a399a` | `lean-toolchain` is `v4.30.0`; existing `FwdDerivSym` provides useful prior work |
| Installed Lean | **4.34.1**, commit `5045d0056413266e57c625dcd7c365b10e377c52` | Examined its actual installed sources and ran its binary explicitly |

Both repositories contain unrelated working-tree changes. Revision identifiers identify the baseline; the investigation used the visible source files. This report and the accompanying probe do not migrate either project's toolchain.

References `[S…]`, `[L…]`, and `[N…]` below are resolved in the source index at the end. Conclusions labeled as design recommendations are proposals, not claims about existing implementation behavior.

### Executed investigation

The supporting file is [notes/DataSynthSymmProbe.lean](notes/DataSynthSymmProbe.lean). From the NumLeanAD root:

```bash
lean +leanprover/lean4:v4.34.1 --version
lean +leanprover/lean4:v4.34.1 ai/notes/DataSynthSymmProbe.lean
```

The probe imports only Lean, so it does not require rebuilding NumLeanAD or SciLean under a different compiler. It completed with **21 passing assertions**. Several assertions intentionally record limitations of the installed API; they are not desirable-behavior tests for the proposed engine.

| Experiment | Observed result |
|---|---|
| Raw relation theorem with a let in the output | The raw type retains the let; standard pattern compilation removes it |
| `zetaReduceLHSOnly := true` on the same relation | Still removes the output let |
| Equality theorem with a let on its RHS | `mkEqPatternFromDecl` preserves the RHS let |
| Addition-body and multiplication-body lambda patterns | Both have `#[Key.other]`; a lambda query retrieves both |
| `shareCommon` on an abbreviation and a kernel projection | Expands the reducible alias and folds the kernel projection |
| `shareCommon` on a let expression | Keeps the let and satisfies `checkMaxShared` |
| `isDefEqS` on that let versus its expansion | Throws for raw let syntax, also with `zetaDelta := false` |
| Local let `y := Nat.succ x` | Opaque with `zetaDelta := false`, unfolds with `true` |
| A metavariable predating `y` assigned directly to `y` | Structural unification rejects capture when local-let unfolding is disabled |
| Closing a let fvar with `mkLambdaFVarsS` | Produces a lambda, whereas configured `Meta.mkLetFVars` produces a let |
| Generalizing a proof that relied on a let value | The generalized term does not have the independently quantified target type |
| Higher-order constraint requiring `?f := fun x => x + x` | Fails for a pre-existing open `x`; succeeds when comparing closed enclosing lambdas |
| Structurally matching a theorem with a missing instance | Returns a match with one `unresolvedInsts` entry; `BackwardRule.apply` rejects it |
| Closing `#[α, x]`, with `α : Type` and `x : α` | `mkLambdaFVarsS` leaves the original `α` free in the later domain; `Meta.mkLambdaFVars` closes it |

The first version of the higher-order probe used `?f x = Nat.succ x`, which succeeds by ordinary application decomposition. The revised probe uses a body that actually requires abstraction. Thus the finding is specifically about higher-order capture, not a claim that all open applications fail to unify.

No end-to-end replacement, performance benchmark, or full SciLean build was run. Potential performance improvements below are motivated by representation and source inspection, not measured speedups.

## Current SciLean implementation

### The public problem is more general than differentiation

`DataSynthDecl` records a relation name, arity, an array of output positions, and an optional distinguished function input `[S1]`. A goal is represented as a lambda over outputs, and a result contains synthesized output expressions plus a witness/proof `[S2]`.

The registration code does not enforce that every registered relation is `Prop`-valued: that check is commented out. A generic replacement should preserve the actual relation/witness type instead of baking in proof irrelevance for all synthesized witnesses. Multiple outputs and relations with no distinguished function input also belong to the API.

### Main processing path

| Existing mechanism | Source | Consequence for a redesign |
|---|---|---|
| Fresh output metavariables through `Goal.mkFreshProofGoal` | `[S2]` | Replace persistent goal identity with stable known inputs and explicit output slots |
| Refined discrimination tree, masked output indexing, candidate priority sorting | `[S4]`, `[S3]` | Preserve output masking and priorities; measure candidate selectivity before replacing the tree |
| `forallMetaTelescope`, full `isDefEq`, recursive argument synthesis | `[S3]` | Precompile binder roles and solve a dependency worklist rather than telescope each candidate repeatedly |
| `FunData` containing `lctx`, instances, leading lets, input fvars, body | `[S2]` | Retain the useful open-body idea, but move persistent context ownership into one arena |
| `toExpr`, `toExprCurry1`, repeated context switching | `[S2]`, `[S3]` | Materialize closed functions only at explicit proof/matching boundaries |
| `normalizeCore`: beta reduction, let floating, pair splitting, projection reduction, dead-let elimination | `[S3]` | Perform these incrementally in the output builder wherever possible |
| `Result.normalize`/`Result.congr`, including equality transport | `[S2]`, `[S3]` | Avoid equality transport for purely definitional output changes; retain certificates for propositional rewrites |
| Local assumptions, quantified recursive premises, typeclasses, `autoParam`, discharger | `[S3]` | These are compatibility requirements, not optional details of an arithmetic-only engine |

The current successful-result cache is keyed by `Goal`. `failedCache` is populated in the inspected implementation, but the search paths do not consult it. Likewise, the configuration/state contain step-limit fields without corresponding enforcement in the inspected main loop. The rewrite should implement explicit, tested work limits and context-aware failure caching rather than copy these fields as if they already provided those behaviors.

### Structural AD rules matter

`HasRevFDeriv.comp_rule` and `let_rule` show why a purely pointwise output transformer is insufficient `[S5]`:

- Composition synthesizes derivative functions and nests pullbacks in output lambdas.
- The general let rule differentiates the continuation with domain `Y × X`, independently of the original `X` input of the bound computation.
- It can switch the recursive relation: the `HasRevFDeriv` let rule asks for a `HasRevFDerivUpdate` result for the bound computation.
- Pi rules introduce indexed families of premises and output folds.

The new engine must retain full function-level certificates. Equality of two expressions at one current evaluation point is not a replacement for a theorem about derivatives of the corresponding functions.

The existing tests contain leading lets, let aliases, nested Pi binders, local derivative hypotheses, quantified local hypotheses, repeated calls, and nested reverse-mode output lets `[S6]`. Some assertions check exact pretty-printed output; semantic equivalence and output-format compatibility must be tracked separately.

### Relevant prior work in NumLeanAD

`FwdDerivSym` already has binder-role metadata, exact calculus-structure descriptors, pointer-memoized dependency analysis, candidate transactions, and a shared proof-recipe arena `[N1–N4]`. These are useful sources of reusable code and tests.

It is not already the requested generic append-only implementation:

- Production matching uses compiled full relation patterns and fresh candidate output metavariables.
- Leading-let handling reconstructs lambda expressions.
- Candidate transactions restore both `MetaM` and `SymM` state.
- Dependency analysis in `Dependency.lean` treats designated fvars as leaves; it does not follow arbitrary local let definitions.
- The README documents bounded support and missing forall-recursive/`autoParam` cases.

The older `ai/notes/FwdDerivSymMRedesign.md` is explicitly historical and targets 4.30. Its old proofless-mode discussion and recommendation against an upgrade do not govern this 4.34.1 investigation.

## Lean 4.34.1 capabilities and constraints

### What sharing guarantees—and what it does not

`SymM` is a `ReaderT`/`StateRefT` layer over `MetaM`. It owns the alpha-sharing table and pointer-keyed caches, but the local context still lives in the `MetaM` reader `[L1]`.

Use:

- `shareCommon` at ingress from arbitrary `MetaM`/elaborator results;
- `shareCommonInc` / `share` for a small number of new nodes around already-shared children;
- `Sym.Internal` constructors behind a small trusted builder interface;
- sharing-aware replacement/instantiation for transformations of shared terms;
- `checkMaxShared` in debugging and focused tests.

In 4.34.1, checked sharing also attempts to unfold reducible constants and fold kernel projections. Already-admitted nodes are not rechecked. The internal constructors and unchecked sharing APIs can bypass these repairs; using them requires preserving the normalization invariants oneself `[L1, L2]`.

Hash-consing is alpha-oriented, not full definitional-equality canonicalization. It does not identify arbitrary semantically equivalent computations, open bodies whose fvars have different identities, or all equivalent instances. Keep binder names and formatting preferences outside semantic identity where needed.

Two forms of sharing are necessary:

1. **Expression DAG sharing** for cheap pointer comparison and memoized metaprogramming.
2. **Explicit program lets** for intended reuse in the generated code.

One does not automatically provide the other.

### Stable contexts and stable terms

`preprocessLCtx` removes holes and internalizes declaration types/values. Perform any such compaction once on entry, before persistent caches depend on declaration indices `[L3]`.

`getMaxFVar?` uses declaration indices and accounts for a metavariable's possible dependencies via the last declaration in its context. The actual `mayAssign` implementation compares maximum declaration indices `[L4, L5]`. This shortcut relies on the contexts having the expected compatible-prefix discipline; it is not a general lexical-scope check.

Lean's own binder comparison and simplifiers can create temporary extended contexts and close their results. The requirement for this design is that **persistent program declarations** form a single monotonically growing sequence and no temporary binder escapes its boundary. It is unnecessary to replace every internal scoped operation in Lean.

Reserve the word **stable** for a term with no unresolved expression or universe metavariables, normalized according to the operation that consumes it, shared in the current table, and well-scoped in its owner. A stable term may contain legitimate free variables.

### The matcher has a narrower input language

Pattern compilation preprocesses types. Matching is structural, with special handling for proof/instance arguments and deferred higher-order constraints `[L5, L6]`.

Important restrictions:

- Kernel projections must be represented as projection function applications.
- Raw `letE` is not supported by structural equality; opening a let into a local declaration is a different operation from leaving a `letE` inside a matched term.
- `zetaDelta := false` controls unfolding of local let fvars. It does not make raw lets supported.
- `match?` does not assign target expression metavariables, but it still creates matcher-local metavariables and performs instance/type-related work. It is not a pure, allocation-free matcher.
- `MatchUnifyResult.unresolvedInsts` must be discharged before using its arguments in a theorem application.
- `mkPatternFromDecl` does not require its stored pattern to be maximally shared in the target's current table. Target and retained generated expressions do require the appropriate sharing discipline.

### Whole-function indexing is too coarse

`Pattern.mkDiscrTreeKeys` descends through applications and foralls. Lambda-headed terms go to `Key.other`; their bodies are not indexed `[L7]`. Consequently, an index on `HasRevFDeriv K (fun x => ...) _` cannot distinguish many primitive operations using this tree alone.

Use a separate open-body structural key. Retain a coarse bucket for genuinely generic rules and do not let a coarse filter exclude a theorem that the exact matcher could apply.

### Higher-order matching needs an explicit decision

The Miller check requires pairwise distinct argument fvars whose declaration indices are at least the local-context size recorded when `isDefEqS` starts `[L5]`.

For an input opened earlier by our arena:

```text
Nat.add (?f x) x  =?=  Nat.add (Nat.add x x) x
```

the stock abstraction path cannot solve `?f` by abstracting that pre-existing `x`. Comparing the enclosing lambdas introduces fresh binders during comparison and does solve it. This is confirmed by the probe.

Thus “open every lambda once, then directly call `Pattern.match?` on all bodies” is not a complete design. The fast path needs captures represented as open closures with an explicit allowed-formal-variable set. Generic lambda matching remains a cached boundary operation until that fragment is compiled.

### Closure API limitations

`abstractFVars` assumes unresolved metavariables cannot later acquire dependencies on the fvars being abstracted, and assumes an ordering condition on the supplied variables. It skips metavariable nodes. The generic `MetaM` closure APIs do extra metavariable-dependency work that the `S` variants intentionally omit `[L8, L11]`.

`mkLambdaFVarsS` always creates lambdas. It does not preserve `ldecl` definitions as lets.

There is also a concrete dependent-domain problem in the installed implementation:

```text
context: α : Type, x : α
operation: Sym.mkLambdaFVarsS #[α, x] x
observed: later binder domain still refers to the original free α
```

The implementation calls `abstractFVarsRange decl.type i xs` for the binder domain; the observed behavior is reproduced by the probe. Do not use this function as a general dependent-telescope closer without a fix or a restricted precondition. A custom mixed closer needs its own dependent-type tests regardless.

### `DSimp` is useful but does not supply the arena

`Sym.DSimp` performs definitional simplification without proof terms. Reductions such as beta, selected local-let unfolding, and projection reduction are available as simprocs; default traversal alone does not imply all reductions are enabled `[L9]`.

Its let traversal introduces locals using scoped `withLetDecl` and reconstructs lets using `Meta.mkLetFVars`. It does not implement a persistent append-only builder or general ANF scheduling. Re-share imported results before relying on pointer-keyed caches. `Sym.Simp` also leaves dependent lets alone in its ordinary let handler `[L10]`.

## Proposed architecture

### Data ownership

Use one long-lived `SymM` run for the synthesis invocation, with a builder state that owns the latest persistent context. The following is schematic, not a proposed drop-in Lean declaration:

```lean
structure Arena where
  lctx          : LocalContext
  scopes        : ScopeTable
  declarations  : Array DeclInfo
  -- Latest physical context; types/values are stable shared expressions.

structure FunctionView where
  frame         : FrameId
  scope         : ScopeId
  body          : Expr
  -- Open, shared body. No private LocalContext snapshot.

structure DiffFrame where
  formals       : Array Expr
  domainLayout  : DomainLayout
  structures    : CalculusStructures
  -- Independent cdecl inputs, ordered domain, exact type/instance data.

structure EvaluationEnv where
  frame         : FrameId
  arguments     : Array Expr
  -- Values at which a formal function/output closure is evaluated.

structure SynthResult where
  outputs       : Array OpenOutput
  certificate   : CertificateRef
```

The generic engine's goal contains the relation schema, known arguments, output slots, relevant scope, and optional function view. A differentiation frame is an AD-specific extension of the generic input-view machinery.

### Builder contract

Expose a narrow API:

```text
appendFormal(type, owner)          -> fresh value-free shared fvar
appendLet(type, value, owner)      -> fresh shared let fvar
emit(program, evaluationEnv)       -> open output fragment
close(scope, fragment, boundary)  -> shared closed-over-scope Expr
certify(rule, arguments, children) -> certificate reference
```

Every persistent declaration extends the latest arena context. `withArenaContext` should install that context for operations; an operation that appends declarations must re-enter the updated reader before subsequent type/variable queries. Merely updating a state field does not update the current `MetaM` reader.

Invariants:

1. No persistent declaration is cleared, reverted, renumbered, or given a different value.
2. Types and values of persistent declarations contain no unresolved metavariables.
3. Every stored `Expr` is shared in the current arena's `SymM` table.
4. Logical scope is checked independently of physical membership in `lctx`.
5. All abstractable differentiation inputs are value-free formal declarations.
6. Mutable theorem argument assignments stay in candidate-local state.
7. Final output and certificate are closed into the original goal context before assignment.

### Scope ownership and visibility

Record a scope tree with binder owners and an ordered list of emitted definitions per scope. A variable is logically available only in its owner or descendants, unless it has been explicitly closed into a function/value usable outside that scope.

A closed child scope stays physically present in the arena. It must not make its assumptions or instances usable in siblings. Therefore:

- local-theorem lookup uses a scope-filtered index;
- active local instances are selected from the logical scope, not simply every instance ever appended;
- returned data, types, and proofs are checked for forbidden captures, transitively through local definition dependencies;
- boundary calls to ordinary tactics must use an audited scoped interface and return a closed/stable certificate, not silently exploit unrelated arena locals.

The max-fvar optimization cannot enforce this semantic distinction. In particular, finalization is not “abstract every declaration after the initial context index.” Many of those declarations belong to siblings or abandoned candidates.

## Matching and rule compilation

### Compile a relation schema, then compile each theorem

The relation schema contains argument roles and dependent-output ordering. For multiple outputs, retain the telescope of output types and their dependencies, not just an untyped list of expressions. If an input's type depends on an unresolved output, schedule the dependency explicitly or report that schema as unsupported by the initial fragment.

Each compiled rule should contain:

- original theorem name, level parameters, priority, and deterministic tie-breaking order;
- binder types, roles, and dependency graph;
- a coarse body-head/arity index and a more precise key where available;
- exact matching information and capture restrictions;
- **original let-preserving output templates**;
- recursive premise plans, including relation changes and leading forall binders;
- proof-application argument order;
- explicit eligibility/unsupported-shape information.

Extract outputs from the raw theorem type before beta/zeta-oriented pattern preprocessing. Keep universe renaming and binder numbering synchronized between the raw template and compiled pattern. Do not rely on the callback of `mkPatternFromDeclWithKey` to recover a raw output after preprocessing has already erased its lets.

For generic matching, construct a well-typed output-erased relation pattern with compiler-managed output slots. Do not obtain one by deleting arbitrary application arguments or editing bvar indices without rebuilding the corresponding telescope and masks.

### Two matching paths with one certificate contract

**Fast path:** compiled first-order body structure and explicitly represented higher-order captures.

- Rigid symbols, arities, types, and formal-input positions identify the operation.
- A constant parameter capture must be independent of the frame inputs it is not permitted to use.
- A function capture is an open body plus ordered formal inputs and an allowed capture set.
- Recursive premise inputs are derived from these captures directly.
- The output program consumes the capture environment without a close/reopen round trip.

**Generic compatibility path:** precompiled `Sym.Pattern` plus a cached closed function/relation view. Normalize that matching view to the matcher's required language, while preserving the program/output representation separately.

Both paths ultimately apply the original theorem with checked argument types and discharged premises. A match is a proposal for those arguments, not a proof by itself. Preserve all relevant instance/type constraints; ignoring instances in a coarse index is not permission to change the calculus structures.

A body key should start with relation, structural case, and body head/arity. More detailed keys can use types and argument shapes. Unknown-head and generic rules need fallback buckets so retrieval remains complete for the supported fragment.

### Premise scheduling

Replace one left-to-right synthesis pass with a dependency worklist:

1. Record assignments determined by the input match.
2. Solve ready recursive synthesis premises and obtain their outputs/certificates.
3. Retry instances and other binders whose dependencies are now determined.
4. Discharge propositions/`autoParam` premises at supported boundaries.
5. Continue until every required binder is solved or no progress remains.

An instance that is unresolved during the first match may become determined after a recursive output is known. Treat `unresolvedInsts` as an obligation to resolve before certification, rather than silently accepting it or always declaring the entire rule permanently inapplicable.

Index local synthesis hypotheses once per logical-scope extension, including leading quantified hypotheses. Do not rescan the complete physical arena for every goal.

## Incremental construction and let normalization

### Normalize while importing/emitting

Use an ANF-like representation: computations are shared expressions or named definitions, and references use fvars. Each rhs is normalized before the corresponding binding is appended.

For example:

```lean
let y :=
  let a := A x
  B a
C y
```

becomes an emission sequence in the same lexical scope:

```text
a := A x
y := B a
result := C y
```

There is no need to move a raw `letE` across another binder with de Bruijn lifting.

An importer should carry a **binder environment** while walking the original shared syntax. At a let it resolves the immediate type and rhs, appends a declaration, extends the environment, and continues with the original remaining body. Repeatedly calling `instantiate1` on the entire remaining let-chain would retain quadratic traversal even if every result were hash-consed.

Memoization for this traversal must include the substitution environment, not just the expression pointer. The same bvar-containing template under two environments denotes different expressions.

### Local simplifications

- Alias values can redirect a slot/reference to an existing atom.
- Constructor projections can resolve immediately from known constructor fields.
- An unknown pair-producing computation gets one binding and shared field projections.
- Output-template lambdas can be interpreted as open closures; consuming them with known arguments extends an environment rather than building and beta-reducing a large application.
- Small definitional reductions can use `DSimp` simprocs or dedicated shared constructors.
- Propositional/algebraic simplifications require equality evidence and should be an explicit later pass or certified local rewrite.

Use CSE keys that include the actual normalized rhs, its type where needed, and admissible scope/environment. Reusing a lambda-body computation outside its owner because its pointer matches would be a scope error. Restrict the first implementation to same-scope/ancestor-safe reuse.

### Nested output functions

For reverse mode:

```lean
fun x =>
  let y := g x
  (y, fun dy =>
    let dx := pullback x dy
    dx)
```

the `dx` definition belongs to the `dy` scope. A globally increasing physical declaration index does not allow placing `dx` before that lambda. Similarly, no binding should be hoisted out of a branch or callback merely because it is pure and physically available.

Preserve lexical ownership initially. Add legal hoisting only after checking transitive dependencies in values, types, and required evidence. Dependent pairs and dependent lets need their own rules; ordinary `Prod` field splitting is not a general dependent-pair transformation.

### Close once per boundary, not once per emitted binding

Closing a mixed scope should:

1. Compute reachable owned bindings, including dependencies from types and certificate types.
2. Close nested scopes and preserve captures from their ancestors.
3. Construct an fvar-to-position map for the chosen telescope.
4. Abstract each binding's type/value relative to the **earlier** bindings in scope at that position, and abstract the final body relative to the full telescope.
5. Emit `let`, lambda, or forall nodes according to declaration role, using shared constructors.
6. Verify that only permitted external fvars remain and cache the result for that scope/root/boundary.

For `n` binders, the final body maps binder `j` to `n - 1 - j`; the type/value of binder `i` maps an earlier binder `j < i` to `i - 1 - j`, with the usual additional offset under nested binders. This distinction is essential for dependent domains.

Do not implement closure by abstracting the entire ever-growing suffix once for every let. `Sym.replaceS` provides a shared traversal with `(ExprPtr, binder offset)` memoization; extend the key with the closure/substitution environment where relevant `[L12]`.

This is a cost-design target, not a proof of linear complexity. Closing the same function under many different frames, and theorem signatures that repeatedly require large closed functions, can still cause substantial work. Instrument those boundaries.

## Differentiation contexts

### Separate formal differentiation from evaluation

For:

```lean
fun x =>
  let y := g x
  h y x
```

represent at least these objects:

```text
source frame:       x̂ : X                         (cdecl)
bound computation: g x̂
continuation frame: ŷ : Y, x̂₂ : X                 (cdecls)
continuation body: h ŷ x̂₂
evaluation:         x : X; y := g x                (actual program values)
continuation env:   ŷ ↦ y, x̂₂ ↦ x
```

Fresh continuation formals make independence explicit. Their relation to the actual values is expressed by an evaluation/substitution environment, not by assigning let values to the formals themselves.

The distinction is necessary even with `zetaDelta := false`: ordinary type checking, instance synthesis, a discharger, or a proof supplied by another API can exploit the definition of a let-variable. The probe demonstrates that abstracting a proof dependent on that definition as if the variable were arbitrary does not preserve the intended statement.

As an analytic example, differentiating `let y := x²; y*x` requires the continuation's partials in independent `(y,x)` and then the chain rule. Treating `y` as both `x²` and an independent variable in the same proof frame would confuse those two operations.

### Two dependency analyses

Maintain separate analyses:

1. **Lexical support:** all fvars needed for well-scoping, transitively through declaration types and definitions, including proofs and instances as appropriate.
2. **AD dependence:** which independent formal coordinates affect the computational body in a specific differentiation frame.

For AD dependence:

```text
active formal             -> singleton bit
fixed parameter           -> empty bitset
definition in this view   -> dependencies of its rhs
application               -> union of relevant child dependencies
```

Dependency propagation through a definition is valid only in the view that treats it as a definition. Crossing into an independent continuation frame uses fresh formals and a new cache identity. A simple syntactic fvar scan is insufficient for an ANF graph: the body may mention only `y`, while `y` depends on `x` through several definitions.

Do not infer differentiation support for dependent families merely from a conservative free-variable occurrence analysis. Differentiating a type/index-dependent family needs an appropriate mathematical rule, not just a bitset.

Cache AD dependence by shared expression, frame, and substitution/view identity when the expression has not already been materialized in that view. Cache transitive support separately. The arena's `maxFVar` cache is not a replacement for either analysis.

### Domain layouts and additional binders

A frame records an ordered product/domain layout, not merely a set of fvars. Domain restriction needs projections and embeddings with the exact scalar, tangent, point, normed-space, adjoint/torsor structures expected by the relation. Reuse the lessons of NumLeanAD's exact-structure product descriptors `[N2]`.

For `fun x i => body x i`, `i` is normally a lexical parameter and `x` is the differentiation input. It enters a nested scope without automatically becoming an active AD coordinate. Pi rules discharge a family of derivative premises with that distinction intact.

The tangent/cotangent parameters introduced in generated forward/reverse code also belong to output scopes, not automatically to the original active-input frame. Higher-order differentiation creates a new frame explicitly.

## Proof construction, search, and cache validity

### Output and certificate grow together

Associate each accepted transformation with a certificate node containing its original theorem, stable argument values/closures, recursive certificate references, side-condition proofs, and normalized outputs. The output is emitted as soon as a solved node is available; a global search-complete phase is not required before any code can be built.

The certificate can be a shared theorem application immediately, or a small recipe when function closure is best delayed. This is an implementation scheduling choice. Every accepted public result must eventually contain the full witness/proof with the exact requested relation type.

Existing composition/let theorems require function-valued arguments. Therefore some abstraction is unavoidable with those theorem signatures. Cache function closure by view/frame and proof boundary; do not promise zero abstraction throughout the implementation.

Beta, zeta, ordinary constructor projection, and valid let reassociation are definitional transformations. Their output can be checked against the raw theorem output at certification boundaries without wrapping every recursive result in `Eq.mp`. For algebraic simplifications that are only propositionally valid, retain an equality certificate and transport the relation witness correctly.

The final output and witness are closed into the original goal context before assigning caller metavariables. A metavariable created before the arena extension cannot be assigned a raw expression containing later program fvars. `Sym.introCore` demonstrates delayed assignment for binder introduction, but it does not supply a general solution for arbitrary emitted graphs `[L13]`.

### Search without undoing the program arena

Adopt an explicit distinction between persistent arena operations and speculative matching operations:

- A matching trial operates against the current context and may allocate temporary theorem metavariables.
- Before leaving the trial, export stable assignments and an explicit binder-slot/obligation plan. Unresolved relationships must be represented by compiler-managed slots/templates, not raw metavariables whose declarations will be discarded.
- A trial that snapshots state must restore its `MetaM` and relevant `SymM` state together, and **must not append persistent declarations during that snapshot interval**.
- Re-internalize surviving expressions into the main sharing table after such a boundary.
- Solve/export recursive nodes and emit their stable results between these trial boundaries.
- If a parent candidate later fails, already-accepted stable child nodes can remain in the arena; abandoned nodes are simply unreachable from the final result. Do not erase their local declarations.

This is a proposed protocol requiring implementation and tests. Converting partially solved matcher arguments into a slot graph is real work; `Pattern.match?` does not provide it automatically. Start with the simplest fragment that can export a stable plan, then extend it for recursive outputs and forall premises.

`withNewMCtxDepth` is not merely a read-only flag: its implementation restores the saved metavariable context on exit `[L11]`. Retaining expressions or pointer-cache entries containing its temporary metavariables after exit is invalid. Likewise, do not use an outer recursive `saveState`/restore around work that has appended to the persistent arena.

At the public tactic boundary, failure can restore the complete invocation state and discard the entire arena. This does not require rewinding a live arena during internal search.

### Cache keys and lifetime

| Cache | Required identity/invalidation considerations |
|---|---|
| Compiled global rules | Environment/rule-set generation, relation schema, compiler version/options; no invocation-local fvars/mvars |
| Local rules | Logical owner scope and visible hypothesis generation |
| Candidate retrieval | Stable matching view plus rule-set identity; priority order is deterministic |
| AD dependencies | Expression pointer, differentiation frame, and view/substitution identity |
| Lexical support | Stable expression plus immutable declaration graph |
| Emission/CSE | Template/rhs, substitution environment, type and allowed owner scope |
| Successful synthesis | All known relation arguments, frame, output constraints if any, exact structures, relevant hypothesis/rule/config identity; validate result visibility |
| Failed synthesis | At least the same identities, plus changing hypothesis/instance availability and resource-limit policy; do not cache a timeout as permanent impossibility |
| Closed expressions | Scope/root, boundary, ordered binder environment, normalization policy |

Do not use expression pointer alone for computations depending on active variables, binder environments, or mutable assignments. A larger physical context does not necessarily make a previously failed search still fail: a new local theorem or instance may solve it.

Built-in `SymM` caches also have assumptions. Avoid feeding assignment-sensitive, non-stable terms into long-lived application caches and then treating the results as permanent. Matching's temporary mvars and proof-state rollback should stay within the audited trial boundary.

## Implementation plan

### P0 — Establish a 4.34.1 harness and compatibility inventory

**Deliverables**

- An isolated Lean 4.34.1 package/harness for the reusable core, initially importing only Lean.
- Preserve the accompanying API probes, adding desired-behavior regression tests as the builder is implemented.
- Inventory relation schemas, lambda rules, general rules, local/forall premises, and user-facing adapters from SciLean.
- Identify a 4.34.1-compatible dependency set for eventual SciLean integration. The current SciLean and NumLeanAD toolchains cannot simply import 4.34.1 oleans.
- Select representative legacy outputs and full-proof fixtures; record their original toolchain and execution status.

**Exit criterion:** reproducible version-pinned harness, agreed initial rule fragment, and explicit integration prerequisites. No performance claims are required at this stage.

### P1 — Implement sharing, the arena, scopes, and mixed closure

Suggested modules: `DataSynthSym/Shared.lean`, `Arena.lean`, `Scope.lean`, `Close.lean`.

**Deliverables**

- Checked ingress and trusted shared constructors.
- Append-only persistent declarations and current-context execution wrappers.
- Logical scope ownership, support analysis, and active local-instance selection.
- Binder-environment-based import/emission of nested lets and lambdas.
- A mixed closer that handles dependent types, preserves lets, and rejects unresolved-mvar escape.
- Same-scope aliases, simple constructor projections, and dead-binding selection at closure.

**Exit criterion:** round-trip and ordinary kernel-checked examples for nested lets, nested output lambdas, dependent binder domains, and forbidden sibling captures. Long let chains must not instantiate/abstract the whole suffix at every step. Verify maximal sharing and append-only declaration indices in debug tests.

This phase comes before relying on `mkLambdaFVarsS`, generic `DSimp`, or a stock backward tactic for output construction.

### P2 — Compile relation schemas and rules

Suggested modules: `Schema.lean`, `Rule.lean`, `Compile.lean`, `Index.lean`.

**Deliverables**

- Preserve output templates before preprocessing; synchronized binder/universe numbering.
- Binder-role/dependency plans and recursive relation recognition.
- Output-masked generic patterns and a separate body-head/arity index.
- A narrow first-order body matcher with explicit independence checks.
- Cached closed-function `Sym.Pattern` matching as a compatibility mechanism.
- An audited matching-trial boundary returning stable assignments/slot plans.

**Exit criterion:** correct candidate selection and original-theorem reconstruction for toy relations with multiple outputs, hidden instances, constants versus varying captures, and let-bearing output templates. Register many unrelated lambda-body rules and show lookup does not attempt all of them.

### P3 — Build the first complete synthesis slice

Suggested modules: `Goal.lean`, `Search.lean`, `Emit.lean`, `Certificate.lean`.

**Deliverables**

- Dependency worklist for rule arguments and recursive output slots.
- Incremental emission and shared certificate nodes.
- Identity/constant/application/product-like rules, composition, and general lets in the toy relation harness.
- Exact result-type checking and final closure/assignment.
- Failure/cycle/resource-limit diagnostics and invocation rollback.

**Exit criterion:** full kernel-accepted proofs for a chain of lets, a reused subcomputation, and a result with a nested lambda capturing earlier computations. A failed parent candidate must leave no escaping scratch mvars or invalid references; subsequent candidates must still work.

### P4 — Add differentiation frames and the SciLean AD bridge

Suggested modules: `FunctionView.lean`, `Dependency.lean`, `AD/Frame.lean`, `AD/Structural.lean`; adapters under `SciLean/Tactic/DataSynthSym/` after toolchain alignment.

**Deliverables**

- Separate formal cdecls and evaluation environments.
- AD dependence over ANF definitions, distinct from lexical support.
- Ordered product-domain layouts and exact calculus structures.
- Adapters for existing `HasFwdFDeriv`, `HasRevFDeriv`, and update-rule structural cases, starting with the registered rules actually supported by the initial fragment.
- General let decomposition using independent continuation inputs and the existing theorem certificates.
- Incremental reverse output with nested pullback scopes.

**Exit criterion:** full proofs and semantically equivalent outputs for identity, constants, arithmetic, products, composition, `let y := g x; h y x`, leading constant lets, and domain restriction. Include both direct and indirect dependence through let aliases. Measure proof closure/type checking along with synthesis.

### P5 — Complete generic integration and higher-order premises

**Deliverables**

- Pi/forall-recursive premises with scoped parameter formals.
- Local derivative hypotheses and quantified local hypotheses.
- Typeclass retry after recursive outputs, `autoParam`, and user dischargers.
- Generic relations without a function input and dependent multi-output schemas within a documented supported fragment.
- Attribute/registry integration and tactic, conv, simproc, `def_data_synth`/`abbrev_data_synth` adapters.
- Propositional normalization hooks with explicit equality evidence.

**Exit criterion:** a feature matrix against the current public `data_synth` interfaces and selected SciLean tests. Output-format changes in `#guard_msgs` are reviewed separately from semantic/proof equivalence. Unsupported cases have explicit reasons rather than silently changing differentiation semantics.

### P6 — Optimize based on measured costs

**Deliverables**

- Compile frequently used higher-order captures into open-closure matching, reducing closed-lambda compatibility calls.
- Optimize template interpretation, scoped CSE, instance queries, and closure only where counters show cost.
- Consider specialized theorem interfaces/certificates if full-function proof arguments dominate scaling.
- Validate environment-scoped compiled-rule reuse and per-invocation pointer-cache lifetimes.

**Exit criterion:** performance results report matching, output building, proof construction, closure, and kernel checking separately; the selected optimization improves its target workload without changing outputs/certificates. Do not declare success based only on fast search with deferred expensive final checking.

### Suggested sequencing and first useful demonstration

The critical path is `P0 → P1 → P2 → P3 → P4`; generic compatibility and profile-guided extensions follow. Investigate dependency migration during P0 so it does not unexpectedly block the AD bridge.

The first demonstration should show a complete theorem-guided transformation of:

```lean
fun x =>
  let y := g x
  h y x
```

whose synthesized output contains a nested function using both `x` and `y`. Its proof should be checked normally, and tracing should show one increasing persistent context, retained sharing, distinct continuation formals, and no repeated whole-output normalization. This is more informative than an arithmetic benchmark that never crosses a scope boundary.

## Validation and performance criteria

### Correctness and representation checks

1. Ordinary Lean declarations exercise kernel checking of generated witnesses/proofs. Do not equate `inferType` alone with full kernel validation of arbitrary generated terms.
2. Stable stored terms have no unresolved expression/universe metavariables and pass maximal-sharing checks.
3. Persistent context indices grow; declaration identities/types/values remain immutable.
4. Scoped results mention only allowed external variables after following definition/type dependencies.
5. Independent formals have no let values; constant-parameter captures cannot depend on forbidden frame inputs.
6. Raw templates retain their let structure; matching views satisfy `Sym`'s separate normalization requirements.
7. Closed outputs are definitionally equal to theorem outputs for definitional transformations; non-definitional changes have certificates.
8. Candidate failure and public failure preserve the appropriate caller state and cannot leave dangling mvars or stale cache results.
9. Tests cover heterogeneous/universe-polymorphic types and exact instances, not only homogeneous real arithmetic.

### Workloads

| Family | What it exercises |
|---|---|
| Straight-line chains of 8, 16, 32, 64, 128 lets | Repeated suffix traversal, closure growth, declaration count |
| Diamond/repeated-subexpression DAGs | Actual expression and output sharing |
| Nested RHS lets and pair destructuring | ANF import and projection handling |
| Reverse composition/general lets | Primal captures and nested pullback scopes |
| Nested Pi/indexed families | Logical scope and forall premise closure |
| Wide products and sparse domain dependence | Bitsets, layouts, exact projection structures |
| Large rule database with unrelated body heads | Index selectivity and candidate count |
| Late failing candidates and later successful candidates | Trial isolation, abandoned nodes, negative-cache policy |
| New local hypothesis/instance after a failure | Cache validity across context growth |
| Dependent types and nested dependent lets | Scope/type abstraction, avoiding illegal hoisting |

For applicable old/new implementations, compare outputs by definitional equality or a supplied semantic equality proof, and check their complete certificates. Where toolchain differences prevent a direct differential test, use separately compiled equivalent fixtures and record that limitation.

### Counters and timings

Record:

- unique shared expression nodes and repeated edges;
- persistent declarations, emitted lets, live versus abandoned output nodes;
- candidate counts and rule compilation/cache hits;
- matching time, instance/discharger time, and number of scratch metavariables;
- dependency nodes/bitset operations;
- template visits keyed by environment;
- abstraction/instantiation calls and visited nodes;
- proof DAG nodes, closure time, final definitional equality, and kernel-check time;
- memory and total tactic time, separately from imports/startup.

Plot scaling rather than merely comparing one input size. Straight-line output emission should track graph size plus genuine theorem/premise work; a near-quadratic rise in closure or suffix visits is a failure of the intended representation. There is no numerical latency target yet because this investigation did not establish a new 4.34.1 baseline.

## Open questions and source references

### Decisions still requiring implementation evidence

1. **Integration host and migration:** which SciLean/mathlib dependency revision should host the final 4.34.1 adapter? Default recommendation: validate the independent core first, then integrate into SciLean rather than silently changing this NumLeanAD project's toolchain.
2. **Open-capture compiler fragment:** how much of SciLean's higher-order rule language can be compiled without a full higher-order matcher? Start with common primitive and structural cases and count compatibility-path calls.
3. **Certificate scaling:** do existing global-function theorem signatures force large repeated closures? The arena alone cannot answer this; measure before deciding to introduce different theorem interfaces.
4. **Dependent closure:** the installed `mkLambdaFVarsS` behavior needs a restricted wrapper, a corrected local closer, or an upstream fix. The probe is an actionable reproducer; no upstream report was filed here.
5. **Candidate plan export:** recursive output dependencies require a stable slot graph or a similarly explicit representation. Do not let this requirement disappear behind a vague promise of “transactional matching.”
6. **Output policy:** which aliases/lets must remain for readable output and which may be CSE'd? Begin with semantic/proof equivalence and track formatting expectations explicitly.

### Source index

Paths and line ranges refer to the inspected files. The function names are the durable reference if line numbers change.

**SciLean base:** `~/Documents/SciLean/`.

| ID | File and locations |
|---|---|
| S1 | `SciLean/Tactic/DataSynth/Decl.lean:11–16,40–78` — relation schema, output registration, optional function input, disabled Prop check |
| S2 | `SciLean/Tactic/DataSynth/Types.lean:24–102,107–156,178–255,348–415,443–547` — goals/results, monad, `FunData`, function closure and decomposition |
| S3 | `SciLean/Tactic/DataSynth/Main.lean:144–271,304–407,418–559,562–610,621–1066` — normalization, lookup, argument synthesis, theorem application, structural recursion |
| S4 | `SciLean/Tactic/DataSynth/Theorems.lean:22–156,162–261` — lambda rules, refined index, masked output indexing |
| S5 | `SciLean/AD/HasRevFDeriv.lean:19–36,133–231` — relations, composition/general-let/Pi/projection rules; `Analysis/Calculus/HasRevFDeriv.lean` imports this module |
| S6 | `Test/data_synth/basic.lean:16–172` and `hasrevfderiv.lean:16–95` — leading/general lets, Pi, local/quantified hypotheses, output snapshots |
| S7 | `SciLean/Tactic/DataSynth/Elab.lean:15–115`, `Simproc.lean:17–53`, `DefDataSynth.lean` — public adapters |

**Lean base:** `~/.elan/toolchains/leanprover--lean4---v4.34.1/src/lean/Lean/`.

| ID | File and locations |
|---|---|
| L1 | `Meta/Sym/SymM.lean:145–229,300–307,385–460` — configuration, state, sharing and repair |
| L2 | `Meta/Sym/AlphaShareCommon.lean:16–54,104–128`; `AlphaShareBuilder.lean:31–62,85–145` — alpha identity, pointer-owning keys, trusted constructors |
| L3 | `Meta/Sym/Util.lean:17–56,58–73` — preprocessing contexts/goals and sharing checks |
| L4 | `Meta/Sym/MaxFVar.lean:35–53` — maximum fvar and metavariable context handling |
| L5 | `Meta/Sym/Pattern.lean:526–641,751–885,1000–1079,1105–1275` — matching, scoped Miller restriction, `mayAssign`, raw-let rejection, unresolved instances |
| L6 | `Meta/Sym/Pattern.lean:110–127,181–269`; `ProofInstInfo.lean:17–28` — pattern compilation and whole-relation zeta behavior |
| L7 | `Meta/Sym/Simp/DiscrTree.lean:83–129,134–211` — pattern keys, lambda fallback, retrieval with metavariable context |
| L8 | `Meta/Sym/AbstractS.lean:17–110` — abstraction assumptions and lambda/forall construction |
| L9 | `Meta/Sym/DSimp/DSimpM.lean:14–18,60–71,98–128`; `Main.lean:18–64`; `Let.lean:16–46`; `Reduce.lean:15–65` — definitional traversal and reduction simprocs |
| L10 | `Meta/Sym/Simp/Have.lean:431–439` — dependent-let behavior |
| L11 | `Meta/Basic.lean:1134–1184,2007–2045,2103–2110` — generic abstraction, depth restoration, local-context reader, mctx rollback |
| L12 | `Meta/Sym/ReplaceS.lean:16–56`; `InstantiateS.lean`; `InstantiateMVarsS.lean:14–19` — shared traversal/substitution; mvar instantiation still calls ordinary instantiation then sharing |
| L13 | `Meta/Sym/Intro.lean:22–102` — delayed assignments and binder-context construction |
| L14 | `Meta/Sym/Apply.lean:20–28,45–78,131–143` — backward-rule interface and missing-instance rejection |

**NumLeanAD base:** this repository.

| ID | File and locations |
|---|---|
| N1 | `NumLeanAD/Meta/Tactic/FwdDerivSym/BackwardRule.lean:8–59,112–213` — binder plans, production patterns and eligibility |
| N2 | `NumLeanAD/Meta/Tactic/FwdDerivSym/Dependency.lean:7–18,119–190`; `ProductContext.lean` — dependency cache and exact product structure machinery |
| N3 | `NumLeanAD/Meta/Tactic/FwdDerivSym/ProductionMatch.lean:227–243,471–547` — state-owner transactions and reconstructed leading-let functions |
| N4 | `NumLeanAD/Meta/Tactic/FwdDerivSym/Realize.lean:249–341`; `README.md:33–69` — proof-recipe realization and current compatibility boundaries |
| N5 | `ai/notes/FwdDerivSymMRedesign.md:1–6,32–34`; `RuleCompiler.lean` and `OutputProgram.lean` under `NumLeanAD/Meta/Tactic/FwdDerivSym/` — historical design and bounded closed-rule experiments |

**Supporting experiment:** [DataSynthSymmProbe.lean](notes/DataSynthSymmProbe.lean), run explicitly with Lean 4.34.1 as described above.
