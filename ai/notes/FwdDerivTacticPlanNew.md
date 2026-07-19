# Forward derivative tactic plan

## Objective

Implement a tactic that solves goals of the form

```lean
HasFwdDeriv 𝕜 f xdx ?ydy
```

by computing an expression for `?ydy` and constructing a proof of the resulting
`HasFwdDeriv` proposition.

Performance is a primary requirement, not a later optimization. Search work, generated output size,
and generated proof size should scale approximately linearly in the shared input-expression DAG and
in the number of genuinely required rule applications. In particular, preserving a `let` must not
turn a linear source DAG into an exponentially large intermediate expression.

The tactic should work by exposing the body of `f` and differentiating that expression under an
explicit differentiation context. It should not require a separate symbolic-output argument in the
goal.

For example, after opening the function body, the internal problem is conceptually

```text
differentiate e with respect to the ordered free variables x₁, ..., xₙ
```

or, equivalently, differentiate the closed function

```lean
fun (x₁, ..., xₙ) => e
```

at the corresponding primal and tangent inputs.

## Main difference from the previous plan

The previous plan assumes a proposition containing both the mathematical function `f` and a
separate symbolic value `y`. Search is driven directly by the syntax of `y`.

The new plan instead derives the symbolic expression from the function itself:

1. Open or eta-expand `f` at a fresh symbolic input.
2. Reduce enough to expose its body `e`.
3. Record the free variables in `e` that form the differentiation context.
4. Drive dependency analysis and rule lookup from `e`.
5. Reconstruct the theorem application for the original `f` only after expression-level search
   succeeds.

This makes the expression being differentiated the primary state. The original goal, calculus
structures, and dual input are still retained because they are needed to construct and type-check
the final proof.

## Generality and performance contract

The tactic is specialized to the `HasFwdDeriv` relation and to structural operations needed to
traverse functions, but it must not contain fast paths for particular mathematical operations.

Allowed built-in structural cases are:

```text
constant
identity
context projection
leading let
lambda/Pi output
generic theorem application
```

There must be no tactic branch for multiplication, addition, scalar multiplication, powers,
trigonometric functions, matrix operations, or any benchmark expression. Those operations are
supported exclusively by registered differentiation theorems.

A user should be able to add a theorem such as

```lean
@[fwd_deriv]
theorem hasFwdDeriv_myOperation ... :
    HasFwdDeriv 𝕜 (fun x => myOperation (g x) (h x)) xdx output := ...
```

and receive the same indexed lookup, recursive premise synthesis, normalization, caching, tracing,
and performance accounting as built-in rules. A benchmark is invalid as evidence of tactic
performance if it uses a code path unavailable to an equivalent user-defined theorem.

The performance target is expressed against generic quantities:

```text
input expression DAG nodes and edges
number of distinct recursive differentiation problems
number of indexed candidates returned and attempted
selected recipe DAG nodes and edges
normalized output DAG size
realized proof DAG size
```

It is not expressed against recognized operation names or expected benchmark fingerprints.

## Findings from existing tactic frameworks

The implementation should borrow specific mechanisms from the inspected systems rather than copy
one system wholesale.

### SciLean `DataSynth`

Relevant implementation:

```text
~/Documents/SciLean/SciLean/Tactic/DataSynth
~/Documents/SciLean/SciLean/AD/HasFwdFDeriv.lean
~/Documents/SciLean/SciLean/AD/HasRevFDeriv.lean
~/Documents/SciLean/SciLean/AD/Rules
```

Useful ideas:

1. A synthesis relation explicitly declares input-function and output-argument positions.
2. A goal abstracts its output arguments before search, so speculative candidates cannot assign the
   caller's output.
3. General rules are ordinary theorems. Output positions are erased before rules are inserted into a
   `RefinedDiscrTree`.
4. Function decomposition preserves leading lets by reducing with zeta disabled.
5. Dedicated structural theorem schemas cover constant, composition, let, skipped let, Pi, and
   projection cases.
6. The core output normalizer beta-reduces, reduces product projections, floats nested lets, removes
   unused lets, and preserves sharing without invoking an unrestricted simplifier.
7. Proof transport to the normalized output is built directly with equality transport; the source
   notes that direct `Eq.mp` construction was materially faster than generic application building.
8. SciLean AD rules demonstrate the required generality: ordinary rules can contain recursive AD
   premises, indexed premises, type classes, and side conditions, and can cover scalar operations,
   arrays, folds, matrix operations, and user-generated definitions.

Do not copy these observed costs or gaps:

1. Candidate buckets are sorted during lookup rather than once during compilation.
2. The current theorem-argument pass is mostly one-shot even though later premises may determine
   earlier metavariables.
3. Failed candidates do not fully restore metavariable and tactic-local state.
4. A declared negative cache and step budget are not consistently used.
5. Successful outputs are normalized repeatedly at several reconstruction layers.

### NumLean `ApplyRuleSets`

Relevant implementation:

```text
~/Documents/NumLean/NumLean/Tactic/ApplyRuleSets
```

Useful ideas:

1. The search engine is theorem-driven and operation-agnostic.
2. Rules retain explicit priorities and stable insertion order.
3. Rule procedures show how a pattern and named binder positions can be compiled once at
   registration time.

Do not copy its runtime strategy for this tactic. It concatenates and sorts flat rule arrays at each
recursive call, linearly scans unrelated rules, does not cache recursive results, and does not fully
roll back failed candidate metavariable assignments. This is simple but unsuitable for a large,
output-producing derivative database.

### Mathlib `FunProp`

Relevant implementation:

```text
.lake/packages/mathlib/Mathlib/Tactic/FunProp
.lake/packages/mathlib/Mathlib/Lean/Meta/RefinedDiscrTree
```

Useful ideas:

1. Theorem declarations are validated and classified once during attribute registration.
2. Runtime search uses precomputed function heads, active arguments, theorem forms, and lazy refined
   discrimination-tree entries.
3. Refined-tree encoding ignores proofs, type-class arguments, out-parameters, and other low-value
   key material, and lookup can retrieve candidates without unifying the query.
4. Direct rules are tried before broad decomposition or transition rules.
5. Recursive function-property premises are distinguished from ordinary proposition side
   conditions.
6. Non-propositional theorem parameters can be postponed until recursive premises instantiate them.
7. Per-run success and failure caches avoid repeated work on shared expressions.
8. Candidate-specific tracing records lookup, theorem application, recursion, cache behavior, and
   rejection reasons.

Do not copy FunProp's operation-specific dispatcher or rely on its current priority handling.
`FunProp` contains substantial special logic for function heads, morphisms, transitions, and active
arguments, and its recorded theorem priority is not consistently reflected in runtime ordering. The
new derivative tactic needs a smaller generic dispatcher and one tested total candidate order.

### Resulting architecture

The resulting design is:

```text
DataSynth output abstraction and sharing-preserving normalization
+ FunProp registration-time compilation, indexed lookup, and cache discipline
+ ApplyRuleSets theorem-driven extensibility
+ strict candidate transactions and explicit phase profiling
```

The tactic core knows structural differentiation, but all mathematical operation knowledge remains
in registered theorems.

## Internal problem representation

A recursive differentiation problem should contain at least:

```text
e                 expression to differentiate
context           ordered differentiation variables x₁, ..., xₙ
dualInput         primal/tangent input corresponding to the complete context
scalar            scalar field 𝕜
source/target     relevant point and tangent types and their instances
expectedOutput    type of the generated primal/tangent pair
```

The context order is semantically significant. It determines:

```text
the product domain of the represented function
the layout of the primal input
the layout of the tangent input
the dependency bitset
the shape of generated projections
```

A concrete implementation should use records rather than passing these expressions independently.
For example:

```lean
structure DifferentiationContext where
  variables : Array Expr
  primalType : Expr
  tangentType : Expr
  primalInput : Expr
  tangentInput : Expr

structure Problem where
  expression : Expr
  context : DifferentiationContext
  dualInput : Expr
  outputType : Expr
  -- scalar and exact calculus instances omitted here
```

The exact fields may differ, but these invariants should hold:

1. Every context variable is a distinct local free variable.
2. Context order is stable across recursive calls unless a projection explicitly compresses it.
3. `expression` contains no unresolved metavariables used to decide dependencies or rule keys.
4. `dualInput` represents the whole current context, not separately reconstructed copies of its
   components.
5. A recursive result contains both a generated output expression and enough information to build
   the corresponding proof.

## Entry preprocessing

Given

```lean
HasFwdDeriv 𝕜 f xdx ?ydy
```

the tactic should:

1. Check that the target is headed by `HasFwdDeriv`.
2. Check that `?ydy` is an unassigned metavariable of the expected product type.
3. Reject unresolved metavariables in inputs that affect search, except for the designated output.
4. Save the exact type-class and torsor arguments from the target. Re-synthesizing equivalent but
   non-definitional instances later can make theorem unification fail.
5. Introduce a fresh symbolic source input and expose `f`'s body using controlled reduction.
6. Build the initial ordered differentiation context and associate it with `xdx`.
7. Start recursive synthesis without assigning the caller's output metavariable.

Reduction during preprocessing should be deliberately limited. Beta reduction, projection
reduction, and unfolding of transparent wrappers are useful; unrestricted unfolding may destroy
user sharing or make rule keys unstable.

The original goal should be committed only after the complete recursive search, output
normalization, proof construction, and type checking have succeeded.

## Recursive algorithm

For a problem `e` under context `x₁, ..., xₙ`, perform the following steps in order:

1. Compute the exact subset of context variables occurring free in `e`.
2. If no context variable occurs, use the constant rule.
3. If `e` is definitionally the current input expression, use the identity rule.
4. If only a proper subset occurs, apply one one-shot projection and recurse in the compressed
   context.
5. If `e` has a leading `let`, use the dedicated let processor.
6. If `e` has another dedicated structural form, such as a leading lambda for a finite function
   output, invoke its structural processor.
7. Otherwise query the differentiation-rule database using the head shape of `e`.
8. Match candidate rules transactionally.
9. Recursively synthesize every derivative premise generated by the selected rule.
10. Solve type-class arguments and ordinary side conditions.
11. Instantiate the rule's output program from the successful match.
12. Normalize and re-share the generated output.
13. Construct and type-check the proof.
14. Commit the output metavariable and close the original goal.

Dependency reduction should happen before let and general-rule processing. Consequently, every
recursive problem is solved in the smallest context that contains all of its actual inputs.

## Dependency analysis

For each expression, compute the bitset

```text
freeVariables(e) ∩ {x₁, ..., xₙ}.
```

The bit positions follow differentiation-context order, not generic free-variable traversal order.
The analysis must distinguish:

```text
none     e is constant with respect to the context
all      e uses the complete context
proper   e uses a nonempty proper subset
```

The exact bitset, rather than only this three-way classification, is needed to build sparse
projections. Results should be memoized by both the expression and the identity of the current
context. Reusing a bitset under a different compressed context is incorrect.

Free variables not listed in the differentiation context are treated as parameters. Their presence
does not prevent use of the constant rule with respect to the current context.

## One-shot context projection

Suppose `e` depends only on `x₂` and `x₅` in

```text
x₁, x₂, x₃, x₄, x₅.
```

The tactic should build one projection from the full product context to the compressed context

```text
x₂, x₅
```

and recurse once. It should not expose a long search tree of `fst`, `snd`, and pairing rules.

The projection must provide parallel primal and tangent maps and a certificate that the primal map
has the stated tangent derivative. The existing `ProductProjection` representation and
`hasFwdDeriv_productProjection` bridge are the intended basis for this step.

The recursive dual input is conceptually

```lean
(projection.primal xdx.1, projection.tangent xdx.2)
```

but should retain sharing when either side is nontrivial.

Projection plans should be cached by:

```text
exact source product shape
exact source calculus structures
dependency bitset
```

The compressed context must preserve the relative order of selected variables. If all variables are
used, no projection is generated. If none are used, the constant rule is used directly.

## Leading let handling

For

```lean
let y := g
body
```

where `g` and `body` may depend on the current context, the tactic should use the specialized let
theorem rather than zeta-reducing and duplicating `g`.

The two recursive problems are:

```text
1. Differentiate g under the old context.
2. Differentiate body under a context extended by y and the old context.
```

The newly bound value is placed before the previous variables. Thus repeated lets naturally create
a right-associated context of the form

```text
Y₁ × (Y₂ × (... × X)).
```

The body dual input should be assembled once from the derivative of `g` and the old dual input:

```lean
let (y, dy) := ydy
let (x, dx) := xdx
((y, x), (dy, dx))
```

Before recursively differentiating either child, first check that the structural let theorem can be
unified with the current problem. This prevents expensive child search for an invalid decomposition.

Dependency analysis remains active in the body. If the body does not use all of `y` and the old
context, the normal one-shot projection step immediately compresses it.

## Differentiation-rule database

Rules should be registered with a project-specific attribute, for example:

```lean
@[fwd_deriv]
theorem hasFwdDeriv_mul ...
```

Registration should compile each theorem rather than repeatedly inspecting its declaration during
search. Compilation should:

1. Telescope the theorem and identify its `HasFwdDeriv` conclusion.
2. Introduce a fresh symbolic input `?x` for the theorem's source.
3. Form the theorem's symbolic body `f ?x`.
4. Reduce it to the same controlled weak-head form used for target expressions.
5. Erase the generated output, proofs, instances, and other low-value arguments from the lookup
   pattern.
6. Store the theorem in a `RefinedDiscrTree` keyed primarily by that body expression.
7. Record a cheap coarse key such as the body head constant and applied arity, where available.
8. Record theorem priority, pattern specificity, and deterministic registration order.
9. Classify every theorem binder as an inferred parameter, instance, recursive derivative premise,
   ordinary side condition, generated output, or deferred computational parameter.
10. Record dependencies between theorem binders so argument synthesis can use a progress queue.
11. Record the theorem output as an instantiable output program.

For example, multiplication should be indexed by a shape equivalent to

```lean
?a * ?b
```

rather than by the outer proposition `HasFwdDeriv ...` or by the generated `ydy`.

The database lookup is only a coarse candidate filter. Query unification should be disabled while
retrieving candidates so lookup cannot assign target metavariables. Each returned theorem must still
be matched and then unified transactionally against the complete target expression to determine its
exact instantiation.

The compiled tree and candidate order should be prepared once per environment state or once per
tactic invocation. Search must not concatenate and sort the complete rule database at every
recursive problem.

Candidates are ordered by:

```text
priority descending
pattern specificity descending
registration order ascending
```

Specific primitive rules should have higher priority than broad fallback rules such as general
composition. The generated output must not be part of the lookup key because it is an output of
synthesis.

The implementation should benchmark standard and refined discrimination-tree lookup on the actual
rule database before finalizing the representation. The default plan uses `RefinedDiscrTree` because
arbitrary user rules benefit from eta-aware patterns and from ignoring proof/instance/output
arguments. If measurements show no benefit for this rule shape, a normal `DiscrTree` remains an
acceptable simpler implementation, but the candidate set and ordering must remain identical.

## Candidate matching and recursive premises

Each candidate attempt must be transactional:

1. Save the metavariable state and tactic-local search state.
2. Instantiate the theorem's universe parameters and telescope arguments.
3. Match the compiled body pattern against `e`.
4. Unify the complete theorem conclusion with a candidate-local target.
5. Reject substitutions that capture local variables outside the rule variable's permitted scope.
6. Process unresolved theorem binders using their precompiled roles and dependency information.
7. Synthesize instance arguments.
8. Recursively solve only registered derivative premises; do not send arbitrary propositions back
   through derivative search.
9. Prove ordinary proposition arguments with assumptions or a configured discharger.
10. Postpone unresolved non-propositional parameters until recursive premises have had a chance to
    instantiate them.
11. Repeat argument processing to a fixed point, because solving one premise may instantiate another.
12. Reject the candidate if a required metavariable remains unresolved.
13. Restore both saved states on failure or exception.

The caller's `?ydy` must never be used as the candidate-local output metavariable. Otherwise a failed
candidate can leak a partial output into later attempts.

Matching must respect local-variable scope. A rule metavariable created outside a local binder must
not be assigned an expression containing that binder. This is especially important for nested lets,
lambda outputs, and side conditions.

The resource budget should count candidate attempts as well as distinct recursive problems. Counting
only recursive entries permits one broad lookup returning thousands of candidates to consume
unbounded time while spending one nominal step.

## Generated-output normalization

Direct theorem application naturally produces deeply nested `match` expressions. For example, a
naive derivation of

```lean
fun x : 𝕜 => x * x * x
```

can generate an output resembling

```lean
match
  (match (x, dx) with
   | (y, dy) =>
     match (x, dx) with
     | (z, dz) => (y * z, y • dz + z • dy))
with
| (y, dy) =>
  match (x, dx) with
  | (z, dz) => (y * z, y • dz + z • dy)
```

The desired output preserves the intermediate primal value explicitly:

```lean
let y := x
let y₁ := y * y
(y₁ * y, y₁ * dx + y * (y * dx + y * dx))
```

The output normalizer should therefore produce a sharing-preserving let normal form with these
properties:

1. Beta-redexes are reduced.
2. Matches and projections on known product constructors are reduced.
3. Nested lets are floated into one dependency-ordered let chain when this is capture-safe.
4. Nontrivial repeated primal intermediates are named once and reused.
5. Let values only refer to earlier lets or variables from the surrounding context.
6. The final expression has the expected primal/tangent pair type.
7. Normalization does not perform arbitrary algebraic rewriting; its purpose is structural
   simplification and sharing, not canonicalization of ring expressions.

The transformation

```lean
let y := (let z := f x; g x z)
h x y
```

should become

```lean
let z := f x
let y := g x z
h x y
```

provided moving `z` outward is scope-safe.

This phase should be implemented as an explicit expression transformation, preferably over a shared
DAG or a small output-program representation. Repeatedly invoking broad simplification on raw proof
terms risks duplicating subexpressions and makes performance difficult to predict.

After normalization, construct an equality between the theorem-generated output and the normalized
output. Ideally this equality is `rfl` after the controlled reductions. The final proof can then use

```lean
hasFwdDeriv_ydy_congr
```

to expose the readable normalized result without changing the derivative proof selected by search.

## Expected example

The intended user-visible result is:

```lean
example : HasFwdDeriv 𝕜 (fun x : 𝕜 => x * x * x) (x, dx)
    (let y := x
     let y₁ := y * y
     (y₁ * y, y₁ * dx + y * (y * dx + y * dx))) := by
  apply hasFwdDeriv_ydy_congr
  case deriv => has_fwd_deriv
  case eq => rfl
```

The exact scalar-action notation may depend on the instantiated rule. The important requirements are
that the generated result is definitionally equal to the direct theorem output and that the
intermediate `x * x` is shared.

## Proof construction and commit

Search should first produce an immutable recipe containing:

```text
selected structural step or theorem
the theorem substitution
recursive child recipes
side-condition proofs
generated output program
```

Proof realization then replays this recipe to construct the nested theorem application. Separating
selection from realization has two advantages:

1. Failed search branches cannot leave partially built proof terms in the final result.
2. Output normalization and profiling can be measured independently from proof construction.

Before commit:

1. Ensure the generated output contains no unresolved metavariables.
2. Infer its type and check it against the caller's output type.
3. Infer the proof type and check it against the goal with the candidate output substituted.
4. Ensure no local variable escapes its context.
5. Assign `?ydy` and the goal only after all checks pass.

Any exception before the final commit must restore the original metavariable state.

## Caching and termination

The tactic should maintain:

```text
dependency cache
projection-plan cache
candidate-lookup cache
successful recipe cache
stable failure cache
in-progress cycle set
```

Cache keys must include the differentiation context, not only `e`, because the same expression has
different derivatives under different contexts.

Only fully instantiated, scope-safe results may be cached. Failures caused by depth or step limits
must not be recorded as stable failures. The in-progress set prevents broad rules such as composition
from recursively regenerating the same problem.

Configuration should include at least:

```text
maximum recursive depth
maximum entered problems or candidate steps
transparency used for controlled reduction
side-condition discharger
profiling switch
```

## Diagnostics and profiling

Useful trace information includes:

```text
current expression and context size
dependency bitset
projection selected and compressed size
DiscrTree key and returned candidates
candidate rejection reason
selected rule and recursive children
output size before and after normalization
proof size
cache hits
maximum recursion depth
time spent in lookup, matching, recursion, normalization, realization, and kernel checking
```

Large expressions should only be pretty-printed under detailed tracing. Normal profiling should
collect counters and timings without formatting the entire generated term.

Timing attribution should use non-overlapping leaf phases wherever practical:

```text
goal recognition and body exposure
expression sharing/import
dependency analysis and projection planning
candidate lookup
candidate pattern matching and conclusion unification
recursive derivative premise search
type-class and side-condition discharge
output-program instantiation
output normalization and re-sharing
recipe construction and validation
proof realization
root proof type checking
output and goal commit
```

The sum of leaf phases must not exceed measured tactic-owned elapsed time. Unattributed time should be
reported explicitly rather than hidden by clamping. Profiling counters and timers remain outside
candidate rollback so failed work is visible.

## Correctness tests

Add focused tests for:

```text
identity and constants
addition, subtraction, negation, scalar multiplication, and multiplication
pair construction and projections
composition and fallback candidate ordering
one-variable, contiguous, and sparse context projection
leading, dependent, and nested lets
lambda/Pi outputs where supported
finite sums and inner products
local HasFwdDeriv assumptions
side-condition success and failure
failed candidate rollback
capture rejection under local binders
output normalization and let floating
sharing of repeated primal intermediates
```

Each important operation should have:

1. A test that the tactic closes the goal.
2. A test against an explicit expected `ydy`.
3. A test that the direct rule output and normalized output are definitionally equal or are connected
   by the intended congruence theorem.

For projection, test context sizes `2, 4, 8, 16, 32, 64, 128` with no variables, one variable, a
small contiguous subset, a sparse subset, and all variables selected. Proper-subset cases should
perform one projection and recursive work proportional to the compressed context.

For normalization, test both left-associated and balanced expression trees and nested lets. Measure
DAG size as well as printed tree size so that accidental duplication is visible.

## Performance benchmark suite

The existing `benchmarks/FwdDerivSym/run.py` harness is the preferred foundation. It already supports
a fresh process per case, an excluded warmup, repeated equivalent declarations, tactic-owned timing,
full and checked-command modes, retained raw artifacts, and S1-S5-style phase reporting. The older
`benchmarks/FwdDeriv/run.py` whole-process harness remains useful for legacy comparison, but import and
startup time make it unsuitable as the primary scaling gate.

The current benchmark matrix covers left and balanced multiplication, projections, addition, and
scalar multiplication, but not scalable source-level shared lets. The exact motivating examples in
`Tests/HasFwdDerivBasic.lean` are currently `sorry` fixtures rather than benchmark or correctness
coverage. This is especially important because the current symbolic matcher contains recursive let
substitution; repeated squaring can reveal whether temporary expansion occurs before common
subexpression sharing is recovered.

Before relying on deterministic checked-command counters, verify that the benchmark parser retains
the complete profile block, including the line containing `stepsUsed`. The current report format can
place budget counters after the main S5 line, so truncating there incorrectly reports zero steps.

The three motivating examples become exact size-three correctness and performance fixtures, then
generalize into source-generated scaling families.

### Family A: linear let chain

This generalizes

```lean
fun x : 𝕜 =>
  let t1 := x * x
  let t2 := x * t1
  let t3 := x * t2
  x * t3
```

to

```text
t₁ := x * x
tᵢ := x * tᵢ₋₁
result := x * tₙ.
```

The number of bindings, source multiplication nodes, and expected derivative-rule applications are
all linear in `n`.

### Family B: prefix reuse

This generalizes

```lean
fun x : 𝕜 =>
  let t1 := x * x
  let t2 := x * t1
  let t3 := x * t2 * t1
  x * t3 * t2 * t1
```

to a family where each new binding multiplies the preceding binding and selected earlier bindings,
and the result reuses the complete prefix. Its source reference graph is quadratic in the number of
bindings, so performance is judged against measured source-DAG nodes and edges, not against binding
count alone.

### Family C: repeated squaring

This generalizes

```lean
fun x : 𝕜 =>
  let t1 := x * x
  let t2 := t1 * t1
  let t3 := t2 * t2
  t3 * t3
```

to

```text
t₁ := x * x
tᵢ := tᵢ₋₁ * tᵢ₋₁
result := tₙ * tₙ.
```

This is the critical sharing benchmark. The source DAG is linear, while naive zeta expansion creates
an exponential tree. No phase of the tactic may construct work proportional to that expanded tree.

### Controls

Retain these generic controls:

```text
left-associated multiplication
balanced repeated multiplication DAG
addition chain
scalar-multiplication chain
one-variable and sparse product projection
missing-rule failure
```

The balanced DAG distinguishes a general memoization or sharing regression from a leading-let
regression. Missing-rule cases ensure that fast successful lookup has not hidden expensive exhaustive
failure.

### Sizes and modes

Use this initial matrix:

```text
linear let:       3, 4, 8, 16, 32, 64
prefix reuse:     3, 4, 8, 16, 32
repeated square:  3, 4, 8, 16, 32, 64
balanced control: 16, 32, 64
```

Run every point in:

```text
full tactic mode, including proof realization, root checking, and commit
checked data-only mode, including output construction and proof validation but rolling back commit
```

For migration comparisons, run the current/legacy tactic at sizes `3`, `16`, and the largest
supported point. Legacy process-wall timing is diagnostic only and is not a scaling gate.

The benchmark configuration must raise tactic depth and step limits according to generated source
size so a large point measures performance rather than an unrelated default limit. The report must
also show consumed depth and steps, and they should remain comfortably below those bounds.

### Measurement method

Extend the existing tactic-owned benchmark harness under

```text
benchmarks/FwdDerivSym
```

rather than using whole-process wall time as the primary metric. For each case and mode:

1. Start one fresh Lean process.
2. Run one unmeasured warmup declaration.
3. Run at least five, and preferably nine, measured declarations that differ only in declaration
   name.
4. Record median and p90 tactic-owned times.
5. Retain generated Lean source, complete logs, raw samples, summary CSV/JSON, toolchain revision,
   and configuration.
6. Fail the run if the largest requested point is missing, unsupported, times out, or reaches a
   search bound.

Lean's command profiler should additionally be enabled for one bounded representative size, such as
`16`, from each let family. Profiler overhead runs must remain separate from ordinary timing runs.

Every row should record:

```text
bindings
source DAG nodes and edges
source multiplication nodes
distinct recursive problems
candidate lookups, candidates returned, and candidates attempted
success, failure, and cycle-cache hits
maximum recursion depth and steps used
recipe DAG nodes and edges
output DAG nodes and repeated edges before and after normalization
proof DAG nodes and repeated edges
all non-overlapping phase times
total tactic-owned time
```

### Scaling gates

Deterministic work counters are the primary portable gate. Timing is a secondary gate because it is
host-sensitive.

For a measured input size `N` based on source-DAG nodes and edges, define generic work metrics such as

```text
Wsearch = entered problems + candidates attempted + recipe nodes + recipe edges
Woutput = normalized output nodes + normalized output edges
Wproof  = proof nodes + proof edges.
```

Over the largest four successful points, fit a log-log slope against `N`. Initial review gates are:

```text
slope(Wsearch, N) <= 1.15
slope(Woutput, N) <= 1.20
slope(Wproof,  N) <= 1.20
slope(median tactic-owned time, N) <= 1.30
```

Small additive constants should be used in counter slopes so tiny fixtures do not dominate the fit.
Also report normalized adjacent growth ratios. A doubling in source DAG should not cause a sustained
fourfold increase in search, output, proof, or time.

These thresholds are initial regression alarms, not mathematical complexity proofs. Establish the
first accepted baseline on a designated host, inspect variance, then tighten or adjust them with the
reason recorded. Host-specific absolute regression gates may compare the largest two points with a
checked-in baseline, initially allowing approximately 20% timing regression.

Require `p90 <= 1.5 * median` for a stable sample. An unstable point should be rerun once under the
same controlled conditions and then reported as unstable rather than silently accepted.

The repeated-squaring family has the strongest mandatory gate: all retained DAG and work counters
must remain polynomial and approximately linear in the shared source DAG. Any counter tracking the
expanded expression tree is itself evidence of a design error.

### Anti-specialization checks

Benchmark performance must come from the generic rule engine. Enforce this with the following tests:

1. Register multiplication through the same public `@[fwd_deriv]` mechanism available to users.
2. Run an equivalent benchmark using a locally defined binary operation and a locally registered
   derivative theorem with the same recursive shape.
3. Check that lookup counts, candidate counts, recipe shape, and asymptotic scaling agree up to the
   expected theorem-specific constants.
4. Temporarily alter rule registration order and add irrelevant rules; indexed lookup should keep
   candidate growth bounded.
5. Add a broad rule that fails a side condition before the successful rule and verify transaction
   rollback and bounded overhead.

Passing only the built-in multiplication examples is insufficient. The user-defined-operation
control is the evidence that no benchmark-specific tactic path was introduced.

## Implementation order

1. Extend the existing benchmark generator with the three exact examples, scalable let families,
   source-DAG metrics, complete profile parsing, and regression-gate calculations. Capture a legacy
   baseline before changing search.
2. Define the expression-level problem, differentiation context, result, recipe, and configuration
   types.
3. Implement goal recognition, controlled body exposure, delayed output commit, and initial phase
   instrumentation.
4. Implement exact context-aware dependency analysis.
5. Implement constant and identity cases.
6. Implement one-shot `ProductProjection` construction and its bridge theorem application.
7. Implement dedicated leading-let decomposition without recursive zeta expansion; run the repeated
   squaring counter gate immediately.
8. Compile `@[fwd_deriv]` rules into normalized body patterns, binder-role metadata, dependency
   information, and output programs.
9. Implement indexed lookup and benchmark normal versus refined discrimination trees on the same
   compiled rules and query set.
10. Implement transactional candidate matching and explicit candidate-attempt budgeting.
11. Implement fixed-point recursive-premise, instance, deferred-parameter, and side-condition
    solving.
12. Implement the sharing-preserving output normalizer and prove/check its output equality. Re-run all
    output-DAG and timing gates.
13. Implement recipe realization, final type checks, and atomic commit.
14. Add success, stable-failure, projection, lookup, and cycle caches, measuring each cache's hit rate
    and retained memory.
15. Add correctness, rollback, capture-safety, user-defined-rule, irrelevant-rule, and normalization
    tests.
16. Run the complete benchmark matrix, retain a reviewed baseline, and optimize only from measured
    phase and deterministic-work data.

The first end-to-end milestone should support identity, constants, multiplication, proper-subset
projection, and a leading let. It should already produce normalized shared output and a fully checked
proof through the same public theorem-registration path used by user-defined operations. The three
size-three examples and a repeated-squaring scaling prefix must pass at this milestone; later rules
should not require changing the core invariants.
