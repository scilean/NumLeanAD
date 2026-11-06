# Forward derivative tactic plan

## Objective

Implement a tactic that solves goals of the form

```lean
HasFwdDeriv 𝕜 f x y xdx ?ydy
```

by computing an expression for `?ydy` and, in normal mode, constructing a proof of the resulting
`HasFwdDeriv` proposition.

The tactic is driven primarily by the symbolic expression `y`. The mathematical function `f`
remains in the goal to justify the derivative, while `xdx` is the complete generated dual input and
must remain opaque enough to preserve shared `let` bindings.

This will be a project-specific tactic. The output-parameter version of `fun_prop` is an unmerged
Mathlib pull request and is not available in the stock Mathlib version used by this project.

## Proposed modules

```text
NumLeanAD/Meta/Tactic/FwdDeriv/Types.lean
NumLeanAD/Meta/Tactic/FwdDeriv/Decl.lean
NumLeanAD/Meta/Tactic/FwdDeriv/Theorems.lean
NumLeanAD/Meta/Tactic/FwdDeriv/Dependency.lean
NumLeanAD/Meta/Tactic/FwdDeriv/Projection.lean
NumLeanAD/Meta/Tactic/FwdDeriv/Core.lean
NumLeanAD/Meta/Tactic/FwdDeriv/Elab.lean
NumLeanAD/Meta/Tactic/FwdDeriv.lean
```

The implementation will take useful ideas from:

```text
SciLean/Tactic/DataSynth
NumLean/Tactic/ApplyRuleSets
Mathlib/Tactic/FunProp
```

but will remain specialized to `HasFwdDeriv` and its symbolic/dual-expression invariants.

## Goal and result representation

The caller's output metavariable must not be assigned during speculative search. Internally, the
goal will abstract the final output argument, conceptually producing

```lean
fun ydy => HasFwdDeriv 𝕜 f x y xdx ydy.
```

The stable internal goal records at least:

```text
the output-abstracted proposition
the scalar field 𝕜
the mathematical function f
the symbolic input x
the symbolic output y
the complete dual input xdx
```

A successful search returns:

```lean
structure FwdDerivResult where
  ydy   : Expr
  proof : Option Expr
```

The original output metavariable is assigned only after one candidate and all of its recursive
premises and side conditions have succeeded.

## Rule registration and database

Rules will use a project-specific attribute:

```lean
@[fwd_deriv]
theorem hasFwdDeriv_mul ...
```

Registration will:

1. Telescope the theorem declaration.
2. Confirm that its conclusion is a `HasFwdDeriv` proposition.
3. Locate the symbolic `y` and generated `ydy` arguments.
4. Record theorem priority and registration order.
5. Insert the theorem into a normal `DiscrTree` using the symbolic `y` argument as the main key.

A normal `DiscrTree` is sufficient. The tactic primarily matches the syntax of `y`, so the
eta-aware alternatives and lazy entries of `RefinedDiscrTree` are unnecessary overhead here.

For example, the multiplication rule is keyed by a symbolic expression of the form

```lean
e₁ * e₂
```

and the addition rule by

```lean
e₁ + e₂.
```

Rules with broad symbolic keys, especially composition, are fallback candidates. Candidate order
will be

```text
priority descending
registration order ascending
```

Specific primitive rules will receive higher priority than broad fallback rules.

The generated output `ydy` is not part of the key. It is an output that theorem unification must
compute.

## Main recursive algorithm

For a goal

```lean
HasFwdDeriv 𝕜 f x y xdx ?ydy
```

the tactic performs these steps in order:

1. Compute which ordered free variables represented by `x` occur in `y`.
2. If `y` depends on none of them, apply the constant rule.
3. If `y` is definitionally equal to `x`, apply the identity rule.
4. If `y` depends on a proper subset, apply the one-shot projection rule and recurse over the
   compressed context.
5. If `y` has a leading `let`, apply the dedicated let rule.
6. If `y` has a leading function binder, apply the pi rule.
7. Otherwise query the `DiscrTree` using `y`.
8. Try matching candidate theorems transactionally.
9. Recursively synthesize all `HasFwdDeriv` premises.
10. Synthesize type classes and prove all ordinary proposition side conditions.
11. Reject candidates with unresolved required metavariables.
12. Commit the generated `ydy` and proof only after complete success.

The structural ordering is intentional. Dependency reduction occurs before inspecting `let` or
lambda syntax so that recursive differentiation always uses the smallest relevant context.

## Dependency analysis

The tactic expects the entry context to use the right-associated convention

```text
x = x₁ × (x₂ × (... × xₙ)).
```

It will flatten this expression into an ordered list of context variables and cache, for each
symbolic expression, the dependency bitset

```text
freeVariables(expression) ∩ {x₁, ..., xₙ}.
```

The cache must retain the exact subset, not only whether all variables occur. This supports:

```text
constant detection
one-shot projection
sparse dependency sets
repeated subexpression reuse
```

Variable order comes from the structure of `x`, not generic free-variable traversal order.

## One-shot projection

If `y` uses only a subset of a potentially large context, the tactic constructs one compressed
domain instead of recursively combining many `fst`, `snd`, and pairing rules.

For a used context `X₁` and omitted context `X₂`, it generates

```text
p₁  : X → X₁
p₂  : X → X₂
q   : X₁ → X₂ → X
dp₁ : TX →L[𝕜] TX₁.
```

The generated forward input is one whole expression:

```lean
let x₁ := p₁ xdx.1
let dx₁ := dp₁ xdx.2
(x₁, dx₁)
```

The recursive AD call then runs only over `X₁`.

The initial implementation will support the right-associated product contexts generated by the
tactic. Projection plans and their structural proofs will be cached by context shape and dependency
bitset.

Before implementing the tactic core, an exact `HasFwdDeriv` projection theorem and its structural
certificate will be added and tested. The tactic will apply that theorem once rather than exposing
a chain of projection rules to recursive search.

This design is also required for efficient future reverse mode: omitted variables disappear before
recursive differentiation and are restored once using a zero injection such as `q dx₁ 0`.

## Let handling

For

```lean
let y := g x
body
```

the tactic constructs

```text
g : X → Y
f : Y → X → Z.
```

The new body context is `Y × X`, with the newly introduced variable on the left and the complete
old context on the right. Repeated lets therefore produce

```text
X₁ × (X₂ × (X₃ × ...)).
```

The dual body input preserves sharing:

```lean
let (y, dy) := ydy
let (x, dx) := xdx
((y, x), (dy, dx))
```

The structural theorem will be unified before recursively solving its child derivative goals. This
avoids expensive recursion for an incompatible let decomposition.

## Pi handling

For a symbolic output with a leading lambda

```lean
fun i => body
```

the tactic will:

1. Introduce `i` into the local context.
2. Build the pointwise `HasFwdDeriv` subgoal.
3. Recursively synthesize its complete dual output.
4. Abstract the output and proof over `i`.
5. Apply `hasFwdDeriv_pi`.
6. Assemble the generated pair with `Equiv.arrowProdEquivProdArrow`.

The first implementation uses `[Fintype I]`, matching the current theorem library.

## General theorem application

Each candidate attempt is transactional:

1. Save the current metavariable state.
2. Instantiate theorem universe parameters.
3. Telescope theorem arguments.
4. Create fresh candidate-local output metavariables.
5. Unify the theorem conclusion with the internal goal.
6. Repeatedly process unresolved theorem arguments until no further progress is possible.
7. Recursively solve `HasFwdDeriv` arguments.
8. Run type-class synthesis for instance arguments.
9. Run `autoParam` tactics where present.
10. Prove ordinary proposition arguments using assumptions or a configurable discharger.
11. Reject remaining unresolved required metavariables.
12. Restore the saved metavariable state on any failure or exception.

The fixed-point argument pass is important because one argument can become inferable only after a
later recursive derivative premise has assigned additional metavariables.

## Side conditions

Side conditions are semantically significant and must always be proved. For example, a rule with

```lean
h : x ≠ 0
```

is applicable only if the tactic can discharge `h`.

Both full and synthetic proof modes will run exactly the same:

```text
candidate lookup
conclusion unification
recursive HasFwdDeriv synthesis
type-class synthesis
ordinary proposition discharge
autoParam execution
candidate rejection and backtracking
```

Synthetic mode must never replace a side condition with `sorry` merely to make a rule applicable.
Its generated `ydy` must be the same as full mode for the same goal and configuration.

## Proof modes

The configuration will support

```lean
enum ProofMode
  | full
  | synthetic
```

Full mode constructs the complete nested theorem application and returns a normal proof.

Synthetic mode performs the complete validated search, including recursively proving all side
conditions. Once a recursive premise or side condition has succeeded, its proof expression may be
discarded instead of being retained in the final nested theorem application. Candidate selection
and generated output remain identical to full mode.

If theorem argument types depend on proof arguments, the implementation may need temporary
synthetic proof expressions internally after the real proof has succeeded. These temporary terms
must only represent already-validated propositions; they must not bypass proof search.

To close an ordinary tactic goal in synthetic mode, the final proposition requires a synthetic
placeholder proof. This mode is intentionally for profiling only and will be clearly marked as
unsound. A normal full-mode run remains required for correctness.

The implementation will include differential tests asserting that full and synthetic modes produce
definitionally equal generated `ydy` expressions across the complete benchmark suite.

## Data-only command

A command such as

```lean
#fwd_deriv HasFwdDeriv 𝕜 f x y xdx _
```

will run the same validated synthesis and report the generated `ydy` without creating a theorem.
It provides the cleanest way to profile output computation independently of final proof storage and
kernel checking.

The command will support the same rule database, side-condition discharger, recursion limits, and
profiling configuration as the tactic.

## Caching

The tactic state will contain:

```text
dependency cache
projection-plan cache
candidate-lookup cache
successful synthesis cache
stable failure cache
in-progress cycle set
```

Only output-abstracted and sufficiently instantiated goals will be cached. Failures caused by step
or recursion limits will not be cached. Successful cached results must not contain unresolved
metavariables and must be valid in the current local context.

## Tactic interface

Normal use:

```lean
by
  fwd_deriv
```

Configured use:

```lean
by
  fwd_deriv (proof := full) (maxSteps := 10000)
```

Profiling-only synthetic mode:

```lean
by
  fwd_deriv (proof := synthetic) (profile := true)
```

Proposed trace classes:

```lean
set_option trace.Meta.Tactic.fwd_deriv true
set_option trace.Meta.Tactic.fwd_deriv.rules true
set_option trace.Meta.Tactic.fwd_deriv.profile true
```

## Profiling statistics

The tactic will collect counters without pretty-printing large expressions unless detailed tracing
is enabled:

```text
goals entered
dependency-cache hits
projection count and compressed dimensions
DiscrTree lookups
candidates returned
candidates attempted
conclusion-unification failures
recursive-premise failures
side-condition failures
type-class failures
successful rules by name
success-cache and failure-cache hits
maximum recursion depth
generated output expression size
generated proof expression size
cumulative time per rule
```

## Correctness tests

Create dedicated tests covering:

```text
identity
constants
addition, subtraction, and negation
constant and variable scalar multiplication
multiplication
pairing, fst, and snd
composition
dependent and nested lets
apply
pi
finite sums
inner products
squared norms
local HasFwdDeriv assumptions
side-condition success and failure
failed candidates followed by successful fallback rules
full/synthetic output equivalence
```

Every important generated-output test will also have a full-mode test against an explicit expected
output.

## Projection tests

Use contexts with sizes

```text
2, 4, 8, 16, 32, 64, 128
```

and test:

```text
one variable used
a small contiguous subset
a sparse subset
all variables used
no variables used
```

The profile should show one projection step and recursive work proportional to the used context,
not the original context.

## Scaling benchmarks

Following the tests in `ComputingDerivatives/HasFwdFDerivAt.lean`, benchmark:

```text
left-associated multiplication with 3, 5, 9, 17, 33, and 65 factors
balanced multiplication with 4, 8, 16, 32, and 64 leaves
nested lets at depths 4, 8, 16, and 32
Pi outputs over Fin 1, 2, 4, 8, 16, and 32
finite sums with 1, 2, 4, 8, 16, and 32 terms
nested projections at depths 2, 4, 8, and 16
missing-rule failures at increasing expression sizes
```

Include the 9-factor and 33-factor repeated multiplication examples and compare fully expanded
outputs with shared-let outputs.

## Benchmark modes

Measure every major benchmark family in:

```text
full proof with normal kernel checking
full proof with debug.skipKernelTC
synthetic proof mode
data-only #fwd_deriv mode
```

Use Lean's command and structured profilers:

```lean
set_option profiler true
set_option profiler.threshold 0

set_option trace.profiler true
set_option trace.profiler.threshold 0
```

Cold whole-process measurements will be kept separate from warm in-process tactic measurements.
Report median runtime across repeated runs together with candidate counts, recursion depth, generated
output size, and proof size.

The primary performance target is approximately linear search behavior in expression size.

## Implementation order

1. Add and verify the exact one-shot projection theorem.
2. Define tactic goal, result, configuration, state, and statistics types.
3. Implement `HasFwdDeriv` goal recognition, output abstraction, and delayed commit.
4. Implement ordered context flattening and dependency bitsets.
5. Implement constant, identity, and one-shot projection dispatch.
6. Implement dedicated let and pi processors.
7. Implement `@[fwd_deriv]` registration and the normal `DiscrTree` database keyed by `y`.
8. Register the existing derivative rules with explicit priorities.
9. Implement transactional theorem application and fixed-point recursive argument discharge.
10. Add dependency, projection, candidate, success, failure, and cycle caches.
11. Implement full and synthetic proof modes with identical validated search.
12. Implement `#fwd_deriv`.
13. Add correctness and full/synthetic equivalence tests.
14. Add scaling benchmarks and profiling.
15. Optimize based on measured lookup, candidate, recursion, and proof-construction costs.
