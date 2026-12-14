# `autodiff`, `derive_ad_structure` and the derivative notation

Three front ends over the engine (`docs/design/engine.md`) and `assuming` (`docs/design/tensor-rules.md`):
`autodiff` makes a user function an AD primitive (`NumLeanAD/Meta/Autodiff.lean`), `derive_ad_structure` makes a
structure a vector space the engine differentiates through (`NumLeanAD/Meta/Deriving/`), and `∂`, `∇`, … write
derivatives (`NumLeanAD/Meta/Notation/Deriv.lean`). Engine limits are cited as `E<n>`
(`docs/design/engine-limits.md`).

## `autodiff`: a user function as a primitive

```
@[autodiff x]
def loss {n : Nat} (A : R^[n, n]) (x : R^[n]) : R := (A *ᵥ x).dot x
```

or `autodiff loss in x` after the definition. A primitive is differentiated once; a program that calls it then
differentiates through its rule and calls its derivative program, instead of differentiating its body again. That
keeps the engine's work and the size of the derivative programs proportional to the source, not to the call tree.

**Requirements.** `foo` is a definition with a binder `[RealModelOps R Rs]`. The named arguments are one to four
explicit binders whose types are modules over `R`: `R`, `Tensor R I`, `SmallTensor R s`, products of those
(`isModuleType`). Every other binder is fixed. No binder and not the result type may depend on a named argument. More
than four is rejected (the arity lemmas stop at `fn_rule_of_uncurried₄`); further arguments are grouped in a pair.

### What is generated

For `foo … (x : X) (y : Y) … : W` with the named arguments `x y` (three and four arguments take the right-nested pairs
`X × (Y × Z)`, …; one argument has no pair):

| Name | What |
|---|---|
| `foo.revDeriv : W × (W → X × Y)` | the value and the pullback at `(x, y)`, with exactly `foo`'s binders |
| `foo.fwdDeriv : X × Y → W × W` | the value and the tangent |
| `foo.arg_xy.HasRevFDeriv_uncurried`, `HasFwdFDeriv_uncurried` | the programs are the derivatives of `fun p => foo … p.1 p.2 …` |
| `foo.arg_xy.HasRevFDeriv_rule`, `HasRevFDerivUpdate_rule`, `HasFwdFDeriv_rule` | `@[data_synth]` `fn` rules, one premise per named argument |
| `foo.revDerivUpdate : W × (W → X → X)` | the pullback adds into a given cotangent in place (one argument; a tuple for several) |
| `foo.arg_x.HasRevFDerivUpdate_simple_rule` | one argument: a `simple` rule at priority 1100 |
| `foo.uncurried`, `foo.arg_xy.HasRevFDerivUpdate_tuple_rule` | several arguments: the `simple` rule over the tuple, priority 1100 |

The programs are `assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in revFDeriv R Fu pt
rewrite_by cs`: operations-tier, compiled, runnable at `Float64`. The default `cs` is

```
simp -zeta only [foo, for_all_simp, ad_inline]
simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, vecFwdFDeriv_simproc, ops_simp]
```

`-zeta` keeps the `let`s of `foo`'s body, which the engine's `let_rule` shares. The accumulating program uses
`revFDerivUpdate_simproc` in place of `revFDeriv_simproc`, also inside a user's `(conv := …)`.

The theorems are at the lawful tier: `foo`'s remaining binders, `[ToReal R] [LawfulROps R] [LawfulTensorRingOps Rs R]
[LawfulTensorKernelOps Rs R]`, the `(assuming := …)` binders, and `letI := rclikeOfOps R`. The lawful tier is in its
component form because the rule compiler cannot read a bundled `[LawfulRealModelOps R]`, which occurs only under a
projection (E5). An uncurried theorem is proved by the `conv` on the goal (each step under `try`), then the engine,
then the program against the engine's output (`simp -zeta only [foo.revDeriv, ops_simp]; try rfl`). The rules follow
from it by the arity lemmas `NumLeanAD.Autodiff.<Rel>.fn_rule_of_uncurried₁` to `₄`
(`NumLeanAD/AD/*/Uncurry.lean`). After registration the command checks that each rule compiled to a selectable kind
under the head `foo`, and fails otherwise.

The `fn` rules follow the `Prod.mk.arg_a0a1` convention: the first premise `HasRevFDeriv`, the others
`HasRevFDerivUpdate`, so the pullback accumulates and builds no sum of vectors.

### The invariant

**The programs carry `foo`'s binders and nothing more; every extra assumption goes to the theorems.** `assuming`
checks this and names a survivor. The `(assuming := …)` binders are in scope while the programs are synthesized (the
discharger finds them, the `conv` can rewrite with them), but the programs must not depend on them.

### Decisions

* **One context per primitive.** Every program, statement and proof of a primitive is elaborated in one context: the
  theorems' binders and one let-bound local instance `inst := rclikeOfOps R`, inlined wherever it is used
  (`Assuming.elabInContext`, `inlineScalarInsts`). An instance of the domain is synthesized once for all of them (the
  cache is keyed by local instances; a `letI` per statement solved every problem again). The goal the simproc hands
  the engine for the program is term for term the goal of `data_synth` in the theorem, so under `DataSynth.withMemo`
  the derivation is synthesized once.
* **Programs irreducible after their theorems** (`sealProgram`; `(reducible := true)` opts out). The proofs of a
  caller's rules then compare calls by their arguments instead of unfolding the call tree, whose cost doubled per level
  of nesting (E13). This binds the elaborator, not the kernel (E24).
* **Programs `@[inline]` for the compiler** (`addDefinition`; not `foo.Tape`): a caller does not compute an unused value
  or allocate a pullback closure it applies at once (E32). Projections of tuples are hoisted first
  (`HoistProj.hoistProjections`), so an update of a component does not copy it.
* **The accumulating form** routes a cotangent into the caller's accumulator in place (E17). For one argument the
  `simple` rule applies when the argument is the engine's variable or a projection chain of it
  (`HasRevFDerivUpdate.restrict`, `restrict.Prod.fst`/`snd`); elsewhere the `fn` rule applies through `comp`. For
  several arguments the tuple rule applies when the arguments are disjoint projection chains
  (`HasRevFDerivUpdate.restrictLens`).
* **`fn` rules for the programs, not unfolding.** A program calling `foo` has `foo.revDeriv` in its output and no
  inlined body.
* Rejected: an option `(seal := true)` hiding each program behind an `opaque` with `implemented_by`. It made nested
  primitives build but hid the mismatched comparison in the kernel instead of removing it (E24).
* Rejected: a pullback per argument from one forward pass, run in turn on one cotangent, for overlapping arguments
  (`two i x x`). It needed a second assembly path in the engine, and the emitter could not remove the other
  arguments' writes through a nested call or a loop (E37).

### Options

Options may be given in any order, to the command and to the attribute alike.

* `(conv := cs)` replaces the `rewrite_by` sequence, e.g. to unfold a helper that is not `@[ad_inline]`, to rewrite
  with a hypothesis, or to unfold a `(reducible := true)` primitive's program. Also applied, step by step under `try`,
  to the goal of the uncurried theorems.
* `(disch := tac)` adds `tac` to the engine's discharger (`docs/design/engine.md`), in the programs (every `simp` step
  without a discharger of its own gets it, `withDisch`) and in the theorems. `scalar_ne_zero` is always tried after it.
* `(assuming := bs)` adds binders to the theorems, the rules and the `assuming` block of the programs. A caller whose
  rule uses `foo` must provide the same hypotheses.
* `(rules := …)` selects the relations: `rev`, `fwd`, `tape` (implies `rev`; `docs/design/tape.md`), `vfwd` and
  `svfwd` (dense and sparse vectorized forward mode, `foo.vecFwdDeriv`, `foo.sparseVecFwdDeriv`;
  `docs/design/vectorized.md`). The default is `rev fwd`.
* `(reducible := true)` keeps the programs unfoldable.
* `(unsafe := true)` closes a side condition no discharger proves with `sorry` (`data_synth.sorrySides`); Lean reports
  the `sorry`.
* `(subsets := true)` also differentiates `foo` in every proper subset of the named arguments (`foo.arg_b.revDeriv`,
  …), each with the others fixed. The engine picks the program of the arguments that depend on its variable at a call
  (`Fwd.tryLens`), so nothing is computed for a constant argument (E37). `2ⁿ − 2` more syntheses for `n` arguments;
  not for recursive functions; a nested primitive needs the option itself.

### Structural recursion on `Nat`

A `foo` defined by the two equations `0` and `n + 1` of one natural number, with one named argument, gets
`foo.revDeriv.base`, `foo.revDeriv.step` (synthesized with the level below as a local rule) and `foo.revDeriv` over
`natRecOn`, a compiled recursor; the uncurried theorem is by induction (`Context.addRecursive`). No concrete size
reaches the elaborator or the kernel. Unrolling (`det6`, `det7`, … each calling the previous rule) was abandoned: the
kernel cost grew by about a factor `N` per size (E24). `normalizeNatAdd` rewrites `m + 1 + 1` to `m + 2` so that a
rule stated on `R^[m + 2, …]` matches (E26). Other recursion is rejected; loops are `for_all_fast`. Limits: one named
argument, no accumulating form, no tape form, no `subsets`, and the other binders must not depend on the recursion
variable (E38).

### Errors

A failure names its step: the program (the engine's message, or `assuming`'s survivor), a side condition left as
`sorry` (its statement), the uncurried theorem (the program and the engine's output differ), or the rule's
compilation (kind `other`).

### Tests

`Tests/NumLeanADNumLeanTests/AutodiffTest.lean`: the generated programs and rules pinned, the rules applied inside a
bigger function, extracted gradients at `Float64` against exact gradients and finite differences, the rejections, the
options. The GradBench primals (`Benchmarks/NumLeanADGradBench/`) are the large users.

## `@[ad_inline]`

A small helper tagged `@[ad_inline]` is unfolded by the default `conv` and differentiated as part of the caller. A
helper with an expensive body or many callers should be an `@[autodiff]` primitive instead: its derivative is then
computed once and called.

## `derive_ad_structure`

```
structure Particle (X : Type) where (pos vel : X)
derive_ad_structure Particle (scalar := R)
```

A structure gets the instances and rules a `Tensor` has, by treating it as the right-nested product `P` of its field
types.

**Two tiers, one set of instances.** The command generates the operations tier (`instAdd`, `instSub`, `instNeg`,
`instZero`, `instSMul`, `instInhabited`, componentwise over the component classes of the field types, with `add_def`,
`zero_def`, `smul_def` and the `@[ops_simp]` lemmas `<field>_zero`) and the Mathlib tier (`instNormedAddCommGroup`,
`instNormedSpace`, `instInnerProductSpace`; `AdjointSpace` follows). The Mathlib tier's `toAdd`, `toZero`, `toNeg`,
`toSub`, `toSMul` are the operations-tier instances at instances transparency; otherwise a rule's output `dv + dw`
would carry a lawful-tier `Add` that `assuming` cannot normalize.

**The equivalence.** `S.prodEquiv : ProdEquiv R S P` (`Deriving/ProdEquiv.lean`), with `map_add`, … all `rfl`. From it
the instance-reducible `addCommGroup`, `module`, and the inner product `⟪a, b⟫ := ⟪e a, e b⟫` of `P`. The norm is the
`L₂` norm `‖a‖ = √(re ⟪e a, e a⟫)`, induced along `toLp ∘ e : S → WithLp 2 P`, so `S` is a genuine
`InnerProductSpace`: for `Vector3 R`, `‖v‖² = |v.x|² + |v.y|² + |v.z|²`. Rejected: `NormedAddCommGroup.induced` along
`e` itself, which is `Prod`'s sup norm; `InnerProductSpace.Core.toNormedAddCommGroup`, a plain `def` whose
`toAddCommGroup` is not reached at instances transparency. NumLean's proxy equivalence of a structure
(`ensureProxyEquivExposed`) was not used: it packs the fields as a `Sigma` whatever the proxy type, so it fails for a
proxy of nested `Prod`s; the command builds its own.

**The rules.** Per relation (`HasFwdFDeriv`, `HasRevFDeriv`, `HasRevFDerivUpdate`):
`S.<field>.arg_self.<Rel>_simple_rule` (the projection; the update writes one field, `{ dv with x := dv.x + dr }`) and
`S.mk.arg_a0…aₙ₋₁.<Rel>_comp_rule` (the constructor). Proved by `comp_rule` from the `Prod` rules and the transport
lemmas `ProdEquiv.hasFwdFDeriv_toFun`, … (`e` and `e.symm` are their own derivatives and each other's adjoints).

**The engine sees through it (E36).** The command registers the structure (`@[data_synth_struct]`) and generates per
field `S.<field>.lens`, transported from the product's lens by `ProdEquiv.lens`, and from it the restriction and the
lens step the engine finds by name. A constructor is a virtual value in the emitter and a field read a step of a
projection chain, so a read of an entry of a field writes that entry of the field's cotangent in place.

**The scalar.** `(scalar := R)` names it: a parameter of `S` (`Vector3 (R : Type)`; optional when `S` has one
parameter), or a fresh name, in which case every declaration takes `{R : Type} [RCLike R]` and every non-scalar
parameter that is a field type `[NormedAddCommGroup X] [NormedSpace R X] [Inner R X] [AdjointSpace R X]`.

**Limits.** A concrete scalar (`structure Vec3 where (x y z : Float64)`) is not supported. Fields must be the
parameters or concrete types with the three Mathlib classes (no `Nat` or `Bool` fields), not dependent, at least two.
`nsmul`/`zsmul` are transported, not operations-tier. With a fresh scalar, `NormedAddCommGroup (Particle X)` depends on
`R`, which the type does not determine, so the engine finds it only with `RCLike R` as a local instance (`assuming`
provides one; a goal with an inlined `letI` does not; E8).

Tests: `Vector3Test.lean` (the scalar a parameter) and `ParticleTest.lean` (a fresh scalar, `X := R^[3]`): the
generated names, the two tiers' coincidence by `rfl`, the engine's output, the extracted program at `Float64`.

## The derivative notation

`NumLeanAD/Meta/Notation/Deriv.lean`, the notation of old SciLean over NumLeanAD's derivatives. The scalar `K` is set
per file or section by `set_default_scalar K`.

| Notation | Means |
|---|---|
| `∂ x, f x` | `fderiv K (fun x => f x)`, `deriv` when `x` is the scalar |
| `∂> x, f x` | `fwdFDeriv K (fun x => f x)` |
| `<∂ x, f x` | `revFDeriv K (fun x => f x)` |
| `∇ x, f x` | `fun x => (revFDeriv K f x).2 1`, the gradient of a scalar function |

Each takes the function directly (`<∂ f`, `<∂ f x`) or binders: `x`, `x : X`, `(x := a)` at a point,
`(x := a; da)` also in a direction (for `∂`, `∂>`). Several variables, `∇ (x := a) (y := b), f x y`, are one variable of
the product; the point and the direction are given for every variable or for none.

**Computing forms.** `∂>!`, `<∂!`, `∇!` are the same term followed by `rewrite_by autodiff`; `∂!` is the tangent of
`∂>!` (direction `1` at a scalar variable). The conv tactic `autodiff` unfolds `@[ad_inline]` helpers and
`for_all_simp`, runs the simprocs with `scalar_ne_zero` as the discharger, applies `ops_simp`, and moves a projection or
application of the computed program inside its `let`s (`letProj`, `letProjFst`, `letApp`), so `(revFDeriv K f a).2 1`
becomes the pullback's body at `1` with the shared `let`s kept.

**The scalar's view** (`scalarView`):

* `RCLike K` is an instance (`ℝ`): nothing is added.
* `[ToReal K] [LawfulRealModelOps K]` are in context: every form gets `letI := rclikeOfOps K`.
* only `[RealModelOps K Ks]`: the `!` forms compute under `assuming lawful K in …`; a plain form is an error, since an
  uncomputed derivative would depend on the lawful assumptions.

So a program is `def g … := ∇! (x' := x), f x'` and a fact about it is stated with the lawful classes in context and
`∇ (x' := x), f x'`, with no `assuming` or `letI` written by hand. `let' (x, y) := v; b` (`Notation/LetPrime.lean`)
binds the components of a pair by projections instead of a `match`. Tests: `Tests/NumLeanADNumLeanTests/
NotationTest.lean`.

## Open

* **`autodiff` of a recursion**: one named argument, no accumulating or tape form, binders independent of the level
  (E38).
* **Overlapping arguments** (`two i x x`) build full-size cotangents per call (E37).
* **Nested primitives in the kernel.** Irreducibility binds the elaborator only; a mismatched comparison in the engine's
  proof can still make the kernel evaluate nested programs (E24).
* **Large entrywise bodies.** The uncurried theorem's final `rfl` zeta-expands both telescopes; four entrywise RK4
  stages exceed the heartbeat budget, so `ode` writes its stages as tensor sums (E13). Proposed: compare the
  normalized engine output syntactically, or prove the program equal binding by binding.
* **`derive_ad_structure`**: a concrete scalar; an `R`-free norm for a fresh scalar (the `L₂` norm of the fields'
  norms through `WithLp 2`, with only `InnerProductSpace R` and `AdjointSpace R` depending on `R`), which would close
  E8.
* **Domain-restricted derivatives** (`foo.domain`, `HasRevFDerivOn`): `docs/design/tensor-rules.md`, "Open".
