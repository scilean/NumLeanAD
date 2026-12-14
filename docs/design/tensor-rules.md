# The rules of NumLean's `Tensor`: decisions and open items

`NumLeanAD/Rules/NumLean/` holds the derivative rules of NumLean's `Tensor`, `SmallTensor`, `for_all_fast` loops and
`Platform.select`; the file map is in `AGENTS.md`. This document holds the decisions behind them, the alternatives that
were rejected, what is proved and what is open. The engine that applies the rules is `docs/design/engine.md`; the
limits of the engine that the rules work around are `docs/design/engine-limits.md` (cited as `E<n>`); `autodiff`,
which turns a user function into a rule, is `docs/design/autodiff.md`.

## Two tiers of the scalar

A NumLean program is generic in a real scalar `R` with `[RealModelOps R Rs]`: the operations, which `Float64` has.
`Float64` has no laws beyond the rounding laws. The AD relations (`HasFwdFDeriv`, `HasRevFDeriv`,
`HasRevFDerivUpdate`) are stated over `[RCLike K]` and Mathlib's normed spaces, and `Tensor` has those only at the
lawful tier `[ToReal R] [LawfulRealModelOps R]`. So no derivative can be stated at `Float64`.

* **Rules are Mathlib-typed theorems at a generic lawful `R`.** Nothing is special to `ℝ` or `Float64`. A rule takes
  `letI := rclikeOfOps R`, which puts `R^[n]` in the analytic hierarchy: `NormedSpace R`, `InnerProductSpace R` with
  `inner x y = x.dot y` by `rfl`, and `AdjointSpace R` through NumLean's instance of an inner product space
  (`Rules/NumLean/Basic.lean` pins these at a generic `R` and at `ℝ`).
* **Programs use the operations classes only.** A derivative program is computed under the lawful assumptions and then
  freed of them by `assuming` (below). Running it at `Float64` is instantiation; its theorem holds at every lawful
  scalar.
* An axiom `RCLike Float64` was rejected: NumLean admits no axioms.

`rclikeOfRCOps R : RCLike R` is NumLean's bridge. It is a `def`, not an instance, because `RCLike` has a
`semiOutParam`. NumLeanAD states everything with its wrapper `rclikeOfOps R` (`@[instance_reducible]`): NumLean's
`rclikeOfRCOps` is `@[reducible]`, the engine's matcher unfolds it into a structure literal, and a rule stated with it
cannot expose `[ToReal R] [LawfulROps R]` to the pattern compiler. At instances transparency the wrapper still unfolds,
so `assuming`'s normalization and the `rfl`s at `ℝ` see through it.

`starOfRCOps` (priority `high`) gives `Star K` from the operations ahead of Mathlib's path through `StarRing`. With
`rclikeOfOps R` in scope, instance search otherwise takes Mathlib's path, which costs millions of heartbeats per
`AddCommGroup` of a tensor (NumLean's `Tensor.instAddCommGroup` takes `Star R`). The instance found is the operations'
`star`, so `assuming` has one instance fewer to normalize.

`AdjointSpace`, `HasAdjoint`, `adjoint` and the norms (`‖x‖₂`, `‖x‖₂²` of `RNorm`) are NumLean's. `AdjointSpace K X` is
a proposition about a given `[Inner K X]`, so every space of a reverse relation carries both instances, and the laws are
found for whatever inner product the space has. A rule file opens the names it uses, never `open NumLean` wholesale.

## `assuming`

```
def gradDot {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x y : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => x.dot y) x).2 1
  rewrite_by simp only [revFDeriv_simproc, ops_simp]
```

`NumLeanAD/Meta/Tactic/Assuming.lean`, after SciLean's `rewrite_by … assuming`. The binders are the assumptions:
hypotheses and local instances, and a binder with a value `(x : T := v)`, which becomes `letI x : T := v` around the
term. The value is inlined, so the term is elaborated exactly as a statement with `letI := rclikeOfOps R` is: the
engine matches a rule's instance arguments structurally, and an instance found through a local variable is another
term. During `rewrite_by` the let-bound assumptions are also local instances, so that the engine can synthesize the
instances of types its rules introduce (`NormedAddCommGroup (X × A)` for a fold's state); their occurrences are
replaced by the values afterwards.

The result must be free of the assumptions:

1. **Instance normalization.** Every subterm in an instance position that depends on an assumption, and whose type
   does not, is synthesized again outside the assumptions. It is replaced when the two are definitionally equal at
   instances transparency. This is needed because the engine fills a rule's `[NormedSpace K X]` with a lawful-tier
   instance whose `SMul` is the operations' `SMul` only up to unfolding instances. The pass runs on the output, outside
   the engine's hot path.
2. **Check.** Anything still mentioning an assumption is an error naming the first instance subterm that could not be
   normalized (with the reason) or the first assumed variable left.

Decisions:

* The term is parsed at precedence 2, above NumLean's trailing `term rewrite_by convSeq` (precedence 1), so `assuming
  bs in t rewrite_by cs` is always `assuming`'s own `rewrite_by`. Read the other way, `t` was rewritten with the
  let-bound variable as its instance and no `simple` rule at the scalar matched (E6).
* The definition keeps only the rewritten term, so the equation `t = t'` goes to the kernel as an auxiliary theorem
  (`rewriteBy`). Without it, no proof of a synthesized program in a `def` would ever be checked (E23).
* `assuming lawful R in t rewrite_by cs` (`Meta/Notation/Deriv.lean`) is short for the binders above.
* `Assuming.elabInContext` runs the same steps in a context that is already open; `autodiff` elaborates all programs
  and statements of a primitive in one such context.
* `set_option trace.NumLeanAD.assuming true` shows each step; `set_option NumLeanAD.assuming.check false` logs the
  final error instead of failing.

## The simp sets: `ops_simp`, `for_all_simp`, `ad_inline`

Declared in `Rules/NumLean/SimpAttr.lean`, tagged where the lemmas are proved.

* **`ops_simp`** brings a derivative at a lawful real scalar to the operations tier. The engine's scalar rules are
  stated over `[RCLike K]` and write `conj y • dy`; at a real scalar `conj` is the identity and `•` on `R` is `*`, and
  neither `starRingEnd` nor `Mul.toSMul` has an operations-tier counterpart, so `assuming` cannot normalize them. The
  set rewrites `conj x = x` (`conj_eq_self`), `a • b = a * b`, the units of the seed `dy = 1`, `0 + dx`, `Fin.rev_rev`,
  `getElem_zero`, and the zero fields of structures (`MProd`, `derive_ad_structure`). Usage: `simp only
  [revFDeriv_simproc, ops_simp]`.
* **`for_all_simp`** (NumLean's attribute, NumLeanAD adds lemmas) brings a `for_all_fast` block to the shape of the
  `forAllInAcc` rules (below).
* **`ad_inline`** marks small helpers that `autodiff` unfolds into the caller instead of differentiating them apart.
  A helper with an expensive body or many callers is an `@[autodiff]` primitive instead.

## The shape of a Tensor rule

`Rules/NumLean/Dot.lean` is the pattern every rule follows.

* **`fn` rules**, in the shape of `HMul.hMul.arg_a0a1.*`: `fun x => (f x).dot (g x)` with one premise per argument.
  A pair-form statement `fun xy => xy.1.dot xy.2` was rejected: it compiles to no rule kind. Operations whose output
  needs no premise (`x[i]`, `exp`, `Tensor.replicate`) are `simple` rules.
* **Component classes, not the bundle.** The scalar is given as `[ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R]
  [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]`, which occur bare in the statement.
  `[RealModelOps R Rs]` occurs only inside its projections, which the pattern compiler holes, so a rule stated over it
  compiles to kind `other` (E5). A use site with the bundles instantiates the components by projection. The `Prop`
  classes are side conditions, discharged by instance synthesis.
* **A general index type** `Tensor R I` with `[IndexType I nI]` where the compiler can see it. A product index type
  hides its components' `IndexType` inside `IndexType.instProd`, so the `matMul` rules are stated on `R^[n, m]`,
  `R^[m, k]` (E4).
* **`letI := rclikeOfOps R` first**, then the normed-space binders of the domain `X` inside the statement. `letI`
  inlines the instance, so a goal stated the same way matches syntactically.
* **The three relations**, `HasFwdFDeriv`, `HasRevFDeriv`, `HasRevFDerivUpdate`, each its own rule. Vectorized
  forward mode (`VecFwd.lean`, `VecFwdSparse.lean`) is `docs/design/vectorized.md`; the tape forms (`Tape/`) are
  `docs/design/tape.md`.
* **Witnesses are operations-tier programs** built from NumLean's kernels (`dot`, `axpy`, `matVecMul`, `•`, `set`),
  never hand-written loops, and `x[i, j]` on `R^[n, m]`, never flat indices.
* **Zero laws** of the products (`dot_zero_left`, `matMul_zero_right`, …) are `@[data_synth_simp]`, so a constant
  operand leaves no `A *ᵥ 0` in forward mode. They belong in NumLean.
* **Priority 1100 for the tensor `•`.** The generic `•` rule's pullback has `conj c • dy` and `⟪x, dy⟫`, which
  `assuming` cannot normalize (E3); `HSMul.hSMul.arg_a0a1.*_tensor_rule` writes `(c • dy, x.dot dy)`. A constant scalar
  cannot be a function argument (E1), so `•` and `axpy` also have rules with the scalar as a plain argument
  (`HSMul.hSMul.arg_a1.*_tensor_rule`, `Axpy.axpy.arg_a1a2.*`), tried first.

**Proofs.** `LawfulROps R` makes `R` isomorphic to `ℝ` as a normed field (`toReal`), and the scalar functions are the
real ones read through it (`LawfulROps.exp_eq_ofReal`, …). One transport lemma, `Scalar.hasDerivAt_of_toReal`, turns
Mathlib's `HasDerivAt` of each real function into the rule at `R`. Bilinear operations (`dot`, `*ᵥ`, `matMul`, `cross₃`)
are `IsBoundedBilinearMap`s with their adjoints proved separately (`hasAdjoint_dot_right`, …).

**What is proved.** Every rule in `Rules/NumLean/` is proved; the directory contains no `sorry`. A statement believed
false stays `sorry` with a `-- FALSE/INCOMPLETE: <why>` comment, never patched silently.

## Side conditions

The division, `log` and `sqrt` rules carry `∀ x, g x ≠ 0` over the whole domain. A condition no discharger proves
fails the rule. `set_option data_synth.sorrySides true` closes it with `sorry` (exploration only); a test that is not
about it uses `silent_sorry` (`Tests/NumLeanADTests/SilentSorry.lean`).

* **A constant divisor** has its own `fn` rules with no condition (`Rules/NumLean/DivConst.lean`): `y / c = y * c⁻¹`
  holds for every `c`, `c = 0` included.
* **A divisor positive everywhere** is discharged by `scalar_ne_zero` (`Rules/NumLean/Positivity.lean`): it reads the
  scalar through `toReal`, pushes `toReal` through `+ − * / ^`, `exp`, `sumExp`, `‖x‖₂²` and numerals, and closes `0 < …` with
  `positivity`. `autodiff` always adds it to the discharger, as do the `!` forms of the notation.
* **A divisor nonzero only on the data** is the hypotheses form: a hypothesis on the data in `autodiff`'s `(assuming
  := …)`, discharged with `Scalar.ne_zero_of_pos` and `Scalar.sqrt_ne_zero_of_pos` (`Rules/NumLean/Domain.lean`), a
  value branch selected by the `conv` under the hypothesis, and the hypothesis checked on the input at run time
  (`Ba.domainCheck`, `Ht.domainCheck`). The theorems are honest conditionals, but their hypotheses are false as
  universal statements, so they say nothing about a particular input. `Tests/NumLeanADGradBenchTests/
  HypothesesUseTest.lean` checks that the proofs use the hypotheses pointwise and never to reach a contradiction.
  The pointwise form is under "Open".

## Loops: `for_all_fast`

`for_all_fast i in xs do …` elaborates to `ForAllIn'.forAllIn' xs init (fun i h acc => …)`, the accumulator last. The
engine's packed slot wants the accumulator first (E12). `forAllInAcc xs init (fun acc i h => …)`
(`Rules/NumLean/ForAllIn.lean`) is the same loop with the accumulator first, `@[inline]`, so the compiled code is
unchanged; the three rules are stated on it in the shape of the `Fin.foldl` rules, with the membership proof `h` a
binder of the premise. `for_all_simp` rewrites a `for_all_fast` block to it: the `Id` wrappers of the `do` block,
`forAllIn'` as `forAllInAcc` (`rfl`), and a `Nat`-indexed read on `R^[n]` as the `Fin n` read it is. `finOfMem` gives
the `Fin n` of an index of `0...n`.

Proof route: `forAllInAcc_eq_fin_foldl` reduces the loop to `Fin.foldl` over the positions of the range's enumeration
(through NumLean's `foldRcoNativeLoop_eq_foldl`), on the function and on the output alike, and the `Fin.foldl` rules
close the goal.

Several mutable variables are an `MProd` state. `Rules/NumLean/MProd.lean` puts `MProd` in the analytic hierarchy along
its isometry to `α × β`, gives the `MProd.mk`/`fst`/`snd` rules, and rewrites the two-variable loop to `forAllInAcc`
(`forAllIn'_mprod2_eq_forAllInAcc`). Three or more variables have no rule.

## `SmallTensor`

NumLean's `SmallTensor R s` has a fixed shape and is unrolled at `Float64`. `Rules/NumLean/SmallTensor/Basic.lean`
puts it in the analytic hierarchy at an `RCLike R`: the inner product is pulled back from `EuclideanSpace R (FinHTuple
s)` along `linearEquivFun`, and at `letI := rclikeOfOps R` NumLean's `+` and `•` are the module's. NumLean's own
`Inner R (SmallTensor R h(n))` (`dot`) is the one instance resolution finds for vectors; `instAdjointSpace` proves the
laws for it, and `inner_eq_dot` that it is the inner product pulled back.
`SmallTensor/Rules.lean` has the rules `ba` needs: `ofFn1`, reads at a `Nat` index (the bound a side condition) and at
a `Fin` index, `dot`, `cross₃`, and `•` by a varying scalar. A small vector is a value, not a buffer: its cotangents are
built with `ofFn1` and added, never updated in place.

## The norms

`‖x‖₂²` (`RNorm.rnormSq`) and `‖x‖₂` (`RNorm.rnorm`) have rules in `Rules/NumLean/Norm.lean`: the squared norm
everywhere, with the derivative `2 ⟪x, dx⟫`; the norm under the side condition `∀ x, f x ≠ 0`, with `⟪x, dx⟫ / ‖x‖₂`. Both
pullbacks scale the argument once. The reverse rules hold on every space `Y` with `RNormInner R Y` (the norms are those
of the inner product): tensors, `SmallTensor` vectors, the scalar, products. The forward output contains the inner
product, which no premise determines, so the forward rules are stated per space and a product has none: write
`‖p.1‖₂² + ‖p.2‖₂²` there.

The side condition of `‖f x‖₂` is over the **whole domain** of `f`, as for `log`, `sqrt` and `/`
(`Rules/NumLean/Domain.lean`). So `‖x‖₂` and `‖x - b‖₂` as functions of `x` never satisfy it: they vanish at `0` and at `b`,
and a theorem that assumes `∀ x, x ≠ 0` is about nothing. The rule is for an `f` that is nowhere zero: `A *ᵥ x - b` with `b`
outside the range of `A`, `t • a + b` on a line that misses the origin. For a norm on the whole space write
`ROps.sqrt (‖x‖₂² + ε)`, whose condition `∀ x, ‖x‖₂² + ε ≠ 0` holds for `ε > 0`. At a positive literal `ε` (`1`, `1 / 1000`,
`0.001`) and a tensor or scalar `x`, `scalar_ne_zero` proves it, so `autodiff` and `∇!` need no hypothesis; for a variable `ε`
assume the condition. In reverse mode a term shared with the norm, as in `√(‖x‖₂² + 1) + ‖x‖₂²`, makes the condition false: E45 of
`engine-limits.md`, with a workaround. A `let` does the same even when used once (`let s := ‖x‖₂²; √(s + 1)`, E18):
in reverse mode write the smoothed norm inline.

## `Platform.select`

`Platform.select R (cpu := a) (gpu := b)` (NumLean, `docs/design/platform.md` there) runs a different algorithm per
platform of the scalar. Every rule (`Rules/NumLean/Platform.lean`, all four relations) takes **both branches**: a
premise on each, the output the selection of the two derivatives, in the pair shape of the `ite` rules. At
`Float32`/`Float64` the selection is its `cpu` branch by `rfl`, so the derivative program reduces to the `cpu`
branch's and the compiler drops the other. At `ℝ` the platform is undetermined, so a theorem at `ℝ` about such a
derivative is proved for both branches (`split_platform`). A rule that drops a branch was rejected: it needs a proof
of the platform, which only the user can supply. `fderiv_select`, `fwdFDeriv_select`, `revFDeriv_select` and
`revFDerivUpdate_select` need no differentiability.

## Tests

Every Tensor rule has two test files in `Tests/NumLeanADNumLeanTests/`:

* **`<Op>RuleTest.lean`**: the engine applied to `<Op>` at a generic `R`. One `#guard_msgs` pin of the raw output per
  file (`data_synth_trace`), and the normalized outputs pinned as equalities closed by `revFDeriv_simproc` /
  `fwdFDeriv_simproc` (with `ops_simp` where the scalar tier shows).
* **`<Op>Test.lean`**: the pullback extracted with `assuming` as an operations-tier program, pinned by `rfl`, and run at
  `Float64` against the exact gradient and central finite differences (`FiniteDifference.lean`: `fdGrad`, `fdDeriv`,
  `maxAbsDiff`).

## Open

* **NumLean's gaps.** The zero laws of the products and the fast `Star` instance (`starOfRCOps`) belong in NumLean.
  These are NumLean's to close.
* **The engine's limits** the rules work around: E1 (a constant scalar), E3 (the generic `•`), E4 (product index
  types), E5 (bundled classes), E12 (the accumulator's position), and three or more `mut` variables in a loop.
  `docs/design/engine-limits.md`.
* **Domain-restricted derivatives** (designed, not implemented; the hypotheses form above is a special case).
  * *Relation.* `HasRevFDerivAt K f f' x` is `HasRevFDeriv` at one point; `HasRevFDerivOn K D f f' := ∀ x ∈ D,
    HasRevFDerivAt K f f' x` for `D : Set X`, with `HasRevFDeriv ↔ HasRevFDerivOn univ`. Likewise for the forward,
    update and tape relations. No openness of `D` is needed: the division rule at `x` with `g x ≠ 0` is a statement at
    `x` alone, true by continuity of `g`.
  * *Rules carry their domain.* Division: `D₁ ∩ D₂ ∩ {x | g x ≠ 0}`, no side condition; `log` likewise, `sqrt` with
    `{x | 0 < f x}`. `comp`: `D_g ∩ g ⁻¹' D_f`; `let`: `D_g ∩ {x | (g x, x) ∈ D_f}`; `pi`/`ofFn`: `⋂ i, D i`;
    arithmetic and `Prod.mk`: the intersection; `simple` rules: `univ`. A fold's domain is a fold over the forward
    trajectory: a predicate program, not a closed set. Rules without a condition lift by one lemma
    (`HasRevFDerivOn.of_univ`); only division, `log`, `sqrt`, value branches and the structural rules are restated.
  * *Value branches.* `if c x then f x else g x` has derivative `if c x then f' x else g' x` on
    `(D₁ ∩ interior {c}) ∪ (D₂ ∩ interior {¬c})`. For `c x = (a x < b x)` with continuous `a b` the else-domain is
    the strict complement, and the boundary is dropped.
  * *`autodiff`* would generate `foo.domain : … → Bool` (an operations-tier predicate; `d ≠ 0` as `d < 0 ∨ 0 < d`,
    since a generic scalar has no decidable `≠`), `foo.arg_xy.HasRevFDerivOn_uncurried` over `{p | foo.domain … p}`,
    and an `fn` rule whose output domain is `D ∩ {v | foo.domain (f v)}`. The run-time check is then generated, not
    written by hand.
  * *Engine.* A third output per node, synthesized bottom-up like `f'`, shared and normalized by the emitter
    (`univ ∩ D = D`); membership plumbing (`mem_inter`, `mem_preimage`) in the proofs. The discharger loses the
    division, `log` and `sqrt` conditions. E18 and E22 disappear: the condition is at the value, nothing to unfold.
  * *Cost.* One term per node, proportional to the restricted primitives on the path; the predicate costs at most a
    primal pass. Outside the domain the theorem says nothing and the tool fails, as with the hypotheses form.
