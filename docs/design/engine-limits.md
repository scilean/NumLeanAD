# Engine limits met by the rules

Limits of `data_synth` (`NumLeanAD/Meta/Tactic/DataSynth/`, `docs/design/engine.md`) met while writing the Tensor rules
(`docs/design/tensor-rules.md`), `autodiff` (`docs/design/autodiff.md`) and the GradBench primals, with the workaround
the code takes. Source comments cite the entries by number (`E13`); the numbers are stable and not reused. Fixed and
withdrawn entries keep one line so that the citations resolve.

Status words: **open** (the limit stands; the workaround is in the code), **partly fixed**, **fixed**, **withdrawn**, **merged** (its content moved into other entries).
"Not verified" marks a status taken from the investigation that found it and not checked against the code since.

## E1: a constant of type `R` has no `NormedAddCommGroup R` for the engine

- What: for a constant argument `c : R` (`c • x`, `axpy c x y`) the engine applies the `const` rule and synthesizes
  `[NormedAddCommGroup R]`. At a generic real scalar this instance exists only through `rclikeOfOps R`, which is
  inlined in the statements and is not a local instance, so the synthesis fails. Tensor-typed constants are fine. The
  same failure stops a `Fin.foldl` with a scalar state over a tensor variable (`NormedAddCommGroup (R^[3] × R)`).
- Where: `Rules/NumLean/TensorOps.lean`; `Tests/NumLeanADNumLeanTests/IteRuleTest.lean` pins the fold's error.
- Workaround: rules with the scalar as a plain argument, tried first: `HSMul.hSMul.arg_a1.*_tensor_rule` (priority
  1100) and `Axpy.axpy.arg_a1a2.*`.
- Proposed: read the instances of a constant slot off the rule's premise prefix instead of synthesizing them, or let
  the engine see `rclikeOfOps R` as a local instance.
- Status: open.

## E2: `Prop` arguments in the body

- What: a rule's output may not mention a `Prop` argument of the body (`Tensor.reshape x shape h`): the matcher treats
  it as a side condition and never reads it, so an output `dy.reindex h.symm` is emitted with a dummy and rejected by
  the kernel.
- Where: `Rules/NumLean/TensorOps.lean`, `reindex` and `reshape`.
- Workaround: the rules are stated for an index type with the same cardinality variable (`h : nI = nI`), whose inverse
  is `rfl`. `R^[n * m] ↔ R^[n, m]` is of this form; `R^[6] → R^[2, 3]` is not.
- Proposed: read a `Prop` argument of the body as a pattern variable when the output mentions it.
- Status: open.

## E3: the generic `•` rule at a real scalar leaves `conj` and `inner`

- What: the pullback of `HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule` is `conj y • dy` and `⟪z, dy⟫` with the lawful
  instances (`starRingEnd R`, `inner R`), which `assuming` cannot normalize to the operations tier.
- Where: `Rules/NumLean/TensorOps.lean`; a scalar product inside an `ite` over entries leaves a `NonAssocSemiring R`
  for the same reason (`Tests/NumLeanADNumLeanTests/IteTest.lean`).
- Workaround: `HSMul.hSMul.arg_a0a1.*_tensor_rule` at priority 1100 with the pullback `(c • dy, x.dot dy)`. `+`, `-`
  and unary `-` need none. On scalars, `ops_simp` rewrites `conj` and scalar `•` away.
- Status: open (worked around for tensors).

## E4: the rule compiler sees no `IndexType` instance of a product index type

- What: a rule over `Tensor R (I × J)` compiles to kind `other`: the `IndexType I nI` instances occur only inside
  `IndexType.instProd`, an instance argument that the matcher holes.
- Where: `Rules/NumLean/MatMul.lean`.
- Workaround: the `matMul` rules are stated on `R^[n, m]`, `R^[m, k]` (`Fin` shapes). `matVecMul` carries its instances
  bare and stays generic.
- Proposed: let `holeify` read bare variables inside an instance argument whose head is an instance, or match product
  index instances structurally.
- Status: open.

## E5: `RealModelOps R Rs` is invisible to the rule compiler

- What: a rule stated over `[RealModelOps R Rs]` mentions the instance only through its projections, which the pattern
  compiler holes, so the instance is never determined by a match and the rule compiles to kind `other`.
- Where: every Tensor rule; `autodiff`'s theorems.
- Workaround: rules state the component classes (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R]
  [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]`), which occur bare; a use site with the bundles
  instantiates them by projection. `autodiff`'s theorems take the lawful tier in this form.
- Proposed: read a bundled instance off a projection with the instance bare; or keep the component form.
- Status: open.

## E6 (fixed): a `simple` rule with a scalar slot at `rclikeOfOps R` under `assuming`

`assuming`'s term is parsed at precedence 2, so its own `rewrite_by` always applies and the scalar `simple` rules match.

## E7 (fixed): `dite` rules with the function slots under the proof binder

The rule compiler accepts a binders-first slot (`Rule.slotFirst`).

## E8: an intermediate structure type over a fresh scalar needs `RCLike R` as a local instance

- What: after `derive_ad_structure Particle (scalar := R)`, `NormedAddCommGroup (Particle X)` takes `R` as an argument
  the type does not determine. Instance search finds it only through a local `RCLike R`. A goal stated with
  `letI := rclikeOfOps R` inlines the instance, so when `let_rule` introduces `Particle (R^[3])` the synthesis fails.
- Where: `Tests/NumLeanADNumLeanTests/ParticleTest.lean` pins the error.
- Workaround: `assuming`, whose let-bound assumption is a local instance during the rewrite.
- Proposed: the same as E1; or an `R`-free norm on the structure (`docs/design/autodiff.md`, "Open").
- Status: open.

## E9 (fixed): a side condition under the engine's own binders reaches no discharger

A side condition is discharged per node on its own inputs, the slots' functions unfolded to the source (`unfoldDecls`).

## E10: a `let` telescope whose body reads the `let` variable through `ofFn` or a loop

- What: in reverse mode, `fun x => let k := g x; Tensor.ofFn fun i => … k[i] …` failed with "the cotangent of a let
  level is not a pair": the `ofFn` and loop rules' pullbacks are folds into the context's cotangent, which a `let`
  level expected as a syntactic pair. Fixed: `forceLevel` (`Rev.lean`) projects a cotangent that is not a pair.
- Left: in forward mode a `let` before a loop that reads the variable (`let y := x.dot x; sum n fun i => y * x[i]`)
  finds no rule; an `ofFn` in that place works.
- Workaround in the primals: `ode`'s RK4 stages are tensor sums and scalings (`y + (h / 2) • k1`); `gmm` makes every
  `let` value and loop an `autodiff` primitive.
- Status: reverse mode fixed; forward mode open (not verified).

## E11 (fixed): a closed proof argument of a rule's body is matched syntactically

Every proof argument of a pattern is a hole (`holeify`, `Rule.proofArgs`), so `x[i]` matches whatever its bound proof.

## E12: the packed slot takes the accumulator first; `ForAllIn'.forAllIn'`'s body takes it last

- What: a fold rule's packed premise matches a body `fun acc is => f x acc is`, the accumulator the first binder.
  `for_all_fast` elaborates to `ForAllIn'.forAllIn' xs init (fun i h acc => …)`, so a rule stated on it compiles to
  kind `other`.
- Where: `Rules/NumLean/ForAllIn.lean`.
- Workaround: `forAllInAcc` (the same loop with the accumulator first, `@[inline]`), the rules stated on it, and
  `for_all_simp` rewriting a `for_all_fast` block to it. A two-variable loop is rewritten by
  `forAllIn'_mprod2_eq_forAllInAcc`; three or more variables would need the same lemma per arity.
- Proposed: record the accumulator's position among the slot's binders, or allow a permutation of them.
- Status: open.

## E13: the proofs of a primitive's rules unfold the nested primitives' programs

- What: the uncurried theorem's `rfl` and the rules' `exact fn_rule_of_uncurried₂ …` unfolded the nested
  `revDeriv` definitions level by level, and their time doubled with every level of nesting (`lstm`'s chain of eight
  primitives never finished).
- Fixed: `autodiff` makes each program irreducible once its theorems are proved (`sealProgram`; `(reducible := true)`
  opts out).
- Left, same cause: the uncurried theorem's final `simp -zeta only [foo.revDeriv, ops_simp]; try rfl` zeta-expands both
  let telescopes. `ode`'s `rk4Step` written entrywise (four `ofFn` stages) exceeds the heartbeat budget, so the stages
  are tensor sums (`Benchmarks/NumLeanADGradBench/Ode.lean`).
- Proposed: compare the normalized engine output syntactically, or prove the program equal binding by binding.
- Status: fixed for nesting; open for large entrywise bodies.

## E14: a side condition that holds only on the data (or in a branch) cannot be discharged

- What: the division, `log` and `sqrt` rules carry `∀ x, g x ≠ 0` over the whole domain. A divisor nonzero only on the
  data (`ba`'s depth, `ht`'s `aa[i] / norm`) or only inside a branch on a value (`ba`'s `1 / theta` under
  `if 0 < sqtheta`) has no honest universal statement, and the `ite` rule takes only a condition independent of the
  variable.
- Where: `Benchmarks/NumLeanADGradBench/Ba.lean`, `Ht.lean`.
- Workaround, the hypotheses form: `autodiff foo in x (assuming := (h : ∀ v, …)) (disch := …)`. `h` is a hypothesis of
  the theorems and of the programs' `assuming` block; the discharger closes conditions with it
  (`Scalar.ne_zero_of_pos`, `Scalar.sqrt_ne_zero_of_pos`, `Rules/NumLean/Domain.lean`); the `conv` selects the value
  branch under `h`; the tool asserts `h` on its data (`Ba.domainCheck`, `Ht.domainCheck`).
  `Tests/NumLeanADGradBenchTests/HypothesesUseTest.lean` checks that the proofs use the hypotheses pointwise.
- Also: a 1-D literal index `x[2]` elaborates with a `ℕ` index (NumLean elaborates numeric literals in indices as
  `ℕ`), which no rule matches; the primals write `x[(2 : Fin 3)]`.
- Proposed: the domain-restricted relation (`docs/design/tensor-rules.md`, "Open").
- Status: open (hypotheses form).

## E15 (fixed): the `ofFn` pullback re-evaluates the entries' forward pass

The default rules recompute; an expensive entry opts in to the stack rule (`attribute [local data_synth 1200]
Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule`, or `Tensor.ofFnStacked` per site). A closure stored per entry was
rejected: it was slower everywhere but on expensive entries.

## E16 (fixed): a loop result used through several projections is pulled back once per projection

A value used more than once is let-bound before the telescope is built (`Rev.shareLets`), so it is pulled back once.

## E17: cotangents are built from zero and added instead of accumulated in place

- What: a `simple` rule applied through `comp` (`sqDist`'s pullback) allocates a full zero tensor, writes into it and
  adds it to the accumulator, once per application.
- Fixed: `autodiff` generates `foo.revDerivUpdate`, whose pullback accumulates in place, with a `simple` rule at
  priority 1100. With one named argument it applies at the engine's variable or a projection chain of it
  (`HasRevFDerivUpdate.restrict`, `restrict.Prod.fst`/`snd`); with several, the tuple rule applies when the arguments
  are disjoint projection chains (`HasRevFDerivUpdate.restrictLens`). A constant argument is handled by
  `(subsets := true)` (E37).
- Left: overlapping arguments (`two i x x`) take the `fn` rule (E37).
- Status: partly fixed.

## E18: a side condition on a `let`-bound value is stated over the `let` variable

- What: a divisor that is a `let` variable of the primal (`let theta := ROps.sqrt (v.dot v); let thetaInv := 1 /
  theta`) gives a side condition over an opaque component of the engine's variable (`∀ x : R × R^[3], x.1 ≠ 0`).
  `unfoldDecls` replaces the engine's declared functions, not the source's `let` values, so no hypothesis on the
  primitive's arguments discharges it.
- Where: `Ba.lean` (`rodriguesRotatePoint`, `project`), `Ht.lean` (`angleAxisToRotationMatrix`).
- Workaround: the divisor written on the source expression (`Ht.lean`: `1 / ‖aa‖`), or its own primitive with the
  hypothesis on its argument (`Ba.invNorm`, `Ba.projectiveToEuclidean`; E22).
- Proposed: `unfoldDecls` substitutes the source `let` values too; or the domain-restricted relation.
- Status: open.
- See also: E45, the same cause for a subterm shared by two uses (`√(‖x‖₂² + 1) + ‖x‖₂²`).

## E19: forward mode of a `sum` inside an `ofFn` whose body is a product

- What: `Tensor.ofFn fun bij => sum 4 fun k => a[…] * b[…]` failed in forward mode with `unknown free variable`.
  A probe of 2026-11-05 found it gone.
- Where: `Ht.lean` (`mappedTransforms`, the `3 × 3` map written out as three products; the bone transforms are one
  `Tensor.batchMatMul`).
- Status: open. Checked on 2026-12-09 with `sum 3 fun c => B[bkj.1, c] * M[c, bkj.2]` in `mappedTransforms`: `no
  hypothesis HasFwdFDeriv R y✝ _ in the context` for the `let` value `B` read inside the loop. It is E42.

## E20: a reducible abbreviation in the loop state's type defeats the `forAllInAcc` match

- What: with `abbrev nBones := 22`, a loop over `0...nBones` whose state is `R^[nBones, 4, 4]` fails `the body does not
  match`: the matcher unfolds the abbreviation in the term but not in the state's type. A scalar state is fine.
- Where: `Ht.lean` (`absolutes`).
- Workaround: the literal `22` in the primals' types; `nBones` stays for the decoder.
- Proposed: compare the slot's types up to reducible unfolding in the matcher.
- Status: open.

## E21: two `ofFn` rule instances at different `let` levels share one `let` type

- What: a program with an `ofFn` as a `let` value and another as the body failed with `invalid let declaration`: the
  inner `let dx := df' dyi dx` of the second fold carried the context type of the first. The cause is a cache keyed by
  a hash-consed subterm with loose bound variables shared between two rule outputs, not the rule templates.
- Where: `Ba.lean`, `rodriguesRotatePoint`.
- Workaround: the folds of the reverse `ofFn` rules end in `df' dyi dx`, so no `let` has the rule's `X` as its type.
- Proposed: key the cache by the instance, not by the pointer of a term with loose bound variables.
- Status: open; another rule with such a `let` can hit it (not verified).

## E22: `shareLets` turns a divisor written on the source expression back into a `let` variable

- What: E18's workaround writes a repeated divisor on the source expression; E16's `shareLets` let-binds it again, so
  the condition is over a component of the engine's variable (`∀ x, x.2.2.1 ≠ 0`). Reverse mode only.
- Where: `Ba.lean` (`rodriguesRotatePoint`); `Particle.lean` cites it.
- Workaround: the divisor is its own primitive (`Ba.invNorm`).
- Proposed: as E18.
- Status: open.

## E23 (fixed): `assuming … rewrite_by` never showed its proof to the kernel

The equation is an auxiliary theorem (`Assuming.rewriteBy`); side conditions inside a codomain's instance are
discharged per instance (`InstTmpl.preSides`).

## E24: irreducibility does not bind the kernel: nested programs evaluated in proofs

- What: `det6` to `det11`, each calling the previous size's rule in a loop: the kernel time of the uncurried theorem
  grew by about a factor `N` per size. The proof compares `(det4.revDeriv w).1 =?= (det4.revDeriv w').1` with `w`, `w'`
  defeq but not identical (a fold's raw slot against the tape's call). `Prod.fst` has `abbrev` hints, so the kernel
  unfolds to the projection and evaluates `det4.revDeriv w` with its concrete loop, at every level. E13's
  irreducibility binds the elaborator only.
- Fixed for `det`: `autodiff` differentiates the structural recursion (`detByMinor`, `natRecOn`, proof by induction),
  so no concrete size reaches the kernel.
- Rejected: `(seal := true)`, each program behind an `opaque` with `implemented_by`; it hid the mismatched comparison
  instead of removing it.
- Left: the mismatched comparison in the engine's proof, for any nested primitives.
- Status: open (not verified).

## E25: `unexpected bound variable #11` synthesizing `revDerivUpdate` of a one-call primitive

- What: `def c1 (A : R^[6, 6]) : R := det5 (minor A 0)`, `autodiff c1 in A (rules := rev)`: `c1.revDeriv` passes,
  `c1.revDerivUpdate` fails. `sign 0 * det5 (minor A 0)` passes. Seen in passing, not reduced.
- Status: open (not verified).

## E26: the engine reads `R^[m + 1 + 1, …]` and `R^[m + 2, …]` as different shapes

- What: the two are defeq, but the matcher does not unify them and reports `the body does not match` without naming
  the shape.
- Workaround: `autodiff`'s recursion normalizes them (`normalizeNatAdd`).
- Status: open in the engine.

## E27: a branch on a value has no rule, and the rule compiler cannot state one

- What: in `if a x < b x then f x else g x` under the variable, the compiler needs a premise for every `x`-dependent
  argument (`no premise for the argument a x < b x`), and a data instance such as `DecidableLT T` must be determined by
  a match. A rule for a frozen branch cannot be stated without engine work. The `ite` rules' output evaluates both
  branches, which is fatal for a recursion with fuel.
- Workaround: take the discrete decision on the primal, then differentiate the smooth function with it fixed:
  `kmeans` (`argmin`, then `assignedCost`), `particle` (the number of Euler steps, then `eulerR`, a recursion on it).
  `saddle` states its outer derivative by the envelope theorem (`outerGrad`).
- Status: open.

## E28 (merged): a status probe of the entries the primals cited

Its findings are in E10, E17, E18, E19 and E20.

## E29 (withdrawn): the loop tape stores reads of loop-invariant inputs

It does not; the cost seen was E17.

## E30 (fixed): products with a zero tangent

The zero laws (`dot_zero_left`, …) are `@[data_synth_simp]`, with NumLean's `LawfulAddMonoidOps.zero_add`/`add_zero`.

## E31 (fixed): `i.rev.rev` in reversed loops

`Fin.rev_rev` is in `ops_simp`.

## E32 (fixed): the programs are not inlined for the compiler

The programs are `@[inline]` (`addDefinition`), so a caller does not compute an unused value or allocate the pullback
closure. Left: a single-variable gradient seeds `revDerivUpdate` with a zero tensor and scales by `1` at run time (not
verified).

## E33: equal values in a pullback are not shared

- What: `llsq`'s backward step computes `let dy₁ := t.2 * dy; let dy₂ := t.2 * dy; dy₁ + dy₂`. `shareLets` (E16)
  shares values of the forward pass, not cotangent terms built twice.
- Status: open (not verified).

## E34: loop state that does not depend on the variable is differentiated and taped

- What: `llsq` with the powers accumulated (`acc := acc + x[j] * p; p := p * t`): `p` does not depend on `x`, yet the
  engine builds its cotangent chain and stores a per-step tape of length `m` in every outer step.
- Needed: activity analysis of the loop state, and recomputation of a cheap inactive component in the backward loop.
- Workaround: `llsq` uses Horner's scheme (`Benchmarks/NumLeanADGradBench/Llsq.lean`).
- Status: open.

## E35 (fixed): a projection of a zero pair stayed a binding

It is the component's zero (`Emit.zeroProj?`), so a tensor passed through a fold's state costs no add per step.

## E36: the engine saw through `Prod` only

- Fixed: any structure registered with `@[data_synth_struct]` (`Meta/Tactic/DataSynth/Struct.lean`): a constructor is
  a virtual value (`Emit.Value.ctor`), a field read a step of a projection chain, and the lemmas `<rel>.restrict.<proj>`
  and `Lens.step.<proj>` are found by name. `Prod` and `MProd` are registered; `derive_ad_structure` registers its
  structure. Registration is opt-in: `Fin` and `Subtype` have proofs among their fields, `Tensor` has an invariant.
- Left: loops with three or more `mut` variables have no rule (`for_all_simp` covers two).
- Status: fixed (the three-variable loop open).

## E37: a primitive with a constant or overlapping argument builds full-size cotangents per call

- What: `two i c x` with `c` constant, or `two i x x`, called in a loop: the tuple's lens does not apply (a constant is
  no projection chain; one buffer cannot be two views), so the `fn` rule's pullback builds `Tensor.set 0 i` per argument
  and adds. Correct, only slower.
- Constants: `(subsets := true)` differentiates `foo` in every proper subset of its arguments, and `Fwd.tryLens` picks
  the program of the active ones. Opt-in per primitive; a nested primitive needs it too.
- Overlap: open. Aliasing cannot be detected in general (`two i (f x) x`). A pullback per argument run in turn on one
  cotangent was rejected (`docs/design/autodiff.md`).
- Status: partly fixed.

## E38: a recursive primitive's data binders may not depend on the recursion level

- What: `autodiff` of a structural recursion `foo : (m : Nat) → X m → W m` rejects binders whose type depends on `m`
  ("the binder … depends on the recursion's variable"). `det` by minors as the C++ computes it keeps the remaining
  columns as `cols : Vector (Fin ell) (m + 1)`, `O(m)` index work per minor instead of `minor`'s `O(m²)` copy.
- Proposed: such binders are not differentiated; carry them as parameters of the induction's motive.
- Status: open.

## E39: a `let` whose value a later type needs is emitted as a `have`

- What: `let start := …` followed by a read `lrow[⟨start + …, hp⟩]` whose proof `hp` was elaborated against `start`'s
  value: the engine binds `start` with a non-dependent `have`, and the kernel rejects the program. A `have` of a proof
  inside a loop body is rejected by the engine ("not supported yet").
- Where: `gmm`, avoided by passing the value and its bound as arguments.
- Proposed: keep a dependent `let` when a later binder's type or a proof mentions the variable.
- Status: open (not verified).

## E40: a rule whose index type appears only inside a product instance is not compiled

- What: a rule stated for `B : Tensor R (J × L)` with a generic `L` (`[IndexType L nL]`) is registered with kind `other`
  and never selected: `compileHead` does not see the variable `IndexType L nL`, which occurs only inside the instance
  `instProd J L`, a hole of the pattern.
- Where: `Rules/NumLean/SparseMatMul.lean` (the columns are `Fin l`), `Rules/NumLean/MatMul.lean` (the rules again for
  block columns `Fin a × Fin b`, gmm's `x *ᵥ W`), `Rules/NumLean/BatchMatMul.lean` (stated over `R^[b, n, m]`).
- Proposed: expose the arguments of an instance application in the pattern when they are variables of the rule.
- Status: open.

## E41: the default discharger does not close `a = a`; `reindex` in AD code

- What: `Tensor.reindex.arg_x.*_rule` carries `h : nI = nI` as a side condition; for `(k * TriangularIndex.size d 1) =
  (k * TriangularIndex.size d 1)` the default discharger fails, and `(disch := rfl)` on `autodiff` does not close it
  either. `reindex` is therefore not usable in a primal that `autodiff` differentiates.
- Where: `gmm` (the rows of `l` are read in place through `TriangularIndex`, not through the flat storage).
- Status: open.

## E42: forward mode of a `let`-bound tensor read under a nested loop in an `ofFn`

- What: `let xc := ofFn …; ofFn fun j => … + sum j.val fun i => l[…] * xc[i]` synthesizes in reverse mode but not in
  forward mode: `no hypothesis HasFwdFDeriv R y✝ _ in the context` for the `let` variable read inside the inner loop
  (the same read outside the loop is taken).
- Where: `gmm` (`compTerm`, `pointTerm`, `sumPoints` have `rules := rev tape`), `ht` (`mappedTransforms`, E19).
- Status: open.

## E43: a read used once before a `set` is pulled back into a fresh zero tensor

`HasRevFDeriv` of `x.set i (g x[j])` with `g` of one use (`x[j]` itself, `exp`, `x[j] ^ 2`): the value's pullback runs
first, `Tensor.set 0 j (0[j] + dz)`, and the tensor's cotangent is added to it, `dx + dy`: a zero tensor and an `O(n)` sum.
With two uses (`x[j] * x[j]`) the shared read is pulled back last, in place: `dy.set j (dy[j] + dz)` (`SetRuleTest`).
The order of the two contributions should put the argument whose pullback is the cotangent itself first. Seen 2026-12-14.

## E44: a statement over a product of many factors exceeds `synthInstance.maxSize`

Each instance found counts towards `synthInstance.maxSize` (default 128), and a product adds up the counts of its
factors. `AdjointSpace K X` takes `Inner K X` as an argument, so a reverse statement asks for `NormedAddCommGroup`,
`NormedSpace`, `Inner` and `AdjointSpace` of the whole product. NumLean's `Inner` instances reach the scalar through several
classes at every factor: `∇! (p := (a, b, c, d, e, f, g, h)), …` over eight tensors failed, as did six small vectors.

- Done: the same `Inner` instances stated at `ROps R` and `RCLike K`, with high priority (`Rules/NumLean/Basic.lean`).
  The engine raises the limit for itself (`withTupleInsts`).
- What remains, all four classes at the default limit (measured 2026-12-14): 9 tensors work and 10 fail, in
  `NormedAddCommGroup`; 20 scalars or 20 small vectors work and 24 fail. `WideTupleTest` pins 9, 16 and 16.
- Workaround: `set_option synthInstance.maxSize 1024 in` before the definition, or a structure with
  `derive_ad_structure`.
- Status: open for `NormedAddCommGroup` of tensors.

## E45: a shared subterm is generalized before the side condition is stated

In reverse mode a subterm used twice becomes a variable `c`, and the rules of the terms around it ask for their side condition
at every `c`, not at the values the subterm takes. A true condition becomes a false one, and the derivative fails with a
condition that is not in the source. It affects every rule with a condition: `log`, `sqrt`, `/` and `‖·‖₂`.

| Function | Condition of the function | Asked for |
|---|---|---|
| `√(‖x‖₂² + 1) + ‖x‖₂²` | `∀ x, ‖x‖₂² + 1 ≠ 0`, which `scalar_ne_zero` proves | `∀ c, c + 1 ≠ 0` |
| `‖A *ᵥ x - b‖₂ + ‖A *ᵥ x - b‖₂²` | `∀ x, A *ᵥ x - b ≠ 0` | `∀ c, c ≠ 0` |
| `‖t • a + b‖₂ + ‖t • a‖₂²` | `∀ t, t • a + b ≠ 0` | `∀ c, c + b ≠ 0` |
| `log (t * a + b) + (t * a) * (t * a)` | `∀ t, t * a + b ≠ 0` | `∀ c, c + b ≠ 0` |

Older than the rules of the norms: the last row fails the same way before them. Forward mode is not affected. Seen 2026-12-14.

- Workaround: write the function so that the two terms share nothing: `√(‖x‖₂² + 1) + x.dot x` works.
- Status: open.
- See also: E18, the same cause for a `let` used once (`let s := ‖x‖₂²; √(s + 1)` asks for `∀ c, c + 1 ≠ 0`); sharing nothing does not help there, write the term inline.
