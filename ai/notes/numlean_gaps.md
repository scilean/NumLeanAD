# NumLean gaps

Missing or awkward things in NumLean v4.35.0 met while writing AD rules (first section) and GradBench primals
(second section). NumLean is not edited; each entry says what, where it was hit and a proposed signature. The two sections
keep their own numbering until they are consolidated.

## Found by the AD rules

One entry per gap: what, where hit, proposed signature. Nothing here is worked around by editing
NumLean.

## No `Tensor`-level outer product (`ger`)

- **What.** `TensorRingOps.tensorGer` (`NumLean/Interfaces/TensorAlgebra.lean:72`, `A += α x yᵀ` on flat
  buffers with layouts) has no `Tensor` wrapper the way `tensorGemv`/`tensorGemm` have `matVecMul`,
  `vecMatMul`, `matMul` (`Data/Tensor/Algebra/VMul.lean`).
- **Where hit.** `NumLeanAD/NumLean/Rules/MatVecMul.lean`: the pullback of `A ↦ A *ᵥ x` is the outer
  product `dy ⊗ x`, written `Tensor.ofFn fun ij => dy[ij.1] * x[ij.2]` (an `ofFn`, not a kernel).
  Likewise `vecMatMul` in `A` (`x ⊗ dy`).
- **Proposed.** `def Tensor.outer (x : Tensor R I) (y : Tensor R J) : Tensor R (I × J)` by `tensorGer`
  with `α := 1` on `0`, and `getElem_outer : (x.outer y)[i, j] = x[i] * y[j]`; the AD rule then
  rewrites the `ofFn` to it.

## No `Tensor.transpose`

- **What.** No transpose of a matrix tensor (`Tensor R (I × J) → Tensor R (J × I)`), neither as a
  copy nor as a view with a swapped layout.
- **Where hit.** `NumLeanAD/NumLean/Rules/MatMul.lean`: the pullbacks of `A *ᵥ B` are `dC *ᵥ Bᵀ` and
  `Aᵀ *ᵥ dC`; the transposes are `Tensor.ofFn fun ji => A[ji.2, ji.1]` (a copy by `ofFn`).
- **Proposed.** `def Tensor.transpose (A : Tensor R (I × J)) : Tensor R (J × I)` with
  `getElem_transpose : Aᵀ[j, i] = A[i, j]`, or `tensorGemm` with the transposed layout flags so the
  pullbacks are one `gemm` call each.

## No `FiniteDimensional K (Tensor X I)`

- **What.** `Tensor X I` has `linearEquivFun : Tensor X I ≃ₗ[K] (I → X)` and `euclideanEquiv` but no
  `FiniteDimensional` instance, which `LinearMap.continuous_of_finiteDimensional` and the boundedness
  of bilinear kernels need.
- **Where hit.** `NumLeanAD/NumLean/Rules/MatVecMul.lean`, `Tensor.finiteDimensional` (a theorem under
  `letI := rclikeOfRCOps R`, from `linearEquivFun.symm.finiteDimensional`), used as `haveI`.
- **Proposed.** `instance [FiniteDimensional K X] : FiniteDimensional K (Tensor X I) :=
  linearEquivFun.symm.finiteDimensional` next to `instModule` in `Data/Tensor/Algebra/Equiv.lean`.

## No elementwise `exp` (`Tensor.exp`)

- **What.** No elementwise `exp` (or `log`, `sqrt`) on tensors; `sumExp` loops over `ROps.exp x[i]`.
- **Where hit.** `NumLeanAD/NumLean/Rules/LogSumExp.lean`: the gradient of `sumExp` is the elementwise
  exponential, written `Tensor.ofFn fun i => ROps.exp x[i]` (an `ofFn`, not a kernel).
- **Proposed.** `def Tensor.exp (x : Tensor R I) : Tensor R I` (a `map` kernel) with
  `getElem_exp : (exp x)[i] = ROps.exp x[i]`; the rule then rewrites the `ofFn` to it.

## `logSumExp` and `softmax` have no exact (Lawful-tier) unfolding lemmas

- **What.** `Algorithms/LogSumExp.lean` has rounding bounds for `logSumExp` and `softmax` but no exact
  identities at a lawful real scalar: `sumExp x = ∑ i, exp x[i]`, `logSumExp x = log (sumExp x)` (the
  max shift cancels), `softmax x = ofFn fun i => exp x[i] / sumExp x`.
- **Where hit.** `NumLeanAD/NumLean/Rules/LogSumExp.lean`: `Tensor.sumExp_eq_sum` (from
  `Fin.foldl_add_eq_sum`), `logSumExp_eq_log_sumExp`, `softmax_eq`, proved there from `LawfulROps`
  through `toReal` (`toReal_injective`, `exp_eq_ofReal`, `log_eq_ofReal`, `Real.log_mul`); the AD rule
  for `logSumExp` is for the smooth function `log (∑ exp)`, whose gradient is `softmax`.
- **Proposed.** The three lemmas under `[LawfulROps R]` in `Algorithms/LogSumExp.lean`, next to
  the bounds, so the exact algorithm is documented once.

## `maxEntry` has no derivative rule: how `lse` and `kmeans` should be formulated

`Tensor.maxEntry` is piecewise linear and not differentiable at ties (`x[i] = x[j]` with both maximal);
a global rule `HasRevFDeriv R maxEntry (fun x => (maxEntry x, fun dr => dr • e_argmax))` is false there,
and a one-sided or `sorry`'d rule would make the engine's output a theorem about a function whose
derivative does not exist. So there is no `maxEntry` rule. The evals that use it should not
differentiate through it: GradBench's `lse` is `logSumExp`, which NumLean computes as
`m + log (∑ exp (x[i] - m))` with `m = maxEntry x` only for range (the shift cancels,
`logSumExp_eq_log_sumExp`), so the primal should call `Tensor.logSumExp` as one kernel and the rule
`Tensor.logSumExp.arg_x.*` gives `softmax` as its gradient; `gmm` likewise through `Lse.primal`. For
`kmeans` the objective's `min` over centroids selects a cluster per point, and the derivative is taken
with the assignment held fixed (the reference's `dir = J / H` uses the gradient and the Hessian
diagonal of the selected terms): the assignment (`argmin`) should be computed outside the
differentiated relation and passed in as data, and the differentiated function is the smooth sum of
squared distances to the assigned centroids; `dir` is then formed from the engine's `J` and a diagonal
`H` outside the relation, not as the derivative of a `min`.

## (Engine) a constant of type `R` has no `NormedAddCommGroup R` for the engine

- **What.** For a constant argument `c : R` of a rule (`c • x`, `axpy c x y`) the engine applies the
  `const` rule and synthesizes its `[NormedAddCommGroup Y]` at `Y := R`; at a generic real scalar
  this instance exists only through `rclikeOfRCOps R`, which is inlined in the statements and not a
  local instance, so the synthesis fails ("premise hf on c: failed to synthesize NormedAddCommGroup
  R"). Tensor-typed constants are fine (`Tensor.instNormedAddCommGroup` is global).
- **Where hit.** `NumLeanAD/NumLean/Rules/TensorOps.lean`: `•` and `axpy` with a constant scalar.
- **Workaround.** Rules with the scalar as a plain (non-function) argument: `HSMul.hSMul.arg_a1.*`
  (priority 1100, one function argument, tried first) and `Axpy.axpy.arg_a1a2.*`.
- **Proposed.** Engine side: read the instances of a constant slot off the rule's premise prefix
  (as `selectCopies` does for matching) instead of synthesizing them, or let `assuming` register
  `rclikeOfRCOps R` as a local instance for the engines.

## (Engine) rules with three function arguments, and `Prop` arguments in the body

- **What.** Both engines reject a rule with three function arguments at use time ("not supported
  yet: a rule with 3 function arguments"), so `Axpy.axpy.arg_a0a1a2` cannot be used; and the output
  of a rule whose body carries a `Prop` argument (`Tensor.reshape x shape (h : nI = nJ)`) may not
  mention that argument: the matcher treats it as a side condition and never reads it, so an output
  `dy.reindex h.symm` is emitted with a dummy (`(kernel) unknown constant '_inhabitedExprDummy'`),
  with or without a discharger.
- **Where hit.** `NumLeanAD/NumLean/Rules/TensorOps.lean`: `axpy` (reverse rules in `x`, `y` with
  `a` constant only) and `reshape`/`reindex` (rules for the same cardinality variable, output proof
  `rfl`); `TensorOpsRuleTest` has no reshape pin, `TensorOpsTest` pins the extracted program.
- **Proposed.** Engine side: a third function slot, and reading a `Prop` argument of the body as a
  variable of the pattern when the output mentions it.

## (Engine) the generic `•` rule at a real scalar leaves `conj` and `inner`

- **What.** `HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule`'s pullback is `conj y • dy` and `⟪z, dy⟫`
  (`starRingEnd R`, `inner R` of the lawful instances), which `assuming` cannot normalize to the
  Ops tier ("the instance subterm `Field.toSemifield.toNonAssocSemiring` could not be normalized");
  composed with `dot` the proof term was also rejected by the kernel (a `DenselyNormedField` field
  of `rclikeOfRCOps R` stated with `toReal (rnorm a)` against `‖a‖`).
- **Where hit.** `NumLeanAD/NumLean/Rules/TensorOps.lean`.
- **Workaround.** Tensor rules for `•` at priority 1100 with the pullback `(c • dy, x.dot dy)`
  (`conj c = c`, `conj ⟪dy, x⟫ = x.dot dy`). `+`, `-`, unary `-` need none: the generic rules'
  outputs are `dy`, `dy`, `-dy`, Ops-tier after `assuming`.

## (Engine) the rule compiler sees no `IndexType` instance of a product index type

- **What.** A rule over `Tensor R (I × J)` and `Tensor R (J × L)` (the `matMul` rules) compiles to
  kind `other`: the `IndexType I nI` instances occur only inside `IndexType.instProd`, an instance
  argument of `Tensor`, which the matcher holes (`Rule.lean`, `compileHead`: "unseen variables").
  `Tensor R J` and `Tensor R I` in the `matVecMul` rules carry their instances bare, so those rules
  are generic.
- **Where hit.** `NumLeanAD/NumLean/Rules/MatMul.lean`: the rules are stated over `R^[n, m]`,
  `R^[m, k]` (`Fin` shapes, no instance variables).
- **Proposed.** Engine side: let `holeify` read bare variables inside an instance argument whose head is
  an instance (`instProd I J nI nJ inst_I inst_J`), as `selectCopies` does for a premise's instance
  copies; or match product index instances structurally.

## Two `AdjointSpace`, two `HasAdjoint`

- **What.** `NumLean.AdjointSpace` (`NumLean/Mathlib/AdjointSpace/Basic.lean:79`, a `Prop` mixin
  over a fixed `Inner`) and `_root_.AdjointSpace` of NumLeanAD
  (`NumLeanAD/Mathlib/AdjointSpace/Basic.lean:72`, data: `core : InnerProductSpace.Core`);
  `NumLean.HasAdjoint` (`NumLean/Mathlib/AdjointSpace/Adjoint.lean:44`, a `Prop` structure) and
  `_root_.HasAdjoint` of NumLeanAD. Same names, same purpose, different classes.
- **Where hit.** `NumLeanAD/NumLean/Basic.lean`: with `open NumLean`, `AdjointSpace R (R^[n])` is
  ambiguous. The modules under `NumLeanAD/NumLean/` open `NumLean` only for named declarations
  and write `_root_.AdjointSpace`.
- **Proposed.** One `AdjointSpace` for both repos. NumLeanAD's engine is free of NumLean, so the
  class should live in NumLean (or a shared Mathlib-only package) and NumLeanAD import it:
  `class AdjointSpace (𝕜 E) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] extends Norm₂ E`
  with `core`, `norm₂_sq_eq_re_inner`, `inner_top_equiv_norm` as in NumLeanAD, and
  `structure HasAdjoint (f : E → F) (f' : F → E) : Prop` with `adjoint_inner_left`.

## `RealModelOps R Rs` is invisible to the rule compiler

- **What.** A rule stated over `[RealModelOps R Rs]` mentions the instance only through its
  projections (`RealModelOps.toROps R Rs inst`, `…toArrayType`, …), which the engine's pattern
  compiler holes (`Rule.lean`, `compileHead`: a non-variable instance argument is a hole), so the
  variable `inst` is never determined by a match and the rule compiles to kind `other`.
- **Where hit.** `NumLeanAD/NumLean/Rules/Dot.lean`, first version of the `dot` rules.
- **Workaround.** The rules are stated over the component classes of `Lawful.lean`'s section
  (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]`), which occur bare; a use site with
  `[RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]` instantiates them by projection.
- **Proposed.** Nothing in NumLean; the engine could learn to read a bundled instance off a
  projection (`C.toParent R Rs inst` with `inst` bare), or rules keep the component form.

## `rclikeOfRCOps` is `@[reducible]` and unfolds to a structure with a `let`

- **What.** `rclikeOfRCOps K` is a `@[reducible]` def whose body is `{ Bridge.instNormedFieldOfOps
  … with … }` (a `let __src := …` and lambdas, e.g. `smul := fun r x => …`). Lean's `Sym` matcher
  unfolds every `@[reducible]` declaration of a pattern (`Sym.preprocessType`,
  `unfoldReducible`; instances are `instanceReducible` and stay), so a pattern that copies the
  instance (`Key.inst`) gets binders and a masked type (`checkTypeMask`), and the rule is rejected.
- **Where hit.** `Rule.lean`, `compileHead`: the copies of the entries' instance arguments that
  expose missing variables. Fixed on the engine side (`selectCopies`: no copy whose head is
  `.reducible`; the exposed variables are read off `Tensor.instNormedAddCommGroup`).
- **Proposed.** `rclikeOfRCOps` as `instanceReducible` (`@[instance_reducible]` or a local
  instance wrapper) rather than `@[reducible]`, if `with_reducible_and_instances rfl` at `ℝ` still
  holds.
- **Also hit by.** Every scalar rule at a generic `R` (`ROps.exp`, `ROps.log`): `fun x : R =>
  ROps.exp x` mentions `ToReal R` only inside `rclikeOfRCOps R`, no tensor instance exposes it, so
  the rule compiles to `other`. **Worked around on the NumLeanAD side**: `NumLeanAD.rclikeOfOps R :=
  rclikeOfRCOps R` with `@[instance_reducible]` (`NumLeanAD/NumLean/Basic.lean`); every rule, test
  and `assuming` binder is stated with `letI := rclikeOfOps R`, the pattern compiler copies it and
  reads `ToReal R`, `LawfulROps R` off its arguments, and `.instances` transparency still unfolds it.
  NumLean's `rclikeOfRCOps` should carry `@[instance_reducible]` itself (then the wrapper goes).

## The simproc saw assigned metavariables for the instance arguments (engine side, fixed)

- **What.** Inside `assuming … rewrite_by simp only [revFDeriv_simproc]`, `Simp` handed the
  simproc `revFDeriv R ?inst …` with an assigned metavariable `?inst : RCLike R` (a congruence
  lemma's argument) where a tactic-mode `simp` on a statement hands the instance term; the engine
  built its prefix from `e.getAppArgs` and matched structurally, so every rule failed with "the
  body does not match" (for `dot`, the constant slot `y` failed with "no hypothesis …").
- **Where hit.** `NumLeanADNumLeanTests/DotTest.lean`, `pullbackDot`.
- **Fixed.** `Simproc.lean`: `instantiateMVars` on the simproc's input. `data_synth.debugMatch`
  (`Fwd.lean`) logs each rule tried, the key and the free variables and metavariables of the key.

## Found by the GradBench primals

Logged while porting the GradBench primals (`NumLeanADGradBench/`, branch `gradbench/primals`, NumLean
v4.35.0). NumLean is not edited from this repository; each entry says what is missing, where it is hit, and a
proposed signature.

## G1: no Ops-tier sum (`∑` needs `AddCommMonoid`)

- What: Mathlib's `∑ i, f i` (`Finset.sum`) needs `AddCommMonoid R`. NumLean gives it only through the scoped
  `instAddCommMonoidOfOps [AddMonoidOps K] [LawfulAddMonoidOps K]`
  (`NumLean/Interfaces/Algebra/Group/Lawful.lean:91`), and `Float64` has no `LawfulAddMonoidOps`, so no primal
  that runs at `Float64` can contain `∑`. NumLean has `View.sum` only (`Data/Tensor/View.lean:252`).
- Where hit: every eval (`NumLeanADGradBench.sum n f = Fin.foldl n (fun s i => s + f i) 0`,
  `NumLeanADGradBench/Common.lean`); the AD engine's sum rule is stated on `Finset.sum`
  (`NumLeanAD/AD/HasRevFDeriv.lean:538`).
- Proposed: `def Tensor.sum {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[n]) : R :=
  Fin.foldl n (fun s i => s + x[i]) 0` and `def Fin.sumOps {R : Type} [AddMonoidOps R] (n : Nat)
  (f : Fin n → R) : R`, with the Lawful-tier lemmas `theorem Tensor.sum_eq_finset_sum [LawfulAddMonoidOps R] :
  x.sum = ∑ i, x[i]` and `Fin.sumOps_eq_sum`, so one AD rule transports the `Finset.sum` rule.

## G2: `Tensor.maxEntry` only on `R^[n + 1]`, and no `Tensor.minEntry`

- What: `Tensor.maxEntry {n} (x : Tensor R (Fin (n + 1))) : R` (`NumLean/Data/Tensor/MaxEntry.lean`) fixes the
  shape `n + 1`; there is no `minEntry` and no `argmax`/`argmin`.
- Where hit: `lse` (input `R^[n + 1]`), `gmm` (components `R^[k + 1]`), `kmeans` (centroids `R^[k + 1, d]`, and
  the minimum over centroids is a hand-written `Fin.foldl k (fun m j => ROps.min m (d i j.succ)) (d i 0)`).
- Proposed: `def Tensor.minEntry {R Rs} [RealModelOps R Rs] {n : Nat} (x : R^[n + 1]) : R :=
  Fin.foldl n (fun m i => ROps.min m x[i.succ]) x[0]` with the spec lemmas of `maxEntry`; and the `Fin`-indexed
  forms `def Fin.maxOps [ROps R] (n : Nat) (f : Fin (n + 1) → R) : R` (likewise `minOps`) for a reduction over
  values that are not stored in a tensor (the `kmeans` distances), with the same AD rule as `maxEntry`.

## G3: no `Tensor.ofArray` / `Tensor.toArray`

- What: `Buffer.ofArray (a : Array K) : Buffer K` exists (`NumLean/Data/Buffer/Basic.lean:124`) but there is no
  `Tensor` constructor from an `Array X` with a size proof, and no `toArray`.
- Where hit: the decoders (`NumLeanADGradBench/Json.lean`: `vectorOf`, `matrixOf`, `matrixOfFlat`,
  `tensor3Of` build tensors with `Tensor.ofFn fun i => a[i]'…`, and `toArray`/`toArrayMat` read them back
  with `Array.ofFn fun i => x[i]`).
- Proposed: `def Tensor.ofArray {X Rs nX I nI} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX] [IndexType I nI]
  (a : Array X) (h : a.size = nI) : Tensor X I` (and `Tensor.ofArray' (a : Array X) : Tensor X (Fin a.size)`),
  `def Tensor.toArray (x : Tensor X I) : Array X`, with `getElem_ofArray`.

## G4: no scalar `sign`

- What: `ROps` has `abs`, `max`, `min`, `floor`, … but no `sign : R → R`.
- Where hit: `llsq` (`s_i = sign t_i`), written as `if 0 < t then 1 else if t < 0 then -1 else 0`
  (`NumLeanADGradBench/Llsq.lean`).
- Proposed: `ROps.sign : R → R` (the three-valued sign; `Real.sign` for ℝ), with the law
  `toReal (sign x) = Real.sign (toReal x)` under the rounding laws.

## G5 (minor): no row/column deletion (`minor`) or `submatrix`

- What: `det` by minors deletes row `0` and column `j`; NumLean has no submatrix/row-drop operation, so the
  minor is a `Tensor.ofFn` with an index map (`NumLeanADGradBench/Det.lean`). `Tensor.ofFn` is the right surface
  for the engine, so this is only a convenience gap.
- Proposed: `def Tensor.submatrix {R Rs} [RealModelOps R Rs] {n m n' m' : Nat} (A : R^[n, m])
  (r : Fin n' → Fin n) (c : Fin m' → Fin m) : R^[n', m']` (Mathlib's `Matrix.submatrix`), as `ofFn`.

## G6: no `log Γ` (`lgamma`)

- What: `ROps` has `exp`, `log`, `pow`, `sqrt`, the trigonometric and hyperbolic functions, but no `lgamma`
  (ADBench's `log_gamma_distrib` calls C's `lgamma`).
- Where hit: `gmm` (`NumLeanADGradBench/Gmm.lean`), which needs `log Γ` only at half-integers `≥ 1` and uses the
  finite recurrence `logGammaHalf` (`Γ(x + 1) = x Γ(x)`, `Γ(1/2) = √π`, `Γ(1) = 1`).
- Proposed: `ROps.lgamma : R → R` (`Real.log (Real.Gamma x)` for ℝ, C `lgamma` for floats) with its accuracy
  budget; or at least `def NumLean.logGammaHalf {R : Type} [ROps R] (s : Nat) : R` as a library function.

## G7: numeric literals in index tuples elaborate as `ℕ`

- What: `x[i, 0, j]` on `R^[l, 2, b]` fails (`GetElem (R^[l, 2, b]) (Fin l × ℕ × Fin b) …`): the tuple is
  elaborated before the index type is known, so `0 : ℕ`. The 1-D case `x[0]` and a 2-D `x[(0 : Fin n), j]` work.
- Where hit: `lstm` (gates and weight/bias rows) and `ht` (pose columns), solved with typed `abbrev`s
  (`weight : Fin 2`, `forget : Fin 4`, …) and `(0 : Fin 25)` annotations.
- Proposed: `instance {I I' : Type} [UntypedIndex I I' dom] : GetElem (Tensor X I) I' X (fun _ i' => dom i')`
  extended to product indices with `ℕ` components, e.g. `UntypedIndex (Fin n × J) (ℕ × J') (fun p => p.1 < n ∧
  dom' p.2)`, so that `x[i, 0, j]` elaborates with the bound as the `GetElem` side condition (`get_elem_tactic`),
  as Lean's `Array` does for `ℕ` indices.

## G8: no decidable `≠`/`=` on a generic real scalar

- What: `ROps` gives `LT`/`LE` with `DecidableRel` (`instDecidableLT`) and a `BEq`, but no `DecidableEq R`, so
  the reference's `if (sqtheta != 0)` cannot be written as `if sqtheta ≠ 0`.
- Where hit: `ba` Rodrigues (`NumLeanADGradBench/Ba.lean`), written `if 0 < sqtheta` (equivalent for a sum of
  squares of finite values).
- Proposed: `instance ROps.instDecidableEq {R : Type} [ROps R] : DecidableEq R := fun a b =>
  decidable_of_iff (a == b) …` with a `LawfulBEq R` statement under the rounding laws (IEEE equality is
  decidable); or document `0 < x`/`x == 0` as the idiom.

## G9: `Tensor.LookupMap` has no ordering invariant (parent-before-child)

- What: `LookupMap m n` certifies `get i < n` only. The skeleton fold of `ht` needs `parent b < b` (parents
  before children) for `relativesToAbsolutes` to be correct; with a bad order it silently reads the fold's
  initial zeros. `LookupMap.mk?` + `Buffer.ofArray` are otherwise the right checked lookup (ba, ht, from
  `Buffer UInt64` tables built by `(·.toUInt64)`).
- Where hit: `ht` (`NumLeanADGradBench/Ht.lean`, `parents : LookupMap 22 23` with `22` = root).
- Proposed: `structure Tensor.ParentMap (b : Nat) extends Tensor.LookupMap b (b + 1) where
  lt : ∀ i : Fin b, (get i).val < i.val ∨ (get i).val = b`, decided by the same `Nat.all` loop as `Valid`
  (`ParentMap.mk? (b : Nat) (table : Buffer UInt64) : Option (ParentMap b)`), so that the fold's correctness is
  a theorem.

## G10: no forward-mode scalar (`Dual R`) for nested AD stand-ins

- What: `particle` and `saddle` need gradients inside their primal (gradient descent inside gradient descent,
  and the derivative of an Euler loop along a parameter). Until `data_synth` provides nested AD these are
  hand-written (`NumLeanADGradBench/Particle.lean`, `Saddle.lean`, section "Hand-written derivatives"). NumLean
  has no `Dual R` (value, tangent) scalar with `ROps`-style operations, so the forward-mode pass through the
  Euler loop (`eulerD`, `accelD`) is written out operation by operation.
- Where hit: `Particle.objectiveGrad` (forward mode along `w` through `euler`), `Saddle.gradY`/`gradX`.
- Proposed: `structure NumLean.Dual (R : Type) where val : R; tan : R` with `instance [ROps R] : ROps (Dual R)`
  (the chain rules for `exp`, `log`, `sqrt`, `sin`, `cos`, division, …) and
  `instance [RealModelOps R Rs] : RealModelOps (Dual R) (Dual Rs)`, so that a generic primal instantiated at
  `Dual R` is a forward-mode derivative: the cheapest nested-AD stand-in, and a checker for the engine's rules.

## G11: no `sigmoid` (logistic function)

- What: `ROps` has `tanh` but no `sigmoid x = 1 / (1 + exp (−x))`; the reference's `lstm` gates use it.
- Where hit: `lstm` (`NumLeanADGradBench/Lstm.lean`, `sigmoid` as `1 / (1 + ROps.exp (-x))`, which overflows
  `exp` for large negative `x` where a library version would be stable).
- Proposed: `ROps.sigmoid : R → R` (`1 / (1 + exp (−x))`, computed stably), with its rounding budget and the
  law `toReal (sigmoid x) = 1 / (1 + Real.exp (−toReal x))`.

## G12: kernels in use whose AD rules do not exist yet

The primals use these NumLean operations; goal 2 needs a `HasRevFDeriv`/`HasFwdFDeriv` rule for each (in the
order the evals need them):

- `Tensor.ofFn`, `getElem` (`x[i]`, `x[i, j]`, triple and quadruple indices), `Tensor.replicate`: every eval.
- `Fin.foldl` (with scalar, product and tensor states): llsq, det, ode, lstm, ht, kmeans, lse.
- `Tensor.dot`: ba (`rot.dot rot`, `w.dot pt`, `proj.dot proj`), gmm (`qx.dot qx`, row norms), kmeans (row
  difference), lstm (`gold.dot ynorm`).
- `RNorm.rnorm`: the gradient-descent solver (particle, saddle).
- `Tensor.matMul`: ht (`3 × 3`, `4 × 4`, `nv × 3` by `3 × 3`). A batched `matMul` over a stacked `R^[22, 4, 4]`
  (or a tensor-of-matrices `ofFn`) would let the skinning be one product too.
- `Tensor.sumExp`: lstm. `Tensor.maxEntry`: lse, gmm (through `Lse.primal`). `Tensor.LookupMap.get` (constant
  index): ba, ht.
- Scalars: `ROps.exp`, `log`, `sqrt`, `sin`, `cos`, `tanh`, `max`, `min`, division, `ite` on value conditions
  (ba, ht, particle, saddle) and on index conditions (ode, det, lstm, ht).
