# AD rules for NumLean's `Tensor`: design

Written 2026-11-03, before the first rule. Owner's directions of the same evening: rules are Mathlib-typed
theorems with no Ops/Lawful split in their statements; everything is generic over the scalar `R`, nothing
special for `ℝ` or `Float64`; the derivative program uses only the `*Ops` classes, which `Float64` has.

## The crux: how a derivative runs at `Float64`

`Float64` has `RealModelOps Float64 (Buffer Float64)` and `ROps Float64`, and no `LawfulROps` (only rounding
laws). `ℝ` has both tiers. Every Mathlib instance of `Tensor` (`NormedAddCommGroup`, `InnerProductSpace`, …)
needs the Lawful tier, so no derivative relation can be stated at `Float64` without an axiom, which NumLean
forbids. SciLean's answer is that axiom (`FloatAsReal.lean`, `sorry_proof` on `RCLike Float`); not ours.

Shape (to be proved by the `dot` test below):

- **Statement.** `HasRevFDeriv K f f'` over `[RCLike K] [NormedAddCommGroup X] [NormedSpace K X]
  [AdjointSpace K X]`, exactly as the existing rules. A `Tensor` rule is stated for a generic `R` with
  `[RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]` and `K := R` through NumLean's bridge:
  `rclikeOfRCOps R : RCLike R` is a `def` (not an instance, `semiOutParam`), introduced as `letI`; with it
  in scope `Tensor.instNormedSpaceRCLike` / `instInnerProductSpaceRCLike` apply at `K := R`, and NumLeanAD's
  `AdjointSpace` instance from `InnerProductSpace` closes the hypotheses.
- **Program.** `def grad {R Rs} [RealModelOps R Rs] (x : R^[n]) : R^[n]` whose body is the synthesized `f'`,
  Ops-tier only. It is produced by a new elaborator `assuming [ToReal R] [LawfulRealModelOps R]
  (_ : RCLike R := rclikeOfRCOps R) in <conv>` (SciLean's `rewrite_by … assuming`, `Util/RewriteBy.lean`):
  elaborate under the assumed local instances, run the simproc (`revFDeriv_simproc`), then check that the
  result mentions none of the assumptions and fail naming the first subterm that does.
- **Instance normalization.** The check fails as is: the engine fills a rule's `[NormedSpace K X]` with
  `instNormedSpaceRCLike`, whose `SMul` is defeq to `Tensor.instSMul` but syntactically Lawful-tier. So
  `assuming` normalizes instance subterms before the check: for each instance argument that depends on an
  assumption, synthesize the class again *without* the assumptions and replace when `isDefEq` (with
  instances transparency). This is a pass over the output, outside the engine's hot path.
- **Theorem.** `theorem grad_spec [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] :
  letI := rclikeOfRCOps R; HasRevFDeriv R f (fun x => (f x, fun dy => grad x dy))`, by `data_synth`
  (the same synthesis; the term matches by defeq). The Lawful hypotheses live only here.

Running at `Float64` is then instantiation: `grad (R := Float64)`, nothing else.

## Proofs at a generic `R`

`LawfulROps R` gives `requiv : R ≃ ℝ` (`toReal_bijective`), a ring hom (`toRealHom`), `toReal (rnorm x) = ‖·‖`
and `exp_eq_ofReal : ROps.exp x = ofReal (Real.exp (toReal x))`, likewise `log`, `sqrt`, `pow`, `sin`, `cos`.
So `R` is `ℝ` up to a normed-field isomorphism, and every scalar rule is Mathlib's `ℝ` fact transported along
it; one transport lemma (`HasFDerivAt` through `requiv`) serves all scalar functions. Scalar rules are for
`ROps.exp` etc., because generic programs are written with them (`Real.exp` is their `ℝ` instance by `rfl`).
Tensor facts: `getElem_add/sub/neg/smul/axpy`, `getElem_matVecMul : (A *ᵥ x)[i] = ∑ j, A[i,j] * x[j]`,
`inner_eq_sum_star`, `linearEquivFun`, `euclideanEquiv` (`Data/Tensor/Algebra/{Lawful,Equiv}.lean`).

## `AdjointSpace`

`Tensor` gets `AdjointSpace R (Tensor R I)` from NumLeanAD's generic `InnerProductSpace → AdjointSpace`
instance (`NumLeanAD/Mathlib/AdjointSpace/Basic.lean:92`) over `instInnerProductSpaceRCLike`. NumLean has its
own `AdjointSpace` (a Prop mixin over a fixed `Inner`, `NumLean/Mathlib/AdjointSpace/Basic.lean:79`) and its
own `HasAdjoint`: two classes of one name. Tonight: keep NumLeanAD's (the engine stays free of NumLean), qualify
names; the duplication is logged in `numlean_gaps.md` as the first thing to unify.

## Known gaps (details in `numlean_gaps.md`)

No `FiniteDimensional ℝ (ℝ^[n])`; no `fun_prop`/`fderiv` lemma for any tensor op (`continuous_getElem` only);
no `Tensor.sum`, `det`, `trace`, elementwise `exp`/`log`/`sqrt` (sums are `∑ i, x[i]` over the `Fintype` of
`IndexType`; `det`/`trace` exist on `STensor` only); `logSumExp`/`softmax`/`maxEntry` exist for `R^[n+1]`.

## Test: `dot` end to end

1. Bump to v4.35.0, add NumLean, `NumLeanAD/NumLean/` modules (rules), `NumLeanAD/Meta/Tactic/Assuming.lean`.
2. Rule `Tensor.dot.arg_xy.HasRevFDeriv_rule` (and `HasFwdFDeriv`) at generic `R`, proved.
3. `def gradDot [RealModelOps R Rs] (y x : R^[n]) : R^[n] := assuming … in (revFDeriv R (fun x => x.dot y) x).2 1`,
   evaluated at `Float64` against finite differences in `Tests/NumLeanADTests/NumLean/DotTest.lean`.
4. Then, in this order, as the evals need them: `x[i]`, `ofFn`, `+ - • neg axpy`, `matVecMul`, `vecMatMul`,
   `matMul`, `reshape`, `maxEntry`, `ROps.exp/log/sqrt/pow`, `logSumExp`, `softmax`.
