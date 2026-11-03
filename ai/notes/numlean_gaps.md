# NumLean gaps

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
