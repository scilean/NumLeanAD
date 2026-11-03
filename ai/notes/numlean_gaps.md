# NumLean gaps

Logged while porting the GradBench primals (`NumLeanADGradBench/`, branch `gradbench/primals`,
NumLean v4.35.0). NumLean is not edited from this repository; each entry says what is missing, where it
was hit, and a proposed signature.

## G1: no Ops-tier sum (`∑` needs `AddCommMonoid`)

- What: Mathlib's `∑ i, f i` (`Finset.sum`) needs `AddCommMonoid R`. NumLean gives it only through the
  scoped `instAddCommMonoidOfOps [AddMonoidOps K] [LawfulAddMonoidOps K]`
  (`NumLean/Interfaces/Algebra/Group/Lawful.lean:91`), and `Float64` has no `LawfulAddMonoidOps`, so no
  primal that runs at `Float64` can contain `∑`. NumLean has `View.sum` only (`Data/Tensor/View.lean:252`);
  no `Tensor.sum`, no `Fin`-indexed Ops-tier sum.
- Where hit: every eval; the AD engine's sum rule is stated on `Finset.sum`
  (`NumLeanAD/AD/HasRevFDeriv.lean:538`).
- Workaround: `NumLeanADGradBench.sum (n : Nat) (f : Fin n → R) : R := Fin.foldl n (fun s i => s + f i) 0`
  (`NumLeanADGradBench/Common.lean`), the fold shape of NumLean's own `Tensor.sumExp`.
- Proposed: `def Fin.sumOps {R} [AddMonoidOps R] (n : Nat) (f : Fin n → R) : R :=
  Fin.foldl n (fun s i => s + f i) 0` (or `Tensor.sum (x : R^[n]) : R`) in NumLean, with the Lawful-tier
  lemma `theorem Fin.sumOps_eq_sum [AddMonoidOps R] [LawfulAddMonoidOps R] : Fin.sumOps n f = ∑ i, f i`
  (under `open scoped` of the Mathlib instance), so one AD rule transports the `Finset.sum` rule.

## G2: `Tensor.maxEntry` only on `R^[n + 1]`, and no `Tensor.minEntry`

- What: `Tensor.maxEntry {n} (x : Tensor R (Fin (n + 1))) : R` (`NumLean/Data/Tensor/MaxEntry.lean`)
  fixes the shape `n + 1`; there is no `minEntry` and no `argmax`/`argmin`.
- Where hit: `lse` (input had to be `R^[n + 1]`), `kmeans` (centroids `R^[k + 1, d]`, and the minimum
  over centroids is a hand-written `Fin.foldl k (fun m j => ROps.min m (d i j.succ)) (d i 0)`).
- Proposed: `def Tensor.minEntry {n} (x : R^[n + 1]) : R := Fin.foldl n (fun m i => ROps.min m x[i.succ]) x[0]`
  with the same spec lemmas as `maxEntry`; and a `Fin`-indexed form
  `def Fin.maxOps [ROps R] (n : Nat) (f : Fin (n + 1) → R) : R` (likewise `minOps`) so that a reduction
  over values that are not stored in a tensor (the `kmeans` distances) has the same surface and the same
  AD rule as `maxEntry`.

## G3: no `Tensor.ofArray` / `Tensor.toArray`

- What: `Buffer.ofArray (a : Array K) : Buffer K` exists (`NumLean/Data/Buffer/Basic.lean:124`) but there
  is no `Tensor` constructor from an `Array X` with a size proof, and no `toArray`.
- Where hit: the reference checks (`NumLeanADGradBenchTests/Common.lean`), which build tensors with
  `Tensor.ofFn fun i => a[i]` (a copy with bounds checks) and read them back with `Array.ofFn fun i => x[i]`.
- Proposed: `def Tensor.ofArray {X Rs nX I nI} [...] (a : Array X) (h : a.size = nI) : Tensor X I`
  (and `Tensor.ofArray' (a : Array X) : Tensor X (Fin a.size)`), `def Tensor.toArray (x : Tensor X I) : Array X`,
  with `getElem_ofArray`.

## G4: no scalar `sign`

- What: `ROps` has `abs`, `max`, `min`, `floor`, … but no `sign : R → R`.
- Where hit: `llsq` (`s_i = sign t_i`), written as `if 0 < t then 1 else if t < 0 then -1 else 0`
  (`NumLeanADGradBench/Llsq.lean`).
- Proposed: `ROps.sign : R → R` (`copysign(1, x)` convention or the three-valued one; `Real.sign` for ℝ),
  with its rounding/lawful statement `toReal (sign x) = Real.sign (toReal x)`.

## G5 (minor): no row/column deletion (`minor`) or `submatrix`

- What: `det` by minors deletes row `0` and column `j`; NumLean has no submatrix/row-drop operation, so
  the minor is a `Tensor.ofFn` with an index map (`NumLeanADGradBench/Det.lean`). `Tensor.ofFn` is the
  right surface for the engine, so this is only a convenience gap.
- Proposed: `def Tensor.submatrix (A : R^[n, m]) (r : Fin n' → Fin n) (c : Fin m' → Fin m) : R^[n', m']`
  (Mathlib's `Matrix.submatrix`), as `ofFn`.

## G6: no `log Γ` (`lgamma`)

- What: `ROps` has `exp`, `log`, `pow`, `sqrt`, the trigonometric and hyperbolic functions, but no
  `lgamma : R → R` (ADBench's `log_gamma_distrib` calls C's `lgamma`).
- Where hit: `gmm` (`NumLeanADGradBench/Gmm.lean`), which needs `log Γ` only at half-integers `≥ 1` and
  uses the finite recurrence `logGammaHalf` (`Γ(x + 1) = x Γ(x)`, `Γ(1/2) = √π`, `Γ(1) = 1`).
- Proposed: `ROps.lgamma : R → R` (`Real.log (Real.Gamma x)` for ℝ, C `lgamma` for floats) with its
  accuracy budget; or at least `NumLean.logGammaHalf (s : Nat) : R` as a library function.

## G7: numeric literals in index tuples elaborate as `ℕ`

- What: `x[i, 0, j]` on `R^[l, 2, b]` fails (`GetElem (R^[l, 2, b]) (Fin l × ℕ × Fin b) …`): the tuple
  is elaborated before the index type is known, so `0 : ℕ`. The 2-D case `x[0, j]` with
  `(0 : Fin n)` written out works.
- Where hit: `lstm` (gates and weight/bias rows), solved with typed `abbrev`s (`weight : Fin 2`,
  `forget : Fin 4`, …) in `NumLeanADGradBench/Lstm.lean`.
- Proposed: an `UntypedIndex` instance (or a `GetElem` instance with coercions) accepting `ℕ`
  components in product indices, with the bound as the `GetElem` side condition (`get_elem_tactic`),
  as Lean's `Array` does for `ℕ` indices.

## G8: no decidable `≠`/`=` on a generic real scalar

- What: `ROps` gives `LT`/`LE` with `DecidableRel` (`instDecidableLT`) and a `BEq`, but no
  `DecidableEq R`, so the reference's `if (sqtheta != 0)` cannot be written as `if sqtheta ≠ 0`.
- Where hit: `ba` Rodrigues (`NumLeanADGradBench/Ba.lean`), written `if 0 < sqtheta` (equivalent for a
  sum of squares of finite values).
- Proposed: either document `0 < x`/`x == 0` as the idiom, or add `ROps.decEq`/`instDecidableEq`
  from `BEq` with a `LawfulBEq` statement under the rounding laws (IEEE equality is decidable).

## G9: `Tensor.LookupMap` has no ordering invariant (parent-before-child)

- What: `LookupMap m n` certifies `get i < n` only. The skeleton fold of `ht` needs
  `parent b < b` (parents before children) for `relativesToAbsolutes` to be correct; with a bad order
  it silently reads the fold's initial zeros.
- Where hit: `ht` (`NumLeanADGradBench/Ht.lean`, `parents : LookupMap 22 23` with `22` = root).
- Proposed: `structure ParentMap (b : Nat) extends LookupMap b (b + 1)` with
  `lt : ∀ i, (get i).val < i.val ∨ (get i).val = b`, decided by the same `Nat.all` loop as `Valid`
  (the previous attempt's `ParentMap.mk?`), so that the fold's correctness is a theorem.

## Note (not a NumLean gap): `LookupMap.mk?` + `Buffer.ofArray` worked as the checked lookup for
ba/ht without friction; `Buffer UInt64` tables built from `Array Nat` by `(·.toUInt64)`.

## G10: no forward-mode scalar (`Dual R`) or derivative stand-ins for nested AD

- What: `particle` and `saddle` need gradients inside their primal (gradient descent inside gradient
  descent, and the derivative of an Euler loop along a parameter). Until `data_synth` provides nested AD
  these are hand-written in `NumLeanADGradBench/Particle.lean` and `Saddle.lean` (section "Hand-written
  derivatives"). NumLean has no `Dual R` (value, tangent) scalar with `ROps`-style operations, so the
  forward-mode pass through the Euler loop (`eulerD`, `accelD`) is written out operation by operation.
- Where hit: `Particle.objectiveGrad` (forward mode along `w` through `euler`), `Saddle.gradY`/`gradX`.
- Proposed: `structure NumLean.Dual (R : Type) where val : R; tan : R` with an `ROps (Dual R)` instance
  (the chain rules for `exp`, `log`, `sqrt`, `sin`, `cos`, division, …) and `RealModelOps (Dual R) (Dual Rs)`
  so that a generic primal can be instantiated at `Dual R` for a forward-mode derivative: the cheapest
  nested-AD stand-in, and a checker for the engine's forward rules.
