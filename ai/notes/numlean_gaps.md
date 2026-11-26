# NumLean gaps

Missing or awkward things in NumLean v4.35.0 met by the AD rules (`NumLeanAD/Rules/NumLean/`) and
by the GradBench primals (`Benchmarks/NumLeanADGradBench/`). NumLean is not edited from this repository; each
entry says what is missing, where it is hit and a proposed signature. One list, most important
first; the ids are stable (`Benchmarks/GRADBENCH.md` cites G1–G12), so they are not in order. The
limits of the engine met while writing the rules are in the second section.

## G27: multi-index decoding and loop counters on boxed `Nat`

- What. `Tensor.ofFn`/`getElem` at a product index `Fin a × Fin b` decode the flat position with
  `lean_nat_div`/`lean_nat_mod`/`lean_nat_mul` on boxed `Nat` and call `Fin.succ` out of line;
  `for_all_fast` loops count with `Nat`. `microbench`: 2.3 ns per element against 0.5 for a flat
  loop over `USize`. About a third of `det`'s primal; `llsq`'s backward step 2.5 ns against C++'s
  0.57; also `ht`, `gmm`, `kmeans`, `ba` (`ai/notes/performance.md`).
- Proposed. `IndexType.fromIdx`/`toIdx` with `USize` implementations (`@[implemented_by]`, the
  `Nat` versions as the spec), products decoded by `USize` div/mod (or by nested loops in `ofFn`,
  no division at all); `for_all_fast` over `0...n` with a `USize` counter and the `Nat` index
  materialized only where it is used.
- Status (2026-11-18, NumLean `6ed62af`). Still open; the measurement is
  `Benchmarks/FinIndexBench.lean` (imports `NumLean` only, `lake build finindexbench`), the brief for
  the fix `ai/notes/numlean_index_offset_brief.md`. Per element against a raw `USize` loop: a 1D read
  at `Idx64` 1.00× (already fine), at `Fin`/`Nat` 1.5×; a **2D read `A[i, j]` 6× with `Fin` or `Idx64`
  loops alike** (kmeans' distance 5.7–7×); `ofFn` over a product 2.2×; `setElem` at a pair 2.1–2.4×.
  The cost is the product offset, not the counter type: `IndexType.instProd`'s `toFin (a, b) =
  toFin b + nJ * toFin a` and `Tensor.offset i = (toFin i).1 * nX` in boxed `Nat` (`lean_nat_mul`,
  `lean_nat_add` per read, the row length itself boxed), whatever the type of `i` and `j`. Every
  index type reaches storage through `toFin : I → Fin n`. Proposed now: a machine-word offset path
  (e.g. an `IndexType` method `toUSize` with `toFin` as its specification below `USize.size`, used
  by `Tensor.get`/`set`/`ofFn`; `ofFn` over a product by nested loops). It is the main remaining gap
  of kmeans (14× the C++), det (8.5×), gmm, llsq and ode (`ai/notes/performance_2026-11-17.md`).

## G28: small fixed-size tensors are heap arrays with generic strided kernels

- What. `R^[2]`, `R^[3]`, `R^[11]` are `FloatArray`s; each `+`, `•`, `dot`, `*ᵥ` is a call into a
  strided kernel with offset/stride bookkeeping. `ba`: about 20 such operations per observation
  at about 6.5 ns each, the primal 6.8× C++.
- Proposed. Either a small-size fast path in the kernels (contiguous, no stride, unrolled for
  `n ≤ 4`), or a stack-allocated `STensor`-like representation for statically small shapes with
  the same `Tensor` API (NumLean's `STensor` exists, not interchangeable with `Tensor`).
- Status (2026-11-18). NumLean's `SmallTensor` (renamed from `STensor`) is the representation: ba's
  reprojection errors with it are 7.25× faster, as fast as the C++. NumLeanAD now has its AD rules
  (`Rules/NumLean/SmallTensor/`) and `ba` uses it (objective 2.3×, Jacobian 1.65× faster,
  `ai/notes/performance_2026-11-17.md` E5, E6). Limits met: a `SmallTensor` of 30 entries
  (`h(2, 15)`) is not unrolled at `Float64` (every access decodes the index); NumLean's
  `Inner R (SmallTensor R h(n))` is `dot` by its own instance, not the inner product of a Mathlib
  `InnerProductSpace` (which `SmallTensor` does not have), so the two must be kept apart.

## G29: no fusion: `y + c • k` is two kernels, `softmax` evaluates `exp` twice

- What. `y + c • k` allocates `c • k` then adds (`ode`: 18 allocating passes per RK4 step against
  C++'s 8); `Axpy.axpy` exists but nothing turns the expression into it. `Tensor.softmax` computes
  `exp (x i - max)` once for the sum and again for the entries (`lse`).
- Proposed. A Lawful-tier law `x + a • y = axpy a y x` usable as a rewrite by the AD tidy
  (`ops_simp`) and by users; `softmax` storing the exponentials once.

## G30: the zero laws of the products (`A *ᵥ 0 = 0`, `x.dot 0 = 0`, …) are not in NumLean

- What. Forward mode emits `A *ᵥ 0` for a constant operand (`ht`: a whole matrix product on zeros
  per bone). The laws hold only at a lawful scalar (at `Float`, `0 * ∞ = NaN`).
- Done here. `matMul_zero_left/right`, `matVecMul_zero_left/right`, `vecMatMul_zero_left/right`,
  `dot_zero_left/right` (`NumLeanAD/Rules/NumLean/{MatMul,MatVecMul,VecMatMul,Dot}.lean`, from the
  bilinear maps), `@[data_synth_simp]`. They belong in NumLean's Lawful tier next to `VMul`;
  NumLeanAD would then only tag them (`attribute [data_synth_simp] …`, as `ops_simp` tags
  `LawfulModuleOps.one_smul`). Also missing: `axpy a x 0 = a • x` (seen in `TensorOpsRuleTest`).

## G31: no index type for the strict lower triangle

- What. GradBench's `gmm` stores the strict lower triangle of each component's `Q` packed, column
  by column (`Qtimesx` of `gmm.hpp`). The primal carries the packing itself: `triSize d =
  d (d − 1) / 2` and `triIdx i j h = i (2d − i − 1) / 2 + (j − i − 1)` (`Gmm.lean`), read as
  `l[ik, triIdx i j _]` in `qTimesX`'s innermost loop. Each read evaluates the formula on boxed
  `Nat` (a multiply and a divide) and the stride `triSize d` again (34% of the primal, profiled
  2026-11-06; `@[inline]` removes only the calls, G27).
- Proposed. An index type `TriLower d` (pairs `(i, j)`, `i < j < d`) with `IndexType (TriLower d)
  (d * (d - 1) / 2)`, `toIdx`/`fromIdx` the column-major packing computed in `USize`, so that
  `l : R^[k + 1, TriLower d]` and the read is `l[ik, ⟨i, j, h⟩]`; ideally iteration over it in
  packing order (`for_all_fast p : TriLower d`), the running position of the C++
  (`Lparamsidx++`) with no division at all.
- Status (2026-11-18). The per-entry `triIdx` is now the largest part of gmm's objective at large `d`
  (75–85% in `qTimesX`'s inner loop at d = 64). Computing it once per column (E11 of
  `ai/notes/performance_2026-11-17.md`) makes the objective 1.2–1.6× faster, but as a per-entry
  `set` loop the Jacobian becomes 1.5–6× slower; the column is one axpy of a slice (G22).
- Status (2026-11-26, NumLean `fb851c2f`). Closed by NumLean's `TriangularIndex d 1 .lower .colMajor`
  (`Gmm.LTri`): `l : R^[k + 1, LTri d]`, reads `l[ik, ltri j i _]`, the position one `USize` formula.
  `Tensor.ofFn` over it is G35.

## G35: `Tensor.ofFn` over an index type decodes every position with `fromFin`

- What. `Tensor.ofFn f` over `TriangularIndex` calls `fromFin` per entry, and its `fromFin` is a
  `Nat.sqrt` (`NumLean/Index/Triangular.lean`): about 50 ns per entry. gmm's copy of a component's
  row of `l` (`Tensor.ofFn fun t : LTri d => l[ik, t]`, per point and component) made the objective
  16× and the Jacobian 6× slower at d = 64 than the flat `R^[triSize d]` it replaced (2026-11-26).
- Where hit: `Benchmarks/NumLeanADGradBench/Gmm.lean` (`compTerm`, `logWishartPrior`).
- Workaround: no copies of rows: `compTerm` reads `l[ik, ltri j i _]` where it is used, the prior
  takes `‖l‖²` of the whole matrix. A copy through the flat storage (`reindex`) is not an option in
  AD code (E41).
- Proposed. `Tensor.ofFn` walks the index type in storage order without decoding
  (`IndexType.foldl`/`forIn` with an in-order walk: nested loops for a triangle, the running position
  of the C++), or a `fromFin` in `USize` without `Nat.sqrt`.

## G36: `compile_ofFn` (`Tensor.ofFnK`): what the GradBench bodies need

- What, met writing the `Float64` fast paths (`NumLeanADGradBench/Kernel.lean`, 2026-11-26):
  1. the kernel is compiled to C only at a concrete `Float32`/`Float64` when the term is elaborated;
     a primal generic in `R` runs the interpreter of `KernelOps R`, so every fast path is a second
     definition at `Float64` with a theorem relating it to the generic primal;
  2. an index that is a structure (`TriangularIndex.mk`, `ltri j i h`) is refused (`unsupported
     index`): the reads go through `@[kernel_rewrite]` equations to the storage at `toFin`
     (`getElem_triangular`, `getElem_prod_triangular`);
  3. a fold (`Fin.foldl`) is taken as a statement, not as an operand (`min m (sum …)`, `a + sum …`,
     `(sum …) / 2` are refused): the folds are `let` values;
  4. the `@[kernel_rewrite]` equations are applied before the body's definitions are inlined, so a
     `sum` inside a definition (`sqDist`, `Gmm.mainTerm`) is reached only through an unfolding
     equation tagged `@[kernel_rewrite]` per definition (`sqDist_eq_sum`, `mainTerm_eq`);
  5. no conversion `Nat → real` and only scalar or small-tensor elements: an `argmin` (kmeans'
     assignment) cannot be a kernel output; the kernel writes the distances and the argmin is a loop
     of Lean.
- Proposed. (1) a way to attach a compiled kernel to a generic definition at `Float64` (a
  `@[csimp]`-like specialization by scalar); (2) `IndexType.toFin` of a structure index translated
  by unfolding; (3) folds as expressions (a fresh local); (4) the rewrites applied again after
  inlining; (5) `real(i)` (the IR has it) for an index cast.
- Request (5), agreed with Tomas on 2026-11-26 as an addition to the IR's front end. `compile_ofFn`
  translates `((e : Nat) : R)` (`Nat.cast`, also through `Fin.val`) to the IR's `real(e)`, with the
  step lemma `Lemmas.natCast` (the cast of the evaluated integer, exact below `2^53` at `Float64`,
  as the IR's semantics states it). With it kmeans' assignment is one kernel: a fold over the
  centroids carrying the pair `(m, real(best))` as a `real[2]` small tensor (or two scalar
  accumulators), the index read back with `Float.toUInt64` by the caller. Today the assignment is
  a Lean loop over the distance matrix (`KMeans.dirK`), 2.2× the C++ on `dir`.

## G32: no squared-distance kernel (`dist2`)

- What. `‖x − y‖²` is written `sqnorm (Tensor.ofFn fun l => x[l] - y[l])` (`dot` of a temporary)
  or as a scalar `sum` loop. `kmeans`' `sqDist` (rows of the points and the centroids, evaluated
  `n (k + 1)` times by `argmin` and `cost`): the temporary costs 1.8× on `cost` (0.9 against 0.5
  µs, the `sum` form measured 2026-11-06). `gmm` has the same pattern (`x[ix, :] − μ[ik, :]`, and
  the norms of rows of `qdiag` and `l`).
- Proposed (Tomas, 2026-11-06): the core operation on flat data with layouts, as `dot` is
  (`View.dot x y = TensorRingOps.tensorDot x.data.flat x.flatLayout y.data.flat y.flatLayout`,
  `dotStrided` the loop): `TensorRingOps.tensorDist2 xs xLayout ys yLayout : K`, implemented by a
  `dist2Strided` loop (`acc + (xs[xIdx] − ys[yIdx])²` per strided run, `USize` counters, no
  allocation), with `View.dist2` and `Tensor.dist2` as its front ends, so that a row of a matrix is
  an argument without a copy: `dist2 P[i, :]& C[j, :]&`. Lawful-tier spec `dist2 x y =
  (x - y).dot (x - y)` (and its `View` form through `extract`). NumLeanAD then gives it a rule
  (`Rules/NumLean/Dist2.lean`, two arguments as `dot`'s: gradient `2 (x − y)` and `−2 (x − y)`;
  the cotangent of a view argument an axpy into the slice of the cotangent, G22). Until then
  `sqDist` is the `sum` form.

## G33: batched kernels for vectorized AD, and a sparse tensor

- What. Vectorized forward mode keeps a batch of `M` tangents of `R^[J]` as the matrix `R^[J, M]`
  (`ai/notes/vectorized_ad.md`). `A *ᵥ dX` with a constant `A` is one `matMul`, but the batch of
  `dA *ᵥ x` (or `dA *ᵥ B`) contracts the middle axis of `dA : R^[(I × J) × M]`: no kernel, so the
  rule (`Rules/NumLean/VecFwd.lean`) applies the forward formula per column with `matMul` and
  reassembles the columns (`ofCols`): a copy of each column and `M` small products. `ht`'s skinning
  and bone products are of this kind.
- Proposed. A batched (strided) `matMul` over a stacked operand: `C[i, l, m] = Σ_j A[i, j, m] B[j, l]`
  and `Σ_j A[i, j] B[j, l, m]` as views of `R^[(I × J) × M]` (the layout is row-major, so these are
  `matMul`s with strides); and the sparse format of `ai/notes/sparse.md` (`SparseVector`:
  increasing indices, values; kernels merge-add, scale, dense·sparse `dot`, sparse `axpy` into a
  dense tensor, dense × sparse-rows `matMul`).

## G34: with an `RCLike R` in scope, `Star R` is found through Mathlib, slowly

- What. `Star K` has two instances at a scalar with `[RCOps R K]` and an `RCLike K` in scope (the
  lawful tier, `letI := rclikeOfOps R`): NumLean's parent projection `RCOps.toStar` and Mathlib's
  `InvolutiveStar.toStar`. Resolution tries Mathlib's first, and `InvolutiveStar R` goes through
  `StarAddMonoid R`, `StarRing R` and from there the order and category hierarchies at `R`
  (`CompleteLattice R`, `Fintype R`, `CategoryTheory.GrpObj`, …) before `RCLike.toStarRing`
  answers: about 2.5 million heartbeats (150 ms idle) per problem. `[Star K]` is a premise of
  `Tensor.instAddCommGroup`/`instAddMonoid`, so every `AddZeroClass`, `AddCommMonoid`,
  `AddCommGroup` of a tensor, or of a product with one, pays it: `AddZeroClass (R^[b])` costs 2642
  thousand heartbeats with the instance in scope and 175 without.
- Where hit. Elaboration of the GradBench primals (`ai/notes/engine_review.md`): the engine's simp
  tier asks for `AddZeroClass`/`AddCommMonoid` of the tensor types, each `autodiff` statement for
  the algebra of its domain.
- Worked around in `Rules/NumLean/Basic.lean`: `instance (priority := high) starOfRCOps
  [FieldOps R] [RCOps R K] : Star K := RCOps.toStar` (5 thousand heartbeats; `AddZeroClass (R^[b])`
  92 thousand).
- Proposed. In NumLean, the parent projection at a priority above Mathlib's path
  (`attribute [instance high] RCOps.toStar`), or `Star` not a premise of the additive structure of
  `Tensor` (it is not used by it).

## G1: no Ops-tier sum (`∑` needs `AddCommMonoid`)

- What: Mathlib's `∑ i, f i` (`Finset.sum`) needs `AddCommMonoid R`. NumLean gives it only through
  the scoped `instAddCommMonoidOfOps [AddMonoidOps K] [LawfulAddMonoidOps K]`
  (`NumLean/Interfaces/Algebra/Group/Lawful.lean:91`), and `Float64` has no `LawfulAddMonoidOps`,
  so no primal that runs at `Float64` can contain `∑`. NumLean has `View.sum` only
  (`Data/Tensor/View.lean:252`).
- Where hit: every eval. `NumLeanADGradBench.sum n f` (`Benchmarks/NumLeanADGradBench/Common.lean`) is now
  the `for_all_fast` loop `Id.run do let mut s := 0; for_all_fast h : i in 0...n do s := s + f
  (finOfMem i h); return s` (`ForAllIn'.forAllIn'` over `Std.Rco Nat`, the loop NumLean's own
  `Tensor.sumExp` runs), differentiated by the `forAllInAcc` rules
  (`NumLeanAD/Rules/NumLean/ForAllIn.lean`) once `for_all_simp` has unfolded the `do` block (or
  `sum_eq_forAllInAcc`, `Common.lean`, has rewritten the call in one step, leaving no `have` of
  the block behind: a gradient that keeps the primal's `let`s with `-zeta` needs that), with one
  closure per iteration on the tape; the engine's `Finset.sum` rule
  (`NumLeanAD/AD/HasRevFDeriv.lean`, `Finset.sum.arg_f.*`) is not reached.
- Proposed: `def Tensor.sum {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[n]) : R` as the
  same loop and `def Fin.sumOps {R : Type} [AddMonoidOps R] (n : Nat) (f : Fin n → R) : R`, with
  the Lawful-tier lemmas `theorem Tensor.sum_eq_finset_sum [LawfulAddMonoidOps R] : x.sum = ∑ i,
  x[i]` and `Fin.sumOps_eq_sum`, so one AD rule transports the `Finset.sum` rule (a sum's pullback
  needs no tape: `dx + ∑ i, (f i)' dy`).

## G23: a `for_all_fast` loop over `0...n` gives `i : Nat`, the primals index with `Fin n`

- What: `for_all_fast i in 0...n` ranges over `Std.Rco Nat` (the native ranges are `Nat`, `Int`,
  `UInt64`, `USize`; no `RcoNativeStep (Fin n)`, and a `Fin` range could not be written as
  `0...n` anyway), so the index is `i : Nat` with `h : i ∈ 0...n`. `x[i]` works through the
  `UntypedIndex` instance (`get_elem_tactic` proves `i < n` from `h`), but `x[i, j]`, `i.succ`,
  `i.rev`, `i.castSucc` and `Fin`-indexed helpers need a `Fin n`; NumLean has only
  `Fin.equivZeroRange n : Fin n ≃ {i // i ∈ 0...n}` (`Interfaces/Fold/RcoNative.lean`), an
  `Equiv` to apply at every use.
- Where hit: every rewritten loop of the primals (`Benchmarks/NumLeanADGradBench/Common.lean` `sum`, Horner
  in `Llsq.lean`, `KMeans.lean`, `Lstm.lean`, `Ht.lean`, `Det.lean`): `for_all_fast h : i in
  0...n do let i := finOfMem i h; …` with `NumLeanAD.finOfMem i h : Fin n := ⟨i, h.2⟩`
  (`NumLeanAD/Rules/NumLean/ForAllIn.lean`).
- Proposed: `def Std.Rco.toFin {n : Nat} (i : Nat) (h : i ∈ (0...n : Std.Rco Nat)) : Fin n` (or
  `Fin.ofMem`), or a `for_all_fast i : Fin n in …` form of the elaborator that binds the index as
  `Fin n` over a `Nat` range `0...n`.
- Status (2026-11-19, NumLean `ddc4877`). NumLean has `Fin.ofMem i h : Fin n` and `Fin.val_ofMem`;
  NumLeanAD still uses its own `finOfMem`, the switch is not done.

## G24: the `do` sugar of `for_all_fast` has no unfolding lemmas

- What: a `for_all_fast` block elaborates to `Id.run (bind (ForAllIn'.forAllIn' xs init (fun i h
  acc => Id.run (have …; pure acc'))) (fun acc => …))`. To state anything about the loop (here: to
  hand it to the AD engine) the `Id` wrappers must go; core has `Id.run_pure`/`Id.run_bind` but no
  `bind x f = f x`/`pure a = a` for `Id`, and NumLean has no simp set for its own `do` elements.
- Where hit: `@[for_all_simp]` (`NumLeanAD/Rules/NumLean/ForAllIn.lean`): `Id.run`'s unfolding,
  `Id.bind_eq_apply`, `Id.pure_eq_val`, `forAllIn'_eq_forAllInAcc` and the `Nat`-indexed read as
  a `Fin` read; `simp only [primal, …, for_all_simp]` before the engine in every gradient. The
  block's `have`s must be zeta-reduced (the engine takes `let` telescopes, not `have`), which
  duplicates a loop result read twice (`r.1`, `r.2`); the emitter shares the copies again.
- Proposed: a NumLean simp set `for_all_simp` (or `@[simp]` lemmas) with `Id.bind_eq`,
  `Id.pure_eq` and `forAllIn'` over `Std.Rco α` as `foldRcoNativeLoop`/the `List.foldl` of
  `rcoNativeEntries`, so that a user reasons about `for_all_fast` without knowing its elaboration.
- Status (2026-11-19, NumLean `ddc4877`). Closed: the attribute `for_all_simp` is NumLean's
  (`NumLean.Loop.Internal.ForAllSimpAttr`, with `Id.run_bind`, `Id.run_pure`,
  `ForAllIn'.run_forAllIn'`); `NumLeanAD/Rules/NumLean/SimpAttr.lean` imports it instead of
  registering its own, and NumLeanAD's lemmas are tagged into it as before.

## G25: the slice kernels `InjectiveView.set`/`View.extract` have no entry lemmas

- What: writing a tensor into a slice of a bigger one (`dst[i, :]& ` as an `InjectiveView`,
  `InjectiveView.set`, one `copySlice`) and reading a slice back (`View.extract`, one gather) are
  the kernels of a stacked tape, but neither has a lemma on its entries (`(dst.set src)[i, j] =
  src[j]`, `(v.extract)[j] = …`); `TensorType.getElem_copySlice` speaks of the flat buffer and its
  layouts only.
- Where hit: `TapeStack` (`NumLeanAD/Rules/NumLean/Tape/Stack.lean`): the stack of `n` tapes `τ` needs
  `get (set s i t) i = t` and `get (set s i t) j = get s j`. It is `Tensor τ (Fin n)` instead
  (the layout of `Tensor R (Fin n × I)`, which `Tensor.curry` reinterprets), where `Tensor.set`
  writes the slab (`HasFlatRepr.set`, a block copy) and `getElem` reads it (`readBlock`), with
  `getElem_set_eq`/`getElem_set_ne`; the read copies the block where a view would alias.
- Proposed: `theorem InjectiveView.getElem_set (dst : InjectiveView X J I) (src : View X J L) (j :
  J) : (dst.set src).data[dst.layout j] = src[j]` and `getElem_set_ne` off the layout's range,
  `theorem View.getElem_extract (v : View X J I) (j : J) : v.extract[j] = v.data[v.layout j]`; or
  `getElem`/`set` on `Tensor (Tensor X J) I` documented as the stacked slab's kernels.

## G12: kernels in use whose AD rules do not exist

The primals use these NumLean operations; goal 2 needs a `HasRevFDeriv`/`HasFwdFDeriv` rule for
each. With rules (`NumLeanAD/Rules/NumLean/`): `getElem` (`x[i]`, `x[i, j]` and any index type,
proved), `Tensor.dot`, `matVecMul`, `vecMatMul`, `matMul` (proved; `matMul` over `Fin` shapes,
E4), `sumExp`, `logSumExp` (proved), `•`, `axpy`, `reindex`, `reshape` (proved), `ROps.exp`,
`log`, `sqrt`, `sin`, `cos`, `tanh` (proved), `Tensor.ofFn` (proved, pi form: `Rules/OfFn.lean`;
at `Fin n`, and at any `IndexType I nI` by the `*_index_rule`s at priority 900, whose pullback
folds over `Fin nI` and reads `fromFin j`: `R^[k, d]` is `I = Fin k × Fin d`),
`Tensor.replicate` (proved, `simple` rules: `Rules/Replicate.lean`; the evals use it only as the
constant seed `replicate 0` of a fold, which the engine's `const` rule covers), `ite` on an index
condition (proved, `Rules/Ite.lean`, `ite` and `dite`); `Fin.foldl` (scalar, product and
tensor states), `Finset.sum`, `+ − * /` are the engine's generic rules. Without rules:

- `RNorm.rnorm`: the gradient-descent solver (particle, saddle).
- `Tensor.maxEntry`: lse, gmm (through `Lse.primal`); see G2 (no rule by design).
- A batched `matMul` over a stacked `R^[22, 4, 4]` (or a tensor-of-matrices `ofFn`) would let the
  skinning of `ht` be one product too.
- Scalars: `ROps.max`, `min`; `ite` on value conditions (ba, ht, particle, saddle). `ite` on index
  conditions (det, lstm, ht) has its rule (`Rules/Ite.lean`, proved, selected by the engine);
  `dite` (ode's `if h : i.val = 0`) is selectable; the constant factor `y[…]` stops at E1.

## G2: `Tensor.maxEntry` only on `R^[n + 1]`, no `Tensor.minEntry`, and no derivative rule

- What: `Tensor.maxEntry {n} (x : Tensor R (Fin (n + 1))) : R` (`NumLean/Data/Tensor/MaxEntry.lean`)
  fixes the shape `n + 1`; there is no `minEntry` and no `argmax`/`argmin`.
- Where hit: `lse` (input `R^[n + 1]`), `gmm` (components `R^[k + 1]`), `kmeans` (centroids
  `R^[k + 1, d]`, and the minimum over centroids is a hand-written
  `Fin.foldl k (fun m j => ROps.min m (d i j.succ)) (d i 0)`).
- Proposed: `def Tensor.minEntry {R Rs} [RealModelOps R Rs] {n : Nat} (x : R^[n + 1]) : R :=
  Fin.foldl n (fun m i => ROps.min m x[i.succ]) x[0]` with the spec lemmas of `maxEntry`; and the
  `Fin`-indexed forms `def Fin.maxOps [ROps R] (n : Nat) (f : Fin (n + 1) → R) : R` (likewise
  `minOps`) for a reduction over values that are not stored in a tensor (the `kmeans` distances).
- No derivative rule, by design: `maxEntry` is piecewise linear and not differentiable at ties
  (`x[i] = x[j]` with both maximal); a global rule
  `HasRevFDeriv R maxEntry (fun x => (maxEntry x, fun dr => dr • e_argmax))` is false there, and
  a one-sided or `sorry`'d rule would make the engine's output a theorem about a function whose
  derivative does not exist. The evals that use it should not differentiate through it:
  GradBench's `lse` is `logSumExp`, which NumLean computes as `m + log (∑ exp (x[i] - m))` with
  `m = maxEntry x` only for range (the shift cancels, `logSumExp_eq_log_sumExp`), so the primal
  calls `Tensor.logSumExp` as one kernel and the rule `Tensor.logSumExp.arg_x.*` gives `softmax`
  as its gradient; `gmm` likewise through `Lse.primal`. For `kmeans` the objective's `min` over
  centroids selects a cluster per point, and the derivative is taken with the assignment held
  fixed (the reference's `dir = J / H` uses the gradient and the Hessian diagonal of the selected
  terms): the assignment (`argmin`) should be computed outside the differentiated relation and
  passed in as data, and the differentiated function is the smooth sum of squared distances to
  the assigned centroids; `dir` is then formed from the engine's `J` and a diagonal `H` outside
  the relation, not as the derivative of a `min`.

## G20: `rclikeOfRCOps` is `@[reducible]` and unfolds to a structure with a `let`

- What: `rclikeOfRCOps K` is a `@[reducible]` def whose body is `{ Bridge.instNormedFieldOfOps
  … with … }` (a `let __src := …` and lambdas, e.g. `smul := fun r x => …`). Lean's `Sym` matcher
  unfolds every `@[reducible]` declaration of a pattern (`Sym.preprocessType`,
  `unfoldReducible`; instances are `instanceReducible` and stay), so a pattern that copies the
  instance (`Key.inst`) gets binders and a masked type (`checkTypeMask`), and the rule is
  rejected. Every scalar rule at a generic `R` (`ROps.exp`, `ROps.log`) is hit too: `fun x : R =>
  ROps.exp x` mentions `ToReal R` only inside `rclikeOfRCOps R`, no tensor instance exposes it, so
  the rule would compile to kind `other`.
- Where hit: `Rule.lean`, `compileHead`, the copies of the entries' instance arguments that expose
  missing variables (the engine's `selectCopies` makes no copy whose head is `.reducible`; the
  exposed variables are read off `Tensor.instNormedAddCommGroup`); every scalar rule of
  `Rules/RealFun.lean`.
- Workaround (NumLeanAD side): `NumLeanAD.rclikeOfOps R := rclikeOfRCOps R` with
  `@[instance_reducible]` (`NumLeanAD/Rules/NumLean/Basic.lean`); every rule, test and `assuming`
  binder is stated with `letI := rclikeOfOps R`, the pattern compiler copies it and reads
  `ToReal R`, `LawfulROps R` off its arguments, and `.instances` transparency still unfolds it.
- Proposed: `rclikeOfRCOps` as `instanceReducible` (`@[instance_reducible]` or a local instance
  wrapper) rather than `@[reducible]`, if `with_reducible_and_instances rfl` at `ℝ` still holds;
  then the wrapper goes.

## G21: no `Tensor`-level sum of the entries

- What: the flat buffers have `TensorRingOps.tensorSum` and views have `View.sum`
  (`NumLean/Data/Tensor/View.lean:252`), but there is no `Tensor.sum (x : Tensor R I) : R` with a
  `getElem`-level specification `x.sum = ∑ i, x[i]`.
- Where hit: `NumLeanAD/Rules/NumLean/Replicate.lean`: the adjoint of `c ↦ replicate c` is the
  sum of the entries of `dy`; the rules state it as the kernel `dy.dot (replicate 1)`
  (`dot_replicate_one`), one allocation of a tensor of ones per pullback.
- Proposed: `Tensor.sum (x : Tensor X I) : X` through `tensorSum`, with
  `theorem sum_eq_sum (x : Tensor R I) : x.sum = ∑ i, x[i]` at the lawful tier.

## G18: two `AdjointSpace`, two `HasAdjoint`

- What: `NumLean.AdjointSpace` (`NumLean/Mathlib/AdjointSpace/Basic.lean:79`, a `Prop` mixin
  over a fixed `Inner`) and `_root_.AdjointSpace` of NumLeanAD
  (`NumLeanAD/Mathlib/AdjointSpace/Basic.lean:72`, data: `core : InnerProductSpace.Core`);
  `NumLean.HasAdjoint` (`NumLean/Mathlib/AdjointSpace/Adjoint.lean:44`, a `Prop` structure) and
  `_root_.HasAdjoint` of NumLeanAD. Same names, same purpose, different classes.
- Where hit: `NumLeanAD/Rules/NumLean/Basic.lean`: with `open NumLean`, `AdjointSpace R (R^[n])` is
  ambiguous. The modules under `NumLeanAD/Rules/NumLean/` open `NumLean` only for named declarations
  and write `_root_.AdjointSpace`.
- Proposed: one `AdjointSpace` for both repositories. NumLeanAD's engine is free of NumLean, so
  the class should live in NumLean (or a shared Mathlib-only package) and NumLeanAD import it:
  `class AdjointSpace (𝕜 E) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] extends Norm₂ E`
  with `core`, `norm₂_sq_eq_re_inner`, `inner_top_equiv_norm` as in NumLeanAD, and
  `structure HasAdjoint (f : E → F) (f' : F → E) : Prop` with `adjoint_inner_left`.
- Tried (2026-11-06, branch `wip/numlean-adjointspace`): NumLeanAD on NumLean's classes. No
  blocker in the classes themselves (every space needs `[Inner K X] [AdjointSpace K X]`; the
  engine's reverse relations carry `AdjointSpace` although their definition needs only `Inner`, so
  that the engine copies the instance into the rules instead of synthesizing it). The cost is
  instance search: `Tensor.instInnerTensor` takes `[Star R]` (with `RingOps R`, …), and at a
  generic `R` under `letI := rclikeOfOps R` the search for `Star R` takes ~60 ms (it explores
  `Field R`, `Fintype R`, `Unique R`, `Group R`, category-theory instances before succeeding);
  `autodiff` elaborates dozens of statements over a product of tensors, ~0.3 s each, and
  `Lstm.lean` goes from 15 s to 30 s. Priorities on NumLean's `Inner` instances do not help (the
  cost is inside `instInnerTensor`'s own arguments). Deep products also need
  `synthInstance.maxSize` above 128: `instInnerProd` takes `[Add K]` at every level.
- Proposed (besides the one class): a cheap `Star R` at a `RealModelOps` scalar (an Ops-tier
  instance, `star := id`), or `instInnerTensor` stated over the Ops tier without `Star`.

## G26: `ensureProxyEquivExposed` packs a structure as `Sigma`, whatever the configuration

- What: `NumLean.Meta.ExposedProxyType.ensureProxyEquivExposed config indVal`
  (`NumLean/Meta/ExposedProxyType.lean`) takes Mathlib's `ProxyEquivConfig`, whose
  `mkCtorProxyType` chooses the proxy type. For a structure it takes the fast path
  `mkSingleCtorStructureEquiv?`, which packs and unpacks the fields with `Sigma.mk`/`Sigma.fst`
  (`packProxyFields`, `unpackProxyFields`) regardless of the proxy type: with a proxy of right-nested
  `Prod`s the proxy type is defined (`V3.proxy := Float × Float × Float`), then the equivalence
  fails with `Sigma.fst p` at `p : Float × Float × Float`. Mathlib's own `ensureProxyEquiv` respects
  the configuration (the `match`-based equivalence; `(e.symm s).1 = s.x` and `(e p).y = p.2.1` by
  `rfl`), but does not expose its declarations, so those `rfl`s fail in a second module (checked).
- Where hit: `derive_ad_structure` (`NumLeanAD/Meta/Deriving/Structure.lean`) needs `S ≃ P` with
  `P` the right-nested product of the field types (the AD rules are stated for `Prod`; `Sigma` is
  not a module), so it builds the equivalence itself (`S.prodEquiv`, about ten lines: `toFun s :=
  (s.x, s.y, s.z)`, `invFun p := ⟨p.1, p.2.1, p.2.2⟩`, laws by `rfl`) instead of NumLean's proxy.
- Proposed: the fast path packs along the configured proxy, or NumLean ships the product
  configuration with it:
  `def ProxyEquivConfig.prod (indVal : InductiveVal) : Mathlib.ProxyType.ProxyEquivConfig`
  (non-dependent fields as `A × B × C`, `Unit` for none, an error on a dependent or `Prop` field),
  with `mkSingleCtorStructureEquiv?` reading the fields through `Prod.fst`/`Prod.snd` and building
  with `Prod.mk` when the proxy is a product. `derive_ad_structure` would then call
  `ensureProxyEquivExposed (.prod indVal) indVal` and keep only the linearity laws
  (`map_add`, `map_zero`, `map_neg`, `map_sub`, `map_smul`) on top of `S.proxyEquiv`.

## G13: no `Tensor`-level outer product (`ger`)

- What: `TensorRingOps.tensorGer` (`NumLean/Interfaces/TensorAlgebra.lean:72`, `A += α x yᵀ` on
  flat buffers with layouts) has no `Tensor` wrapper the way `tensorGemv`/`tensorGemm` have
  `matVecMul`, `vecMatMul`, `matMul` (`Data/Tensor/Algebra/VMul.lean`).
- Where hit: `NumLeanAD/Rules/NumLean/MatVecMul.lean`: the pullback of `A ↦ A *ᵥ x` is the outer
  product `dy ⊗ x`, written `Tensor.ofFn fun ij => dy[ij.1] * x[ij.2]` (an `ofFn`, not a kernel).
  Likewise `vecMatMul` in `A` (`x ⊗ dy`).
- Proposed: `def Tensor.outer (x : Tensor R I) (y : Tensor R J) : Tensor R (I × J)` by
  `tensorGer` with `α := 1` on `0`, and `getElem_outer : (x.outer y)[i, j] = x[i] * y[j]`; the AD
  rule then rewrites the `ofFn` to it.

## G14: no `Tensor.transpose`

- What: no transpose of a matrix tensor (`Tensor R (I × J) → Tensor R (J × I)`), neither as a
  copy nor as a view with a swapped layout.
- Where hit: `NumLeanAD/Rules/NumLean/MatMul.lean`: the pullbacks of `A *ᵥ B` are `dC *ᵥ Bᵀ` and
  `Aᵀ *ᵥ dC`; the transposes are `Tensor.ofFn fun ji => A[ji.2, ji.1]` (a copy by `ofFn`).
- Proposed: `def Tensor.transpose (A : Tensor R (I × J)) : Tensor R (J × I)` with
  `getElem_transpose : Aᵀ[j, i] = A[i, j]`, or `tensorGemm` with the transposed layout flags so
  the pullbacks are one `gemm` call each.

## G15: no elementwise `exp` (`Tensor.exp`)

- What: no elementwise `exp` (or `log`, `sqrt`) on tensors; `sumExp` loops over `ROps.exp x[i]`.
- Where hit: `NumLeanAD/Rules/NumLean/LogSumExp.lean`: the gradient of `sumExp` is the elementwise
  exponential, written `Tensor.ofFn fun i => ROps.exp x[i]` (an `ofFn`, not a kernel).
- Proposed: `def Tensor.exp (x : Tensor R I) : Tensor R I` (a `map` kernel) with
  `getElem_exp : (exp x)[i] = ROps.exp x[i]`; the rule then rewrites the `ofFn` to it.

## G16: `logSumExp` and `softmax` have no exact (Lawful-tier) unfolding lemmas

- What: `Algorithms/LogSumExp.lean` has rounding bounds for `logSumExp` and `softmax` but no exact
  identities at a lawful real scalar: `sumExp x = ∑ i, exp x[i]`, `logSumExp x = log (sumExp x)`
  (the max shift cancels), `softmax x = ofFn fun i => exp x[i] / sumExp x`.
- Where hit: `NumLeanAD/Rules/NumLean/LogSumExp.lean`: `Tensor.sumExp_eq_sum` (from
  `Fin.foldl_add_eq_sum`), `logSumExp_eq_log_sumExp`, `softmax_eq`, proved there from `LawfulROps`
  through `toReal` (`toReal_injective`, `exp_eq_ofReal`, `log_eq_ofReal`, `Real.log_mul`); the AD
  rule for `logSumExp` is for the smooth function `log (∑ exp)`, whose gradient is `softmax`.
- Proposed: the three lemmas under `[LawfulROps R]` in `Algorithms/LogSumExp.lean`, next to the
  bounds, so the exact algorithm is documented once.

## G17: no `FiniteDimensional K (Tensor X I)`

- What: `Tensor X I` has `linearEquivFun : Tensor X I ≃ₗ[K] (I → X)` and `euclideanEquiv` but no
  `FiniteDimensional` instance, which `LinearMap.continuous_of_finiteDimensional` and the
  boundedness of bilinear kernels need.
- Where hit: `NumLeanAD/Rules/NumLean/MatVecMul.lean`, `Tensor.finiteDimensional` (a theorem under
  `letI := rclikeOfOps R`, from `linearEquivFun.symm.finiteDimensional`), used as `haveI`.
- Proposed: `instance [FiniteDimensional K X] : FiniteDimensional K (Tensor X I) :=
  linearEquivFun.symm.finiteDimensional` next to `instModule` in `Data/Tensor/Algebra/Equiv.lean`.

## G10: no forward-mode scalar (`Dual R`) for nested AD stand-ins

- What: `particle` and `saddle` need gradients inside their primal (gradient descent inside
  gradient descent, and the derivative of an Euler loop along a parameter). Until `data_synth`
  provides nested AD these are hand-written (`Benchmarks/NumLeanADGradBench/Particle.lean`, `Saddle.lean`,
  section "Hand-written derivatives"). NumLean has no `Dual R` (value, tangent) scalar with
  `ROps`-style operations, so the forward-mode pass through the Euler loop (`eulerD`, `accelD`) is
  written out operation by operation.
- Where hit: `Particle.objectiveGrad` (forward mode along `w` through `euler`), `Saddle.gradY`/
  `gradX`.
- Proposed: `structure NumLean.Dual (R : Type) where val : R; tan : R` with
  `instance [ROps R] : ROps (Dual R)` (the chain rules for `exp`, `log`, `sqrt`, `sin`, `cos`,
  division, …) and `instance [RealModelOps R Rs] : RealModelOps (Dual R) (Dual Rs)`, so that a
  generic primal instantiated at `Dual R` is a forward-mode derivative: the cheapest nested-AD
  stand-in, and a checker for the engine's rules.

## G3: no `Tensor.ofArray` / `Tensor.toArray`

- What: `Buffer.ofArray (a : Array K) : Buffer K` exists (`NumLean/Data/Buffer/Basic.lean:124`) but
  there is no `Tensor` constructor from an `Array X` with a size proof, and no `toArray`.
- Where hit: the decoders (`Benchmarks/NumLeanADGradBench/Json.lean`: `vectorOf`, `matrixOf`,
  `matrixOfFlat`, `tensor3Of` build tensors with `Tensor.ofFn fun i => a[i]'…`, and `toArray`/
  `toArrayMat` read them back with `Array.ofFn fun i => x[i]`).
- Proposed: `def Tensor.ofArray {X Rs nX I nI} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
  [IndexType I nI] (a : Array X) (h : a.size = nI) : Tensor X I` (and
  `Tensor.ofArray' (a : Array X) : Tensor X (Fin a.size)`),
  `def Tensor.toArray (x : Tensor X I) : Array X`, with `getElem_ofArray`.

## G4: no scalar `sign`

- What: `ROps` has `abs`, `max`, `min`, `floor`, … but no `sign : R → R`.
- Where hit: `llsq` (`s_i = sign t_i`), written as `if 0 < t then 1 else if t < 0 then -1 else 0`
  (`Benchmarks/NumLeanADGradBench/Llsq.lean`).
- Proposed: `ROps.sign : R → R` (the three-valued sign; `Real.sign` for ℝ), with the law
  `toReal (sign x) = Real.sign (toReal x)` under the rounding laws.

## G6: no `log Γ` (`lgamma`)

- What: `ROps` has `exp`, `log`, `pow`, `sqrt`, the trigonometric and hyperbolic functions, but no
  `lgamma` (ADBench's `log_gamma_distrib` calls C's `lgamma`).
- Where hit: `gmm` (`Benchmarks/NumLeanADGradBench/Gmm.lean`), which needs `log Γ` only at half-integers
  `≥ 1` and uses the finite recurrence `logGammaHalf` (`Γ(x + 1) = x Γ(x)`, `Γ(1/2) = √π`,
  `Γ(1) = 1`).
- Proposed: `ROps.lgamma : R → R` (`Real.log (Real.Gamma x)` for ℝ, C `lgamma` for floats) with
  its accuracy budget; or at least `def NumLean.logGammaHalf {R : Type} [ROps R] (s : Nat) : R` as
  a library function.

## G11: no `sigmoid` (logistic function)

- What: `ROps` has `tanh` but no `sigmoid x = 1 / (1 + exp (−x))`; the reference's `lstm` gates
  use it.
- Where hit: `lstm` (`Benchmarks/NumLeanADGradBench/Lstm.lean`, `sigmoid` as `1 / (1 + ROps.exp (-x))`, which
  overflows `exp` for large negative `x` where a library version would be stable).
- Proposed: `ROps.sigmoid : R → R` (`1 / (1 + exp (−x))`, computed stably), with its rounding
  budget and the law `toReal (sigmoid x) = 1 / (1 + Real.exp (−toReal x))`.

## G7: numeric literals in index tuples elaborate as `ℕ`

- What: `x[i, 0, j]` on `R^[l, 2, b]` fails (`GetElem (R^[l, 2, b]) (Fin l × ℕ × Fin b) …`): the
  tuple is elaborated before the index type is known, so `0 : ℕ`. The 1-D case `x[0]` and a 2-D
  `x[(0 : Fin n), j]` work.
- Where hit: `lstm` (gates and weight/bias rows) and `ht` (pose columns), solved with typed
  `abbrev`s (`weight : Fin 2`, `forget : Fin 4`, …) and `(0 : Fin 25)` annotations.
- Proposed: `instance {I I' : Type} [UntypedIndex I I' dom] : GetElem (Tensor X I) I' X
  (fun _ i' => dom i')` extended to product indices with `ℕ` components, e.g.
  `UntypedIndex (Fin n × J) (ℕ × J') (fun p => p.1 < n ∧ dom' p.2)`, so that `x[i, 0, j]`
  elaborates with the bound as the `GetElem` side condition (`get_elem_tactic`), as Lean's
  `Array` does for `ℕ` indices.

## G8: no decidable `≠`/`=` on a generic real scalar

- What: `ROps` gives `LT`/`LE` with `DecidableRel` (`instDecidableLT`) and a `BEq`, but no
  `DecidableEq R`, so the reference's `if (sqtheta != 0)` cannot be written as `if sqtheta ≠ 0`.
- Where hit: `ba` Rodrigues (`Benchmarks/NumLeanADGradBench/Ba.lean`), written `if 0 < sqtheta` (equivalent
  for a sum of squares of finite values).
- Proposed: `instance ROps.instDecidableEq {R : Type} [ROps R] : DecidableEq R := fun a b =>
  decidable_of_iff (a == b) …` with a `LawfulBEq R` statement under the rounding laws (IEEE
  equality is decidable); or document `0 < x`/`x == 0` as the idiom.

## G5 (minor): no row/column deletion (`minor`) or `submatrix`

- What: `det` by minors deletes row `0` and column `j`; NumLean has no submatrix/row-drop
  operation, so the minor is a `Tensor.ofFn` with an index map (`Benchmarks/NumLeanADGradBench/Det.lean`).
  `Tensor.ofFn` is the right surface for the engine, so this is only a convenience gap.
- Proposed: `def Tensor.submatrix {R Rs} [RealModelOps R Rs] {n m n' m' : Nat} (A : R^[n, m])
  (r : Fin n' → Fin n) (c : Fin m' → Fin m) : R^[n', m']` (Mathlib's `Matrix.submatrix`), as
  `ofFn`.

## G22: views in the primals and in the pullbacks

- What. `Tensor.View`/`InjectiveView` (`NumLean/Data/Tensor/View.lean`) give owning, allocation-free
  slices with in-place `+ − neg •` of a `View` or a `Tensor` into an `InjectiveView`, `extract`,
  `set`, `fill`, `dot`, `sum`, and `vecMatMulAdd`/`matVecMulAdd`/`matMulAdd` accumulating into an
  injective view. The primals use none of it: every row, column or block is a copy by `Tensor.ofFn`
  with pair-index reads (Ht 20, Ba 15, Lstm 12, Gmm 8, Ode 7, Det 3 uses), which costs an allocation
  and the product-index decode per element (`microbench`: 4× over a flat loop). The pullbacks the
  engine emits accumulate with `dx.set j (dx[j] + dr)` (one entry) or a whole-tensor add; a
  view-level accumulation `dA[i, :]& += du` (an `InjectiveView` add) would be the right primitive
  for a row's cotangent, with no allocation when the tensor is exclusive.
- Tried (2026-11-04, `lake lean` at Float64): `(A[i, :]& + u).data` is clean (the slice is an
  `InjectiveView` with injectivity discharged, the `+` in place, the row read back correct);
  `(A[i, :]&).dot y` with `y : R^[4]` is a type error (`View.dot` takes two `View`s and even
  `y.toView` needs the ascription `(y.toView : View R (Fin 4) (Fin 4))`: the second view's source
  index is unconstrained, so the coercion does not fire), likewise `sum`; `A[i, :]& + a • u`
  allocates `a • u`. The elaborated slice is `(A.mkView ((FinHTupleMap.const …).prod
  (FinHTupleMap.contiguous1D 0 _))).toInjective _`: one rule over `mkView A layout` covers every
  slice, but programs print noisily without a delaborator for the notation.
- Missing API, as far as the primals and pullbacks need it: mixed `Tensor`/`View` instances for
  `dot` (and `sum` of a view against a tensor) as `VMul` has them; `axpy` into an injective view
  (`v += a • u` without the `a • u` temporary); a `View` on the right of `Tensor` arithmetic
  (`Tensor + View`); a delaborator for the slice notation; `View.ofFn`/`extract` with spec lemmas in
  the Lawful tier (`getElem_extract`, `extract_add`, `add_data`, `data_add`: what `(v + u).data` is
  entrywise), without which no rule can be proved; `View.dot`, `View.sum` spec lemmas; a slice of a
  `Tensor R (Fin n × I)` along the first axis as a `View` (the per-step tape of a fold stored
  stacked); batched `matMul` over a view of stacked matrices (`ht`'s skinning, G12).
- Where it would land. (1) Primals: rows and blocks read through slices instead of `ofFn` copies
  (`Gmm.lean` `qrow`/`lrow`, `Ba.lean` camera rows, `Ht.lean` blocks, `Lstm.lean` gate slices).
  (2) AD rules: a slice is a `View` and stays one in programs (`dot`, `sum`, `*ᵥ`, in-place `+`
  take views); `extract` only where a `Tensor` is required, and it is the strided gather
  (`@[implemented_by extractImpl]`), never an `ofFn`. The rule's statement uses the logical
  definition (`ofFn fun j => A[layout j]`, as `getElem_ofFn` is `ofFn`'s spec) only in the proof;
  the emitted witnesses are `extract` and, for the adjoint, `set`/the in-place `InjectiveView` add
  into the slice of the cotangent, the accumulation primitive of the restriction step (`restrict_fst`/`restrict_snd` route a
  component update into `dx.1`; a row update routes into `dA[i, :]&`). (3) The owning discipline
  (give up the tensor after slicing, recover with `.data`) must hold in emitted programs for the
  in-place path to be taken: the emitter would have to keep `dA` exclusive across the fold.
- Proposed order: the read direction first (slice rules, primals rewritten, ht/ba re-timed), then
  the owning update direction with the restriction step.
- Design (agreed with Tomas, 2026-11-06): **views are never the differentiated variable, and need
  no algebraic structure of their own.** The variable stays the source tensor `A : Tensor R IX`;
  `A ↦ A[i, :]` is a linear map `Tensor R IX → Tensor R I`, and its adjoint is the scatter-add
  into the slice, `dA[i, :]& += dv`, the `InjectiveView`'s action by a `Tensor R I`. That
  `AddTorsor` structure is exactly the right one: it is the `HasRevFDerivUpdate` shape
  (`dx ↦ dx + adjoint dy`) restricted to the slice, so no derivative over affine spaces is needed.
  `InjectiveView + InjectiveView → InjectiveView` is not a group operation (which source survives
  outside the slice; no zero independent of the source); `v +ᵥ w.extract` is fine as a program
  step. Giving the views of a fixed layout the vector space of their source would make `+` add
  whole sources, not slices: rejected as misleading. So the rules are stated over `Tensor`
  functions whose bodies slice, e.g. `fun A => (A[i, :]&).dot y` with pullback
  `dA[i, :]& += dr • y` (an axpy into an injective view) and `fun A => A[i, :]& *ᵥ B` with
  pullback `matMulAdd` into the view; views occur only transiently in emitted programs, their
  meaning through `extract`/`ofFn` in the proofs.
- Needed from NumLean for that, in order: Lawful-tier spec lemmas of `extract`, `set` and the
  in-place `+=` (what `(v +ᵥ u).data` is entrywise, the outside of the slice unchanged); axpy and
  `matMulAdd`/`vecMatMulAdd` into an `InjectiveView`, with spec lemmas; mixed `Tensor`/`View`
  instances of `dot` and `sum`; a delaborator for the slice notation. Where it lands first: the
  gather copies of `det` (minors), `ba`, `kmeans`, `gmm`, and the zero `R^[11]` cotangents of
  `ba`'s gathers (`ai/notes/performance.md`); and `lstm`, where `writeLayer` rebuilds the whole
  state `R^[l, 2, b]` by `ofFn` (three-level index decoding, G27) to replace one layer's row: per
  step `l · 2lb` entries written (512 at `l4-c16`) against `2b` for a slice `set`, the largest
  elementwise term of the primal by this count (not profiled). `readLayer` copies two rows, the
  input and target rows of `seq` are copied, and the pullbacks of `readLayer`/`writeLayer` build
  full-state cotangents where a slice `+=` and a slice zeroing would do.
- Status (2026-11-18, NumLean `6ed62af`, `NumLean/Tensor/View.lean`, `ViewLemmas.lean`). Present:
  slices as views (`mkView`, `A[i, :]&`), `InjectiveView + View`/`- View`/`+ Tensor` in place (the
  `tensorAxpy` kernel with coefficient `±1`), `SMul R (InjectiveView …)` (scales the destination),
  `extract`, `set`, `fill`, `dot`, `sum`; lemmas `getElem_extract`, `getElem_set`, `getElem_set_ne`,
  `add_toView`, `sub_toView`, `data_toView`, `data_mkView`. Still missing for the primals and the AD
  rules: (1) **`InjectiveView.axpy a src`**, `dst += a • src` in place (the kernel `tensorAxpy a`
  exists, the API exposes only `a = 1`, so `a • src` needs a temporary); (2) the **entry-wise
  specification of `+=`/axpy into a view** (what `(dst.axpy a src).data[k]` is inside and outside
  the slice), without which no AD rule can be proved; (3) the mixed `Tensor`/`View` `dot` and `sum`
  noted above. With (1)–(2), NumLeanAD's rules of a slice update over the tensors (this entry's
  design: `fun (res, src, a) => res with res[slice] += a • src[slice']`, pullback `dres` through,
  `dsrc[slice'] += a • dres[slice]`, `da += dres[slice] · src[slice']`: whole-slice kernels).
- First user (2026-11-18): gmm's `qTimesX` as the C++ computes it, column `i` of the packed strict
  lower triangle one slice axpy, `res[i+1 : d]& += x_i • lrow[start_i : start_i + d − i − 1]&`
  (`start_i` once per column, no `triIdx` per entry, G31). The per-entry `set`-loop version (E11) is
  1.2–1.6× faster on the objective and 1.5–6× slower on the Jacobian: the slice is the granularity
  the derivative needs. Next users: det's minors, lstm's `readLayer`/`writeLayer` (a row read and a
  row write), the gathers of ba and kmeans.

## G9: `Tensor.LookupMap` has no ordering invariant (parent-before-child)

- What: `LookupMap m n` certifies `get i < n` only. The skeleton fold of `ht` needs `parent b < b`
  (parents before children) for `relativesToAbsolutes` to be correct; with a bad order it silently
  reads the fold's initial zeros. `LookupMap.mk?` + `Buffer.ofArray` are otherwise the right
  checked lookup (ba, ht, from `Buffer UInt64` tables built by `(·.toUInt64)`).
- Where hit: `ht` (`Benchmarks/NumLeanADGradBench/Ht.lean`, `parents : LookupMap 22 23` with `22` = root).
- Proposed: `structure Tensor.ParentMap (b : Nat) extends Tensor.LookupMap b (b + 1) where
  lt : ∀ i : Fin b, (get i).val < i.val ∨ (get i).val = b`, decided by the same `Nat.all` loop as
  `Valid` (`ParentMap.mk? (b : Nat) (table : Buffer UInt64) : Option (ParentMap b)`), so that the
  fold's correctness is a theorem.

# Engine limits met by the rules

Limits of `data_synth` (`NumLeanAD/Meta/Tactic/DataSynth/`) met while writing the Tensor rules, with
the workaround the rules take. Two others are resolved in NumLeanAD and are not listed: the
simproc's input is `instantiateMVars`'d (`Simproc.lean`; under NumLean's `t rewrite_by cs` the
term's instance arguments are metavariables that `Simp` hands the simproc assigned), and
`selectCopies` makes no copy of an instance whose head is `.reducible` (G20).

## E1: a constant of type `R` has no `NormedAddCommGroup R` for the engine

- What: for a constant argument `c : R` of a rule (`c • x`, `axpy c x y`) the engine applies the
  `const` rule and synthesizes its `[NormedAddCommGroup Y]` at `Y := R`; at a generic real scalar
  this instance exists only through `rclikeOfOps R`, which is inlined in the statements and not a
  local instance, so the synthesis fails ("premise hf on c: failed to synthesize
  NormedAddCommGroup R"). Tensor-typed constants are fine (`Tensor.instNormedAddCommGroup` is
  global).
- Where hit: `NumLeanAD/Rules/NumLean/TensorOps.lean`: `•` and `axpy` with a constant scalar.
  Also a `Fin.foldl` with a scalar state over a tensor variable at a generic `R`
  (`fun x : R^[3] => Fin.foldl 3 (fun acc i => acc + …) 0`): "premise hf (∀ i, …) … failed to
  synthesize NormedAddCommGroup (R^[3] × R)" (`Tests/NumLeanADNumLeanTests/IteRuleTest.lean`, pinned).
- Workaround: rules with the scalar as a plain (non-function) argument:
  `HSMul.hSMul.arg_a1.*_tensor_rule` (priority 1100, one function argument, tried first) and
  `Axpy.axpy.arg_a1a2.*`.
- Proposed: read the instances of a constant slot off the rule's premise prefix (as
  `selectCopies` does for matching) instead of synthesizing them, or let `assuming` register
  `rclikeOfOps R` as a local instance for the engines.

## E2: `Prop` arguments in the body

- What: the output of a rule whose body carries a `Prop` argument (`Tensor.reshape x shape
  (h : nI = nJ)`) may not mention that argument: the matcher treats it as a side condition and
  never reads it, so an output `dy.reindex h.symm` is emitted with a dummy
  (`(kernel) unknown constant '_inhabitedExprDummy'`), with or without a discharger.
- Where hit: `NumLeanAD/Rules/NumLean/TensorOps.lean`: `reshape`/`reindex` (rules for the same
  cardinality variable, output proof `rfl`); `TensorOpsRuleTest` has no reshape pin,
  `TensorOpsTest` pins the extracted program.
- Proposed: reading a `Prop` argument of the body as a variable of the pattern when the output
  mentions it.

## E3: the generic `•` rule at a real scalar leaves `conj` and `inner`

- What: `HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule`'s pullback is `conj y • dy` and `⟪z, dy⟫`
  (`starRingEnd R`, `inner R` of the lawful instances), which `assuming` cannot normalize to the
  Ops tier ("the instance subterm `Field.toSemifield.toNonAssocSemiring` could not be
  normalized"); composed with `dot` the proof term was also rejected by the kernel (a
  `DenselyNormedField` field of `rclikeOfRCOps R` stated with `toReal (rnorm a)` against `‖a‖`).
- Where hit: `NumLeanAD/Rules/NumLean/TensorOps.lean`.
- Workaround: Tensor rules for `•` at priority 1100
  (`HSMul.hSMul.arg_a0a1.*_tensor_rule`) with the pullback `(c • dy, x.dot dy)` (`conj c = c`,
  `conj ⟪dy, x⟫ = x.dot dy`). `+`, `-`, unary `-` need none: the generic rules' outputs are `dy`,
  `dy`, `-dy`, Ops-tier after `assuming`.

## E4: the rule compiler sees no `IndexType` instance of a product index type

- What: a rule over `Tensor R (I × J)` and `Tensor R (J × L)` (the `matMul` rules) compiles to
  kind `other`: the `IndexType I nI` instances occur only inside `IndexType.instProd`, an instance
  argument of `Tensor`, which the matcher holes (`Rule.lean`, `compileHead`: "unseen variables").
  `Tensor R J` and `Tensor R I` in the `matVecMul` rules carry their instances bare, so those
  rules are generic.
- Where hit: `NumLeanAD/Rules/NumLean/MatMul.lean`: the rules are stated over `R^[n, m]`,
  `R^[m, k]` (`Fin` shapes, no instance variables).
- Proposed: let `holeify` read bare variables inside an instance argument whose head is an
  instance (`instProd I J nI nJ inst_I inst_J`), as `selectCopies` does for a premise's instance
  copies; or match product index instances structurally.

## E6: a `simple` rule with a scalar slot at `rclikeOfOps R` under `assuming`

- What: the key of a `simple` rule `fun c : R => body` copies the normed instances of its slot
  `c : R` from the rule's prefix (`selectCopies`, to expose `LawfulROps R`); stated with
  `letI := rclikeOfOps R` that copy is `rclikeOfOps R` and its derived instances, which match only
  a target whose instances are that value. In a file that imports NumLean, `assuming bs in t
  rewrite_by cs` used to parse as `assuming bs in (t rewrite_by cs)` through NumLean's trailing
  `term rewrite_by convSeq` (precedence 1): `t` was then elaborated and rewritten under the
  `letI`'s let-bound variable `inst : RCLike R := rclikeOfOps R` as its instance, the engine's
  target keys carried `inst` (`data_synth.debugMatch`: `Key.slot x (HasRevFDeriv R) (Key.inst
  inst …)`) and no `simple` rule at the scalar matched (`Tensor.replicate c`, `ROps.exp x`, `sin`,
  `cos`, `tanh`); `fn` rules hole their instance entries and were unaffected.
- Where hit: `NumLeanAD/Rules/NumLean/Replicate.lean`, `Tests/NumLeanADNumLeanTests/TrigTest.lean`,
  `RealFunRuleTest.lean`.
- Fix: `assuming` parses its term at precedence 2 (`NumLeanAD/Meta/Tactic/Assuming.lean`), so its own
  `rewrite_by` always applies, on the term with the let-bound values inlined; the rules of
  `Rules/TensorOps.lean` and `Rules/Replicate.lean` are stated with `letI := rclikeOfOps R` like
  every other rule file, and `TrigTest`, `RealFunTest`, `ReplicateTest` extract the scalar-domain
  pullbacks (`fun x : R => ROps.sin x`, `fun c : R => Tensor.replicate c`) with `assuming`.

## E5: `RealModelOps R Rs` is invisible to the rule compiler

- What: a rule stated over `[RealModelOps R Rs]` mentions the instance only through its
  projections (`RealModelOps.toROps R Rs inst`, `…toArrayType`, …), which the engine's pattern
  compiler holes (`Rule.lean`, `compileHead`: a non-variable instance argument is a hole), so the
  variable `inst` is never determined by a match and the rule compiles to kind `other`.
- Where hit: `NumLeanAD/Rules/NumLean/Dot.lean`, the `dot` rules stated over
  `[RealModelOps R Rs]`.
- Workaround: the rules are stated over the component classes of `Lawful.lean`'s section
  (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]`), which occur bare; a use site with
  `[RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]` instantiates them by projection.
- Proposed: nothing in NumLean; the engine could learn to read a bundled instance off a
  projection (`C.toParent R Rs inst` with `inst` bare), or rules keep the component form.

## E7: `dite` rules with the function slots under the proof binder

- What: `dite.arg_te.<Relation>_rule` in `NumLeanAD/Rules/NumLean/Ite.lean`
  (`fun x => if h : c then f h x else g h x` with premises `∀ h, HasRevFDeriv K (f h) (f' h)`,
  output `(if h : c then (f' h x).1 else (g' h x).1, fun dy => if h : c then (f' h x).2 dy else …)`)
  has its function slots `f h x` under the binder `h` of the `dite`, where the premise's function
  is `f h` (the binders first, `f : c → X → Y`) and not `fun x => f x h` as in `Fin.foldl`'s
  `∀ i, R K (fun x => f x i) (f' i)`.
- Where hit: `ode`'s `if h : i.val = 0 then x[i] else x[i] * y[⟨i.val - 1, by omega⟩]`.
- Fix: the rule compiler accepts a premise `∀ is, S (F is) (F' is)` as a binders-first slot
  (`Rule.slotFirst`, `premFn?`; the slot variable `aᵢ : ∀ is, Y` stands for `fun is => F is x`),
  the engine's template takes the slot's family `F : ∀ is, X → Y` as `f` (`Fwd.lean`, `nodePieces`)
  and visits the branch in a scope with `h` as a parameter (`binderSlot`), so the output keeps the
  `dite` and passes `h` to the branch's pullback (`IteRuleTest`: the scalar `dite` in the three
  relations and `Tensor.ofFn fun i => if h : i.val = 0 then x[i] else x[⟨i.val - 1, by omega⟩]`).
  The full `ode` right-hand side stops at E1 (the constant `y[…] : R`).

## E8: an intermediate structure type over a fresh scalar needs `RCLike R` as a local instance

- What: for `structure Particle (X : Type) where (pos vel : X)` with
  `derive_ad_structure Particle (scalar := R)`, `NormedAddCommGroup (Particle X)` takes the
  scalar `R` as an argument that the type does not determine (the inner product is `X`'s over
  `R`). Typeclass synthesis finds it only through a local `RCLike R` instance (tried first). A
  goal stated with `letI := rclikeOfOps R` inlines the instance, so when `let_rule` introduces
  `Particle (R^[3])` as an intermediate type the engine's synthesis fails
  ("data_synth: failed to synthesize NormedAddCommGroup (Particle (R^[3]))"); under `assuming`
  the let-bound assumption is a local instance and the same program is extracted.
- Where hit: `Tests/NumLeanADNumLeanTests/ParticleTest.lean` (the error is pinned; `pullbackParticleMk`
  is the `assuming` form).
- Proposed: the same as E1 (`rclikeOfOps R` as a local instance for the engines); or an `R`-free
  `NormedAddCommGroup (Particle X)` (the `L₂` norm of the fields' norms, `WithLp 2`), with
  `AdjointSpace R` and `InnerProductSpace R` the only `R`-dependent instances
  (`ai/notes/derive_ad_structure.md`, limits).

## E9: a side condition under the engine's own binders reaches no discharger

- What: the division rules (`HDiv.hDiv.arg_a0a1.*`, hypothesis `hg' : ∀ x, g x ≠ 0`) and the
  `log`/`sqrt` rules (`hx : ∀ x, f x ≠ 0`) have a side condition over a slot's function, which the
  template construction discharged once on placeholders: the discharger saw the engine's skeleton
  variables (`∀ (x : R^[n] × R^[n]), @#15 #1 x ≠ 0`) and could prove nothing.
- Where hit: `Benchmarks/NumLeanADGradBench/Ode.lean`, `rk4Step`'s `h * k1[i] / 2` under
  `autodiff rk4Step in x y` (`data_synth (disch := intros; first | assumption | norm_num)`);
  `Tests/NumLeanADNumLeanTests/AutodiffTest.lean`, `half x = x / 2`. Also `log` and `sqrt` of a non-constant
  (`RealFunRuleTest.lean`), where no discharger can prove `x * x ≠ 0`.
- Fix: a side condition is a placeholder input of the rule's node template (`InstTmpl.sides`,
  `Fwd.lean`); each node discharges it on its own inputs (`applyInst`, `dischargeSide`) with the
  slots' functions unfolded to the source (`unfoldDecls`: the let-bound `F`s of `decls` replaced
  by their values and beta-reduced, so the goal is `∀ x, (fun x => 2) x ≠ 0` over the engine's
  variable, the scope's parameters and the caller's context; the kernel identifies the two forms by
  zeta and beta), the proofs cached by statement (`State.sideCache`). The discharger runs in the
  engine's `SymM` (`Discharge.lean`, `Discharger := Expr → SymM (Option Expr)`): a hypothesis of
  the context, then `Sym.simp` with the `@[data_synth_disch]` set (`a = 0` is `False` for a
  `NeZero a`, powers, inverses and products reduce to their factors, the `∀`/`¬` collapse), then
  the user's `(disch := tac)`; no `norm_num`. `autodiff half in x` is proved with the default
  discharger (`AutodiffTest.lean`, pinned; `ElabTest.lean` pins `x / 2`, `x * x / 2 ^ 2`,
  `x / (2 * 3)⁻¹`, a hypothesis `hc : c ≠ 0` and the failure); `rk4Step`'s `h * k1[i] / 2` is
  differentiated (its theorem meets E12). On the way: a bare variable of the caller's context (`h`) read in
  two `let` levels was a `const` leaf of the first, registered as an atom by its term, which the
  second level took for a dependency on `x` (`isConst`, `dependsX`: only the engine's own
  variables are atoms, `isEngineVar`).
  zeta and beta), the proofs cached by statement (`State.sideCache`). `autodiff ratio in x
  (disch := scalar_ne_zero)` on `x / (exp x + 1)` is proved through the discharger
  (`AutodiffTest.lean`, pinned); a division by a constant no longer raises the condition
  (`Rules/DivConst.lean`).

## E10: a `let` telescope whose body is a `Tensor.ofFn` reading the `let` variable

- What: `fun x => let k := g x; Tensor.ofFn fun i => … k[i] …` failed in reverse mode with
  "data_synth: the cotangent of a let level is not a pair" (`Rev.lean`, `forceLevel`): the
  pullback of the `ofFn` rule (`Rules/OfFn.lean`, the `pi_rule` shape) is a `Fin.foldl` over the
  entries that accumulates into the context's cotangent, and at a `let` level the engine expected
  that cotangent as a syntactic pair `(dy, dc)` to split between the level and the context. The
  same for a `∑` body (`fun x : ℝ × ℝ => let k := x.1 * x.2; ∑ i, x.1 * k`).
- Where hit: `Benchmarks/NumLeanADGradBench/Ode.lean`, `rk4Step` under `autodiff rk4Step in x y`: the stages
  `let k2 := odeFun x (Tensor.ofFn fun i => y[i] + h / 2 * k1[i])`, kept as `let`s on purpose
  (`simp -zeta only [rk4Step]` is the default unfolding of `autodiff`, so that the engine's
  `let_rule` shares the stages).
- Fix: `forceLevel` takes a cotangent that is not a pair by its projections `Prod.fst`/`Prod.snd`
  of the product type of the level's let (`emitValue`: a computation is bound, `let dy := dx.1;
  let dc := dx.2`, a tuple reduces); the kernel identifies the projections with the pair by one
  projection reduction. Pinned in `Tests/NumLeanADNumLeanTests/OfFnRuleTest.lean` (the let level lifted:
  `RCLike R` as a local instance in the tactic block, E8); `rk4Step`'s entrywise stages are
  differentiated (their theorem meets E12).
  Also `Benchmarks/NumLeanADGradBench/Gmm.lean`, `objective`: `let qdiag := ⊞ ij => exp q[ij]; …; let slse :=
  forAllInAcc … (fun acc i h => acc + pointTerm … (qdiag, l) …); …` fails the same way (the
  `forAllInAcc` rules' pullback is a fold into the context's cotangent, like `ofFn`'s): a `let`
  level whose continuation holds a loop reading the variable, even through further `let`s
  (`let a := ⊞ i => exp p[i]; let z := forAllInAcc … (fun acc i h => acc + sqnorm a); z - sqnorm
  p` fails; `let s := forAllInAcc …; s * s` and `let a := ⊞ i => …; sqnorm a` work).
- Workaround: the stages are tensor sums and scalings, `let k2 := odeFun x (y + (h / 2) • k1)`,
  and the step `y + (h / 6) • (k1 + 2 • k2 + 2 • k3 + k4)`: kernels (`+`, `•`) instead of entrywise
  loops, which is also what the working rules prefer.
  In `gmm`, every `let` value and every loop is an `autodiff` primitive (`expEntries`, `rowSums`,
  `sumPoints`, `logWishartPrior`): the rules' pullbacks are opaque calls, so the `let` levels see
  pairs.
- Proposed: in `forceLevel`, accept a cotangent value that is not a syntactic pair by projecting
  it (`.1`, `.2` of the fold's result) instead of requiring `Value.pair`.

## E11: a closed proof argument of a rule's body is matched syntactically

- What: the `getElem` rules are `fun x => x[i]` with the bound proof `True.intro` of `GetElem`'s
  validity; the pattern kept a closed proof as a constant, so `xs[i]` whose proof is another
  term did not match ("the body does not match"). `simp only [primal]` on `(primal x s)[i]`
  rewrites under `getElem` with a congruence and transports the proof, `(primal x s)[i]` becomes
  `(Fin.foldl …)[i]` with a cast proof, and the simple rule was refused; `dsimp only` (a
  definitional rewrite, no congruence) kept `True.intro`.
- Where hit: `Benchmarks/NumLeanADGradBench/Ode.lean`, `gradient`: `revFDeriv R (fun x => (primal x s)[last])`
  unfolded by `simp only [primal]`.
- Fix: every proof argument of a pattern is a hole (`Rule.lean`, `holeify`: closed ones too; proof
  irrelevance makes the match sound, the kernel identifies the proofs by their types), and the
  engine lets a proof argument of the body (`Rule.proofArgs`, read at compilation) depend on its
  variable (`Fwd.lean`, `tryRule`: the proof side's equations are under `x`). Pinned in
  `Tests/NumLeanADNumLeanTests/GetElemRuleTest.lean` (`simp only [plus]` on `(plus x)[i]`); `Ode.lean`
  keeps `dsimp only [primal]` so that `h := 2 / s` stays inlined in the step.

- Workaround: unfold with `dsimp only [primal]` (a definitional rewrite, no congruence, the proof
  stays `True.intro`); `zeta` is then on, which inlines the constant `h := 2 / s` into the step.
- Proposed: treat proof arguments of a pattern (`Prop`-typed, closed or not) as holes, as the
  instance arguments are; proof irrelevance makes the match sound.

## E12: the packed slot takes the accumulator first; `ForAllIn'.forAllIn'`'s body takes it last

- What: a fold rule's packed premise `∀ is, R K (fun xa : X × A => f xa.1 xa.2 is) (f' is)`
  (`Rule.slotPacked`, `premFn?`) is matched against a body argument `fun acc is => f x acc is`:
  `compileHead` strips the lambdas of the argument and requires `F x b₁ … bₖ` with the lambda's
  binders in order, so the accumulator must be the first binder. NumLean's `for_all_fast`
  elaborates to `ForAllIn'.forAllIn' xs init (fun i h acc => …)` (`Interfaces/Fold/ForAllIn.lean`:
  `f : (a : α) → a ∈ xs → β → β`), the accumulator last; a rule stated on it with the body
  `fun i h acc => f x acc i h` compiles to `other` ("the argument … is not `F x is`") and is never
  selected.
- Where hit: `NumLeanAD/Rules/NumLean/ForAllIn.lean`.
- Workaround: `forAllInAcc xs init (fun acc i h => …) := forAllIn' xs init (fun i h acc => …)`,
  the rules stated on it, and `@[for_all_simp] forAllIn'_eq_forAllInAcc` (`rfl`) applied with the
  `do` block's `Id` wrappers before the engine (`simp only [for_all_simp]` in the `rewrite_by`).
  The compiled code is the same loop (`@[inline]`); the instance of the state is a hole of the
  pattern, so the rules cover the `instForAllIn'RcoNative` states (one `mut` variable); a
  two-variable loop (`MProd`, NumLean's arity loop `instForAllIn'RcoNativeMProd2`) is rewritten to
  `forAllInAcc` by `forAllIn'_mprod2_eq_forAllInAcc` (`Rules/MProd.lean`, through
  `forAllInRcoNativeMProd2Loop_eq_foldRcoNativeLoop`), so the derivative program runs the base loop
  on the `MProd` state; three to six variables would need the same lemma per arity.
- Fix: `premFn?`/`compileHead` accept a packed premise whose body argument is
  `fun is acc => f x acc is` (the accumulator's position among the lambda's binders recorded in
  the slot), or a permutation of the slot's binders in general.

## E13: the proofs of a primitive's rules unfold the nested primitives' programs

- What: `autodiff foo in x y` on a `foo` whose body calls other primitives (`bar.revDeriv` in the
  program through `bar`'s rule) spends its time in the uncurried theorem's `rfl` (the program
  against the engine's output) and in the two reverse rules' `exact fn_rule_of_uncurried₂ …`, and
  that time doubles with every level of nesting: in `Benchmarks/NumLeanADGradBench/Lstm.lean` (profiled with
  `set_option profiler true`) the `exact`s took 0.2 s at the leaves, 2.7 s at level 3, 4.7 s at
  level 4, 9 s at level 5, 36 s at level 6, 71 s at level 7, and the `rfl` of level 8 hit a
  4 000 000-heartbeat limit (`(deterministic) timeout at whnf`). The defeq checks unfold the
  nested `revDeriv` definitions (`whnf` of `(bar.revDeriv …).1` is `bar.revDeriv`'s body, which
  holds `baz.revDeriv` calls, …), level by level, where comparing the calls by their arguments
  would do.
- Where hit: `Benchmarks/NumLeanADGradBench/Lstm.lean`: the chain `sigmoid`, `cellStep`, `layerStep`,
  `layerBody`, `runLayers`, `predict`, `stepBody`, `runSteps` (eight levels, never finished).
- Workaround (then): `attribute [irreducible] bar.revDeriv bar.fwdDeriv` right after
  `autodiff bar …`, before the primitives that call `bar` are declared: the proofs then compare the
  calls by their arguments (the whole `Lstm.lean` builds in 10 s, `stepBody`'s tactics in 0.2 s).
  `Lstm.lean` also keeps its chain three deep (`cellStep`, `layerBody`,
  `stepBody`; `lstm_model`, `lstm_predict` and the layer loop are unfolded into them, the step loop
  is the objective's own) and generates the reverse rules only (`(rules := rev)`).
- Fixed: `autodiff` marks `foo.revDeriv`/`foo.fwdDeriv` irreducible itself right after their
  rules are registered (`(reducible := true)` opts out), and the evals' attribute lines are gone.
- Same cause, `autodiff`'s uncurried theorem on an entrywise `rk4Step`: - What: with the stages as `ofFn`s (`let k2 := odeFun x (Tensor.ofFn fun i => y[i] + h * k1[i] / 2)`,   four stages, the step `Tensor.ofFn fun i => y[i] + h * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) / 6`)   the programs are synthesized (E9, E10), but the last step of the uncurried theorem's proof,   `simp -zeta only [rk4Step.revDeriv, ops_simp]; try rfl` (the program against the engine's output,   `rfl` closing the instance normalization of `assuming`), exceeds the heartbeat budget (200000,   and 4000000): `isDefEq` zeta-expands the two let telescopes, whose fold bodies hold the stages'   bindings. Three stages pass with `rfl` at 5.8 s; four time out, with or without the divisions. - Where hit: `Benchmarks/NumLeanADGradBench/Ode.lean`, `rk4Step` written entrywise as GradBench's reference. - Workaround: the stages as tensor sums and scalings (`y + (h / 2) • k1`), whose programs are   small (the form in the tree). - Proposed: close the program against the engine's output without `rfl` on the telescopes:   normalize the instances of the engine's output as `assuming` does and compare syntactically, or   state the uncurried theorem on the engine's output and prove the program equal to it binding by   binding.

## E14: a side condition that holds only on the data (or in a branch) cannot be discharged

- What: the division, `log` and `sqrt` rules carry `∀ x, g x ≠ 0` over the whole domain, and a
  side condition the discharger does not prove stays `sorry` (`revFDeriv_simproc` runs `Simp`'s
  discharger; `autodiff` refuses the `sorry`). `scalar_ne_zero` (`Rules/Positivity.lean`) covers
  the conditions that hold everywhere by positivity (`1 + exp (−x)`, `sumExp y + 2`), and the
  constant rule (`Rules/DivConst.lean`) the constant divisors; a divisor that is nonzero only on
  the data (`ba`'s depth `Xcam[2]`, `ht`'s `aa[i] / norm`) or only inside a branch (`ba`'s
  `1 / theta`, `sqrt sqtheta` under `if 0 < sqtheta`; `ht`'s `n = aa / norm` under
  `if norm < 0.0001 then I else …`) has no honest universal statement, and the branch itself
  is on a value, which the `ite` rule (`Rules/Ite.lean`, condition independent of `x`) does not
  take; selecting the branch on the data first (`kmeans`'s `argmin`) does not help, since the
  divisions remain.
- Where hit: `Benchmarks/NumLeanADGradBench/Ba.lean` (`rodriguesRotatePoint`, `project`),
  `Benchmarks/NumLeanADGradBench/Ht.lean` (`angleAxisToRotationMatrix`).
- Status: the hypotheses form. `autodiff foo in x (assuming := (h : ∀ v : R^[3], v[2] ≠ 0))` puts
  `h` in the `assuming` block of the programs as well as in the theorems (`Autodiff.lean`,
  `Context.addProgram`); the engine's assumption stage discharges a side condition that is `h`
  itself, `(disch := intros; first | exact Scalar.ne_zero_of_pos (h _) | exact
  Scalar.sqrt_ne_zero_of_pos (h _))` (`Rules/Domain.lean`) one that follows from a positivity
  hypothesis whatever the engine's variable (`∀ x : R^[3] × R^[3], ROps.sqrt (x.1.dot x.1) ≠ 0`),
  and the value branch is selected by the `conv` (`simp -zeta only [foo, h, ite_true]` under
  `h : ∀ rot, 0 < rot.dot rot`), so the program is the smooth branch. The hypotheses of a nested
  primitive's rule are closed side conditions at the caller, found by assumption. The theorems are
  conditionals whose hypotheses are false as universal statements; the tool asserts them on its
  data before serving the Jacobian (`Ba.domainCheck`, `Ht.domainCheck`, thrown in `prepare`). The
  domain form is designed in `ai/notes/domain_restricted_ad.md`, not implemented. Also met: a 1-D
  literal index `x[2]` elaborates through a `GetElem` instance with a `ℕ` index (G7), which no rule
  matches (`the body does not match` on `p[2]`): the primals write `x[(2 : Fin 3)]`.
- Proposed: a relation restricted to a domain (`HasRevFDerivOn K s f f'`, or the side conditions
  as hypotheses of the extracted program's specification, `∀ x ∈ s`), with the `ite` rule on a
  value condition `c x` holding on each branch's domain; or, as the AD tools GradBench compares,
  a documented "branch taken" mode in which the simproc discharges `g x ≠ 0` from a hypothesis
  of the `assuming` block (`(hz : ∀ x, g x ≠ 0)`) that the tool checks on its data at run time.
## E15: the `ofFn` pullback re-evaluates the component's forward pass

- What: the closure form of `Tensor.ofFn.arg_f.*_rule` (pi shape) applies `f' i x` inside the
  pullback's fold at every component, so a component whose body has a forward pass of its own
  (`gmm`'s `qTimesX` with its inner loop, `sqnorm`) is recomputed in the backward pass.
- Where hit: `gmm` (`ai/notes/tape_reverse_mode.md`: the tape form, which stores the components'
  forward values, is 2–5× faster for this reason alone).
- Proposed: the rule's output stores the components' `(y, df')` pairs (a tape over the index) and the
  pullback reads them; in tape form this is the `ofFn` tape rule.
- Fixed: the four reverse rules bind `ydf : Vector (R × (R → X → X)) n := Vector.ofFn fun i =>
  let' (y, df') := f' i x; (y, fun dyi dx => df' dyi dx)` once (a `Vector`, since a closure has no
  flat representation; the emitter binds a data `let` once where a `let` of a function is replayed
  at every use), the value tensor reads `ydf[i].1` and the fold reads `ydf[i].2`, so every
  component's forward pass runs once in total. Smoke timing only (loaded machine, one core,
  `gradbench-time`, 20 reps): `gmm` d10 jacobian 270 → 190 µs, d2 26 → 28 µs (the stored pairs
  cost more than recomputing a two-entry body); the rest of the gap to the tape form is the
  cotangent tuples each component's pullback allocates and adds (item 4 of
  `tape_reverse_mode.md`, E17).

- Then reversed as the default (quiet numbers in `Benchmarks/GRADBENCH.md`): the stored form allocates a closure per entry, which
  beats recomputing only for an expensive forward pass. Stored everywhere cost `ode` 5.8×, `lstm` 2.7×, `det` 1.9×, `kmeans` 1.7×,
  `ba` 1.5×. The recompute rules are the default again, the stored ones are `*_stored_rule`, opt-in per file; `gmm` opts in. The choice
  is manual; the tape form's `ofFn` rule would remove it.

## E16: a loop result used through several projections is pulled back through the loop once per projection

- What: when a fold's result `a` is consumed as `a.1` and `a.2`, the restriction path
  (`restrict_fst`/`restrict_snd`) pulls back through the whole loop twice instead of summing the two
  cotangents of `a` first.
- Where hit: `lstm` (`Lstm.jacobian`: two passes through the layer loop per step, 20–30% of its time).
- Fixed: `synthRev` let-binds every value that depends on the variables and is used more than once
  before building the let telescope (`Rev.shareLets`: the `let` level then sums the cotangents and
  pulls back once; a term inside a proof or under a binder it reads is left alone), so the zeta-reduced
  `stepBody` runs its layer loop backward once per step (`lstm` jacobian 1.6× in a smoke run).

## E17: cotangents are built from zero and added instead of accumulated in place

- What: a `simple` rule applied through `comp` (e.g. `sqDist`'s pullback) allocates a full zero
  tensor, writes into it and adds it to the accumulator, once per application.
- Where hit: kmeans (`R^[k+1, d]` per point), gmm, lstm: the dominant run-time cost in both the
  closure and the tape form (`ai/notes/tape_reverse_mode.md`).
- Fixed for one named argument: `autodiff` also generates `foo.revDerivUpdate` (the program of
  `revFDerivUpdate`, whose pullback accumulates into the argument's cotangent in place) and the
  `simple` rule `foo.arg_x.HasRevFDerivUpdate_simple_rule` at priority 1100, which the engine applies
  at its variable or at a projection chain of it (`restrict_fst`/`restrict_snd`), so a loop over
  `sqDist points C i j` updates the centroids' cotangent in place (`KMeans.gradient`: no zero
  `R^[k+1, d]` per point). Left: several named arguments on projection chains (`pointTerm am ql`,
  `stepBody P s`) keep the `fn` rule, whose pullback still builds the arguments' cotangents and adds
  them; the routing needs the Update program over the arguments' tuple applied at the chains'
  components (the lift's `p₁`/`q` of `Rev.liftCont`).

## E18: a side condition on a `let`-bound value is stated over the `let` variable

- What: a divisor (or the argument of `sqrt`/`log`) that is a `let` variable of the primal gives a
  side condition over that variable as an opaque component of the engine's variable: `let theta :=
  ROps.sqrt (v.dot v); let thetaInv := 1 / theta` raises `∀ x : R × R^[3], x.1 ≠ 0`, and
  `let Xcam := …; Xcam[i] / Xcam[2]` raises `∀ x : R^[3], x[2] ≠ 0`. `unfoldDecls` (`Fwd.lean`)
  replaces the engine's declared functions, not the source's `let` values, so no hypothesis on the
  primitive's arguments (`∀ rot, 0 < rot.dot rot`) can discharge the first, and the second can only
  be matched by a hypothesis quantifying over every vector.
- Where hit: `Benchmarks/NumLeanADGradBench/Ba.lean` (`rodriguesRotatePoint`'s `1 / theta`, `project`'s depth),
  `Benchmarks/NumLeanADGradBench/Ht.lean` (`angleAxisToRotationMatrix`'s `aa[i] / norm`).
- Workaround: the divisor is written on the source expression (`1 / ROps.sqrt (rot.dot rot)` next
  to `let theta := ROps.sqrt (rot.dot rot)`), so the condition names `rot`; the engine does not
  share the `let`'s node with the inline one (two `dot`s and two `sqrt`s in
  `rodriguesRotatePoint.revDeriv`), a scalar cost per call. The depth is its own primitive
  (`projectiveToEuclidean`) with the hypothesis on its argument.
- Proposed: `unfoldDecls` substitutes the source `let` values too (the condition then reads `∀ x,
  ROps.sqrt (x.1.dot x.1) ≠ 0` over the primitive's variable, and the engine's sharing keeps one
  `sqrt`), or the domain form of `ai/notes/domain_restricted_ad.md`, where the condition is a
  pointwise fact at the value and needs no unfolding.

## E19: forward mode of a `sum` inside an `ofFn` whose body is a product fails

- What: `autodiff tr in abs (rules := fwd)` on `Tensor.ofFn fun bij => sum 4 fun k => abs[bij.1,
  bij.2.1, k] * inv[bij.1, k, bij.2.2]` (after `sum_eq_forAllInAcc`) fails in the program with
  `unknown free variable _fvar.…`; the same body in reverse mode, a `sum` of a single read in an
  `ofFn` (`gmm`'s `rowSums`) in forward mode, and a `sum` of products outside an `ofFn` in forward
  mode all synthesize. So the forward `forAllInAcc` rule under the `ofFn` binder with a body
  reading two indexed values (one through the loop binder) loses a binder somewhere in the
  emitter.
- Where hit: `Benchmarks/NumLeanADGradBench/Ht.lean` (the first `transforms`/`bonePositions`/
  `skinnedPositions` as `sum`s in `ofFn`).
- Workaround: the contractions are matrix products (`*ᵥ`) in a `for_all_fast` loop over the bones
  (`skinStep`, `skinnedPositions`), one `nv × 4` by `4 × 3` product per bone.

## E20: a reducible abbreviation in the loop state's type defeats the `forAllInAcc` match

- What: with `abbrev nBones := 22`, a `for_all_fast` loop over `0...nBones` whose state is
  `R^[nBones, 4, 4]` fails `forAllInAcc.arg_initf.HasFwdFDeriv_rule` with `the body does not
  match` (the engine prints the loop as `forAllInAcc (0...22) …`: the matcher unfolds the
  abbreviation in the term but the state type still reads `nBones`); the same loop with a state
  `R^[nv, 3]` that does not mention the abbreviation matches, and so does the loop written with
  the literal `22` throughout.
- Where hit: `Benchmarks/NumLeanADGradBench/Ht.lean` (`absolutes`).
- Workaround: the literal `22` in the primals' types (`nBones` stays for the decoder).
- Proposed: the rule matcher compares the slot's types up to reducible unfolding (or
  `unfoldReducible` is applied to the types of the engine's variables as it is to the term).


## E21: two `ofFn` rule instances at different `let` levels share one `let` type

- What: a program with a `Tensor.ofFn` as a `let` value and another `ofFn` as the body,
  `let a := rot.dot rot; let w := ⊞ i => rot[i] * a; let tmp := w.dot pt; ⊞ i => pt[i] * tmp +
  w[i]`, fails `autodiff` in reverse mode with `invalid let declaration, term df' dyi dx has type
  R × R^[3] × R^[3] but is expected to have type R × R^[3] × R^[3] × R^[3]` (`Meta.letToHave`,
  which `simp`'s traversal of the engine's output runs on a dependent `let`). The engine's output
  (`set_option NumLeanAD.assuming.check false` with `simp -zeta (letToHave := false)` shows it)
  has the two `Vector (R × (R → X → X)) n` tapes at their own context types `X` (the outer
  `ofFn`'s `X` has one more component than the `let` value's) and the two folds at their own
  initial values, but the inner `let dx := df' dyi dx` of the *second* fold (the `let` value's,
  `HasRevFDerivUpdate_rule`) carries the type `X` of the *first* one (the body's,
  `HasRevFDeriv_rule`): one `let` type is shared across two rule instances of different `X` and
  even different rules, so the stale annotation is not the rule template (the templates are
  distinct) but a cache keyed by the shared (hash-consed) subterm `let dyi := dy[i]; let dx := df'
  dyi dx; dx`, identical in both outputs up to bound variables.
- Where hit: `Benchmarks/NumLeanADGradBench/Ba.lean`, `rodriguesRotatePoint` (`w := ⊞ i => rot[i] * thetaInv`
  under the `let`s, the body `⊞ i => pt[i] * costheta + wxp[i] * sintheta + w[i] * tmp`), after
  E15's forward-tape form of the `ofFn` rules; the tape form alone and the ba primitives alone
  built. Reproducer: the `two` program above (`autodiff two in rot pt (rules := rev)`).
- Workaround (done, 5d6021c): the folds' bodies of the four reverse rules of `Rules/OfFn.lean` end in
  `df' dyi dx`, so no `let` has the rule's `X` as its type; pins in `OfFnRuleTest` and `IteRuleTest`
  changed by this respelling only. The cache bug stays: another rule with such a `let` can hit it.
- Proposed: the engine's type (or prefix) cache of a `let` value must be keyed by the instance,
  not by the pointer of a term with loose bound variables shared between rule outputs.

## E22: `shareLets` turns a divisor written on the source expression back into a `let` variable

- What: E18's workaround writes a divisor on the source expression (`1 / ROps.sqrt (rot.dot rot)`
  next to `let theta := ROps.sqrt (rot.dot rot)`) so that the side condition names `rot`. E16's
  `shareLets` let-binds the repeated square root, so the condition is `∀ x, x.2.2.1 ≠ 0` over a
  component of the engine's variable: no hypothesis on the primitive's arguments discharges it, and
  the global relation does need it for every context value.
- Where hit: `Benchmarks/NumLeanADGradBench/Ba.lean` (`rodriguesRotatePoint`), on merging `ad/ba-ht` (no E16) with
  `ad/numlean-rules` (E16). `Ht.lean`'s same spelling is unaffected: `shareLets` is reverse mode only.
- Workaround: the divisor is its own primitive (`Ba.invNorm`), as the depth is
  (`projectiveToEuclidean`). Any reverse-mode primal repeating a side-conditioned divisor hits this.
- Proposed: the same as E18; the pointwise form of `ai/notes/domain_restricted_ad.md` removes both.

## E23: `assuming … rewrite_by` never showed its proof to the kernel (fixed on `ad/tape-folds`)

`assuming` keeps the rewritten term and drops the equation, so the proof of a synthesized program in a `def` was never checked, only those of `autodiff` theorems
and of `example`s. It now adds the equation as an auxiliary theorem (`Assuming.rewriteBy`). Two defects were behind it, neither visible in a test: the stack rule's
split pieces out of scope (`ai/notes/tape_reverse_mode.md`), and, older, `mkInstTmpl` built the prefix with `default` at a side condition that the codomain's
instance mentions, `LawfulROps R` inside `NormedSpace R (R^[n])` of a rule's codomain (`stepBody.arg_Ps`, `lstm/jacobian`), which ended in the declared type of `h`.
Such side conditions are now discharged per instance (`InstTmpl.preSides`). Every GradBench gradient passes.

## E15, closed by the tape (`ad/tape-folds`)

The stored rules (one closure per `ofFn` entry) are gone. Their only user was `gmm`, which now runs the stack rule (`Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule`):
one forward pass per entry, no closure, and the pullback reads a `TapeStack`. Choice per file (`attribute [local data_synth 1200]`) or per site (`Tensor.ofFnStacked`).

## `ht`'s jacobian at 74-97× C++: read off the structure, not profiled (`perf` is not permitted on this machine)

Quiet µs, simple variant: objective 256 against C++ 60 (4.3×), jacobian 18442 against 249 (74×). C++'s jacobian costs about 4× its objective; ours about 72×, since it is 26 calls of
`objectiveSimple.fwdDeriv`, one per column, about 710 µs each, 2.8× the objective. So most of the gap is the shape of the computation:

- each column recomputes the primal: at most about a third of the time (256 of 710), which a forward analogue of the tape would save;
- each direction `e_c` of a pose parameter touches one bone and its children, yet its tangent, mostly zeros, goes through all 22 bones and the skinning: C++'s manual Jacobian exploits this, and no rule here knows of the sparsity;
- what remains is the primal's own 4.3×.

Not attempted. A forward tape is at most 1.5×. The large gain needs sparsity in the program (a Jacobian structured by bone, as the manual C++ is), which would be writing that Jacobian by hand. For Tomas: whether that is in scope for a benchmark of the engine.


## `ht` as the test of vectorized forward mode and sparsity (Tomas, 2026-11-05)

`ht`'s Jacobian is the benchmark for both: 26 tangents through one pass, most of them zero through most of the bones. The old SciLean already has prototypes of vectorized AD, a starting point for that part; it has nothing for sparsity. Not to be patched by a hand-written Jacobian.

Tomas's shape for vectorized forward mode: `X → X^[I] → Y × Y^[I]`. Sparsity is open; he suggests `X`/`Y` in a sparse format. A first thought, untested: for `ht` the support is only known at runtime (it depends on `parents`), so make the
tangent side a type the program chooses, dense `Y^[I]` or a support plus values, with the rules stated over a small class (zero, add, scale, linear map), as `TapeStack` chooses storage by instance; a product's tangent support is the union of its operands'.
Tomas: the pattern cannot be static; something like `structure SparseVector where (indices : Vector (Fin n) m) (vals : Vector R m)`, on `Tensor` or compatible with the sparse matrix format of SciLeanFEM. The format found in the old SciLean is `SciLean/Data/SparseMatrix/Basic.lean`: `SparseMatrixUnassembled` (COO: `row`, `col`, `data`, and `add` pushes, duplicates summing, which suits tangent accumulation) and `SparseMatrixAssembled` (per column). SciLeanFEM itself is not on this machine as far as I searched.


## E24: irreducibility does not bind the kernel: nested programs evaluated in proofs (`det` factorial)

- What: `autodiff det6` to `det11`, each size calling the previous one's rule in a loop. `Det.lean` was still compiling after 10 minutes at 18.5 GB. Kernel time of `detN.arg_A.HasRevFDeriv_uncurried` and of the `assuming` equation: N = 5 0.26 s, N = 6 1.5 s, N = 7 11.5 s, about ×N per size; forward stays at 12 ms. Rule theorems are constant.
- Cause (found with a walk over the proof term, timing `Kernel.isDefEq` on each argument): the comparison `(det4.revDeriv w).1 =?= (det4.revDeriv w').1`, `w` and `w'` being quickly defeq but not identical (the raw slot `w i h (p, a)` of the fold rule against the tape's `(minor.revDerivUpdate p j).1`; the program's `.2` at the `Eq.mpr` of `ops_simp`). `Prod.fst` has `abbrev` hints, so the kernel does not compare the arguments first: it unfolds to the projection and forces `whnf (det4.revDeriv w)`, which runs the concrete-range loop and repeats this at each level (`diagnostics`: `det2.revDeriv` 5928, `det3.revDeriv` 1976, `det4.revDeriv` 494 unfoldings, `foldRcoNativeLoop` 8528). E13's `setIrreducibleAttribute` binds the elaborator only.
- Status for `det`: **solved by differentiating the recursion, not by unrolling** (Tomas, 2026-11-05). `autodiff` of a structural recursion on one natural number (`@[autodiff A] def detByMinor`) generates `foo.revDeriv.base`, `foo.revDeriv.step` (synthesized with `hn : rel R (foo m) fn'` as a local rule) and `foo.revDeriv` over `natRecOn`, a compiled recursor; the uncurried theorem is by induction on `m`. The kernel sees no concrete size. Limits: one named argument (several need the hypothesis stated as an `fn` rule), no accumulating `revDerivUpdate` for a recursion, no tape form, the other binders independent of `m`. SciLean's `natRecFun`/`hasRevFDeriv_nat_induction` was the model.
- Rejected: an `autodiff (seal := true)` option putting each program behind an `opaque` subtype with `implemented_by`. It made the unrolled form build, but it hides the mismatched comparison instead of removing it.
- Separately, the mismatched comparison in the engine's proof remains for any nested primitives (fold slot against tape; the `Eq.mpr` of `ops_simp`, not analysed). `lstm`'s nesting (E13) may gain from fixing it; not measured.

## E26: the engine reads `R^[m + 1 + 1, …]` and `R^[m + 2, …]` as different shapes

`fun A => detByMinor (m + 1) A` gets `A : R^[m + 1 + 1, m + 1 + 1]` from the recursive function's type; `minor`'s rule states `R^[m + 2, m + 2]`, and the engine reports `the body does not match` although the two are defeq. `autodiff`'s recursion normalizes these (`normalizeNatAdd`), so its users do not meet it; the engine itself still does not unify them, and the message says nothing about the shape.

## E25: `unexpected bound variable #11` synthesizing `revDerivUpdate` of a one-call primitive

`def c1 (A : R^[6, 6]) : R := det5 (minor A (0 : Fin 6))`, `autodiff c1 in A (rules := rev) (conv := …)`: the program `c1.revDeriv` and its theorem pass, `c1.revDerivUpdate` fails with `unexpected bound variable #11`. Seen in passing while bisecting E24 (unsealed `det5`), not reduced or investigated. `c2 := sign 0 * det5 (minor A 0)` passes.

## E27: a branch on a value has no rule, and the rule compiler cannot state one

`if a x < b x then f x else g x` under the variable: the rule compiler needs a premise for every `x`-dependent argument of a head (`compileHead: no premise for the argument a x < b x`), and a data instance such as `DecidableLT T` must be determined by a match. So a frozen-branch rule (side condition: the condition is constant) cannot be stated without engine work. The existing `ite` output would also evaluate both branches, fatal for a recursion with fuel.

What the benchmarks do instead, without any rule or `sorry`: **take the discrete decision on the primal, then differentiate the smooth function with it fixed**. `kmeans`: the assignment (`argmin`), then `assignedCost`. `particle`: the number of Euler steps (`crossing`), then `eulerR`/`eulerF`, a recursion on that number. `saddle` has not got this: its solver's accept/reject decisions and step sizes are many, so its outer derivative is the envelope theorem (`outerGrad`), stated as such.

## E28: status of the gaps the primals cited (probed 2026-11-05)

Probed with `@[autodiff]` on small functions. **Gone:** a `let` under a loop's or `ofFn`'s binder, a `let` before a loop or `ofFn` reading the variable in reverse mode (E10), a `sum` inside an `ofFn` (E19), two mutable loop variables. **Still real:**
- E10 in forward mode, a `let` before a loop reading the variable: `let y := x.dot x; sum n fun i => y * x[i]`, `fwdFDeriv` finds no rule (`ofFn` in that place works).
- E18 for a data hypothesis: `ba`'s `hrot` cannot state a fact about a `let` variable, so `invNorm` stays a primitive. A blunt `∀ r : R, 0 < r` (`particle`) does discharge it.
- An abbreviation in a tensor-state loop (`ht`): `0...nBones` is seen as `0...22` while the state's type keeps `nBones`, so `forAllInAcc`'s rule does not match. A scalar state is fine. `ht` writes the literal `22`. An engine defect, cheap to fix in the matcher.
- E17 for several named arguments: only a one-argument primitive accumulates in place, so the primitives a loop calls at its packed variable take one tuple (`lstm`'s `stepBody`, `gmm`'s `compTerm`, `pointTerm`, `sumPoints`). An engine limit, the main remaining distortion of the primals. The packing elsewhere (`cellStep`, `hiddenStep`, `qTimesX`) cost nothing to remove (within noise).

## E29: (withdrawn) the loop tape stores reads of loop-invariant inputs

Diagnosed from the investigation of 2026-11-06, checked the same day: wrong. `gmm`'s
`qTimesX.Tape` is `Unit`, its pullback reads `l[…]` and `xc[i]` from its parameters (the split
already reads projection chains of the step's input from `xp`, `splitChild`), and a getElem rule
for reads of outer variables changed no program of the benchmarks (tried, reverted). The 1.75× of
the hand-written tape (`tapebench`) comes from E17: `qTimesX.revDerivPullback` starts from a zero
`(R^[k, d] × R^[k, triSize d] × R^[d])` (`Fin.foldl d … 0`) on each of its 60 calls, and
`compTerm` adds the three to its own cotangent (`dx' + da`, `dy' + db`); the hand version
accumulates into the caller's.

## E30: products with a zero tangent (fixed)

`A *ᵥ 0 + dA *ᵥ B` in forward mode for a constant operand. Fixed by the zero laws as
`@[data_synth_simp]` (G30), and NumLean's `LawfulAddMonoidOps.zero_add`/`add_zero` (Mathlib's do
not match a zero from a NumLean-tier lemma under instance transparency); pins updated (`0 + dy₁`,
`x.dot 0 + …` gone).

## E31: `i.rev.rev` in reversed loops (fixed)

The tape rule of `for_all_fast` reads the stack at `(finOfMem k h).rev` and the body's index is
substituted into `x[i.rev]`, giving `.rev.rev`. The emit pass never sees it (the rule assembles the
loop body); `Fin.rev_rev` is `ops_simp`, applied by `autodiff`'s tidy.

## E32: the programs are not inlined for the compiler (fixed)

`foo.revDeriv` returned `(value, pullback)` from an out-of-line call: the caller computed the unused
value and allocated the closure, with boxed captured doubles. The programs are now `@[inline]`
(`addDefinition`; not `foo.Tape`); in `lse`'s gradient at `Float64` the dead `logSumExp` and the
closure are gone. Left: a single-variable gradient still seeds `revDerivUpdate` with a zero tensor
and scales by the seed `1` at run time (the program is irreducible to `simp`, and the compiler does
not fold `1 * x` on floats).

## E33: equal values in a pullback are not shared

`llsq`'s backward step: `let dy₁ := t.2 * dy; let dy₂ := t.2 * dy; dy₁ + dy₂` (the two uses of
the square's operand). `shareLets` (E16) shares values of the forward pass, not cotangent terms
built twice.

## E34: loop state that does not depend on the variable is differentiated and taped

`llsq` with the powers accumulated (`acc := acc + x[j] * p; p := p * t`, the reference's form,
two independent chains): the primal goes from 8.5 to 5.4 µs (C++ 4.5), but the gradient from 27.7
to 162 µs. `p` does not depend on `x`, yet the engine builds its cotangent chain (`dz`) and stores
a per-step tape `(p, x_j)` of length `m` in every outer step (two `R^[m]` allocations per point,
the outer tape holding them); Horner's step tapes nothing. Needed: activity analysis of the loop
state (a component independent of the variable is a constant of the derivative), and for such a
cheap inactive component, recomputation in the backward loop instead of a tape. Until then `llsq`
keeps Horner's scheme and its 1.9× primal gap (2026-11-06, reverted).

## E35: a projection of a zero pair stayed a binding (fixed)

`(dx, 0)` in the fold rules, replayed at a tuple state `A × B`: the tape's `dxa.2.1` was emitted as `let dx' := 0.1` in the fold's lambda, where the tier is off, and `ops_simp` could not
see the zero behind the `let`, so a tensor passed through the state cost a zero and a full add per step: `m` steps of O(1) primal, O(m·n) gradient (problem (1) of Smeding and Vákár, *Efficient CHAD*, §3). `Emit.zeroProj?`: the projection is the component's numeral,
in the definitional tier (`Prod.fst_zero` is `rfl`), so `0 + dy` is visible and removed. Pinned by `foldPassThrough` in `ForAllInTest.lean`, the oracle's departure (d). A scaling probe (interpreter, loaded machine: growth only), n = 20000, m = 200: 5486 → about 89 ms.

## E36: the engine saw through `Prod` only (fixed)

A tensor among two `mut`s (`MProd`), or a field of a `derive_ad_structure` type: the emitter had no virtual value for the constructor, so every step built `⟨dx' + dy, dy'⟩` and projected it again; a read of a field was not a projection chain, so it went through `comp` as `Tensor.set 0 i dz` and a full add; `0.fst` stayed let-bound: O(n) per step. Fixed in the engine for any registered structure (`Meta/Tactic/DataSynth/Struct.lean`, `@[data_synth_struct]`): `Emit.Value.ctor` (an n-ary constructor value, a projection is the field, `zeroProj?` the field's zero), `Fwd.Node.chain` of projection names, and the lemmas found by name, `<rel>.restrict.<proj>` and `Lens.step.<proj>`. `Prod` and `MProd` are registered; `derive_ad_structure` registers its structure and generates the lemmas (per field one `Lens`, transported along `ProdEquiv.lens`). The engine's own tuples stay `Prod`. A first version rewrote the two-variable loop to a `Prod` state in `for_all_simp` (c3e7eca): removed, it covered that one shape only. Registration is opt-in: `Fin` and `Subtype` have proofs among their fields, `Tensor` is a value with an invariant. Pinned in `ForAllInRuleTest.lean`, `ForAllInTest.lean`, `Vector3Test.lean`, `ParticleTest.lean` (`Vector3`'s pullback went from three rebuilds and `Vector3.x 0` to `{ x := dy₂, y := dy₁, z := dy }`). Left: three or more `mut`s have no rule at all (`for_all_simp` has only `instForAllIn'RcoNativeMProd2`).

## E37: a primitive with a constant or overlapping argument builds full-size cotangents per call

`two i c x` with `c` constant, or `two i x x`, a two-argument primitive reading one entry of each, called in a loop: the tuple's lens does not apply (a constant is no chain; the tuple's cotangent cannot be two views of one buffer), so the `fn` rule's pullback builds `Tensor.set 0 i` per argument, the constant's too, and `dx + da`, against O(1) in the primal: `m·n`. Correct, only slower: the full rule is the fallback for every call.

Constants, opt-in: `autodiff foo in a b (subsets := true)` also differentiates `foo` in every proper subset of its named arguments (`foo.arg_b.revDeriv`, …), each synthesized with the others fixed, and `Fwd.tryLens` picks the tuple of the arguments active at a call (a single active argument takes the `simple` rule, as a one-argument primitive). The option does not reach into a nested primitive, which needs it too. A choice per primitive: `2ⁿ − 2` more syntheses.

Overlap: left. It is `x * x` against `x ^ 2`, and aliasing cannot be detected in general (`two i (f x) x`). A design that handled syntactic overlap (a pullback per argument from one forward pass, run in turn on one cotangent, `revDerivSep`) was built and discarded on review, 2026-11-09: it adds a second assembly path in the engine, and the emitter cannot remove the other arguments' writes through a nested call or a loop.

Mathlib's `fun_prop` is the model for the structure: a theorem records its `mainArgs`, the smallest covering theorem is selected (`getDeclTheorems`), and everything else is the maximal theorem composed with a tuple (`decompositionOverArgs`). It does not solve the cost, since for a `Prop` every decomposition is equally good, while here the decomposition is the program.

## E38: a recursive primitive's data binders may not depend on the recursion level

- What. `autodiff` differentiates a structural recursion `foo : (m : Nat) → X m → W m` only when its
  other binders are independent of `m` (`Autodiff.lean`, "A structural recursion"). `det` by minors
  as the C++ computes it keeps the minor as the list of remaining columns, `cols : Vector (Fin ell)
  (m + 1)`, read as `A[rows[0], cols[j]]` (its derivative one entry of `dA`) and shrunk by
  `Fin.succAbove` per level: `O(m)` index work per minor instead of `det`'s `O(m²)` copy (`minor`,
  `Tensor.ofFn` over a pair index). Its type depends on `m`, so `autodiff` rejects it
  (`ai/notes/performance_2026-11-17.md`, E4).
- Proposed. Allow data binders whose type depends on the recursion variable: they are not
  differentiated, so the induction of the uncurried theorem carries them as parameters of the motive.

## E40: a rule whose index type appears only inside a product instance is not compiled

- What. `SparseMatrix.matMul.arg_B.*_rule` stated for `B : Tensor R (J × L)` with a generic `L`
  (`[IndexType L nL]`) is registered with kind `other` and never selected: `compileHead` reports the
  variable `IndexType L nL` unseen (`trace.Meta.debug`), since it occurs only inside the instance
  `instProd J L`, which the pattern turns into a hole.
- Where hit: `NumLeanAD/Rules/NumLean/SparseMatMul.lean`.
- Workaround: the columns are `Fin l` (the rule is for `R^[J, l]`).
- Proposed. Expose the arguments of an instance application in the pattern (or the copies of
  `selectCopies`) when they are variables of the rule.

## E41: the default discharger does not close `a = a`; `reindex` in AD code

- What. `Tensor.reindex.arg_x.*_rule` carries `h : nI = nI` as a side condition; for
  `(k * TriangularIndex.size d 1) = (k * TriangularIndex.size d 1)` the default discharger fails, and
  `(disch := rfl)` on `autodiff` did not close it either. With `TensorOpsRuleTest`'s note (the engine's
  proof of a rule whose body carries a `Prop` argument is not kernel-checkable) `reindex` is not usable
  in a primal that `autodiff` differentiates.
- Where hit: `Benchmarks/NumLeanADGradBench/Gmm.lean` (the row copies through the flat storage, G35).

## E42: forward mode of a `let`-bound tensor read under a nested loop in an `ofFn`

- What. `compTerm` with `let xc := ofFn …` and `let qx := ofFn fun j => … + sum j.val fun i => l[…] *
  xc[i]` synthesizes in reverse mode but not in forward mode: `no hypothesis HasFwdFDeriv R y✝ _ in
  the context` for the `let` variable `xc` read inside the inner loop (the same read outside the loop
  is taken).
- Where hit: `Benchmarks/NumLeanADGradBench/Gmm.lean` (`compTerm`, `pointTerm`, `sumPoints` keep
  `rules := rev tape`: nothing used their forward programs).
- Also met again: E19 (a `sum` of products inside an `ofFn`, forward mode, `Ht.boneTransforms`:
  written out as four products) and E20 (an `abbrev` in the loop state's type: `Gmm.LTri` is a
  notation with an `app_unexpander`, not an `abbrev`).

## E39: a `let` whose value a later type needs is emitted as a `have`

- What. In a primitive's body, `let start := i * (2 * d - i - 1) / 2` followed by a read
  `lrow[⟨start + (j - i - 1), hp⟩]` whose bound proof `hp` was elaborated against `start`'s value:
  the engine's output binds `start` with a non-dependent `have`, and the kernel rejects the program
  (`application type mismatch`, the proof's type unfolded, the binder's not). Met in gmm, E11 of
  `ai/notes/performance_2026-11-17.md`; avoided there by passing the value and its bound as arguments.
- Also: a `have` of a proof inside a loop body (`have hij : i < j := …`) is rejected by the engine
  ("not supported yet"); the proofs must be inlined in the terms that use them.
- Proposed. Keep a `let` (dependent) when a later binder's type or a proof mentions the variable.
