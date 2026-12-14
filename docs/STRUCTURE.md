# NumLeanAD: file map

One line per file or group of files. This map is written by hand: after adding, moving or renaming a module, update
it. The design behind the files is in `docs/design/`; the first stop is `docs/design/overview.md`.

Module names do not carry the `srcDir`: `Tests/NumLeanADTests/DataSynth/RevTest.lean` is the module
`NumLeanADTests.DataSynth.RevTest`.

## Libraries and executables (`lakefile.lean`)

| target | kind | root | holds |
|---|---|---|---|
| `NumLeanAD` | `lean_lib` (default) | `NumLeanAD.lean` | the engine (relations, generic rules, `data_synth`, the simprocs, `assuming`), the rules for NumLean's `Tensor`, `autodiff`, `derive_ad_structure`, the notation |
| `NumLeanADKernel` | `lean_lib` (default) | `NumLeanADKernel.lean` | forward and reverse AD of the kernels of NumLean's kernel language (`NumLean/Kernel/`, namespace `NumLean.KernelLang`); imports `NumLeanAD` |
| `NumLeanADTests` | `lean_lib` (default) | `Tests/NumLeanADTests.lean` | the engine's tests and the benchmark harness |
| `NumLeanADNumLeanTests` | `lean_lib` (default) | `Tests/NumLeanADNumLeanTests.lean` | the Tensor rules through the engine, and `Float64` finite-difference checks |
| `NumLeanADGradBench` | `lean_lib` | `Benchmarks/NumLeanADGradBench.lean` | the twelve GradBench primals over `Tensor`, generic in the scalar |
| `NumLeanADGradBenchTests` | `lean_lib` | `Tests/NumLeanADGradBenchTests.lean` | the primals at `Float64` against `Benchmarks/gradbench/reference` |
| `gradbench` | `lean_exe` | `Benchmarks/NumLeanADGradBenchTool.lean` | the GradBench tool (JSON lines on stdin/stdout) |
| `gradbench-time` | `lean_exe` | `Benchmarks/NumLeanADGradBenchTime.lean` | compiled timing of the served functions on the reference inputs |
| `microbench` | `lean_exe` | `Benchmarks/NumLeanADMicroBench.lean` | per-element cost of `Tensor.ofFn`/`getElem` on `Float64` against raw `FloatArray` loops |
| `tapebench` | `lean_exe` | `Benchmarks/NumLeanADTapeBench.lean` | the tape-form gradients against the closure form on the reference inputs |
| `sitebench` | `lean_exe` | `Benchmarks/NumLeanADSiteBench.lean` | the reverse derivative of kernel sites through launches against the differentiated specification (`autodiff.kernelSites false`) |
| `finindexbench` | `lean_exe` | `Benchmarks/FinIndexBench.lean` | NumLean's index paths (`Fin`, `Nat`, `Idx64`, `ofFn` over a product, `setElem`) against raw `USize` loops |

## `NumLeanAD/AD/` — the relations and the generic rules

- `HasFwdFDeriv/` (imported by `HasFwdFDeriv.lean`) — `Basic.lean`: `HasFwdFDeriv K f f'`, `fwdFDeriv` and the
  conversions; `Lambda.lean`: `id`, `const`, `comp`, `let`, `pi`, `proj`, `Prod`; `Arith.lean`: `+ − neg • * /`,
  `x⁻¹`, `x ^ n`, `Real.exp/sin/cos`; `Fold.lean`: `Finset.sum`, `Fin.foldl`; `Uncurry.lean`: the arity lemmas of
  `autodiff` (`fn_rule_of_uncurried₁` to `₄`).
- `HasRevFDeriv/` (imported by `HasRevFDeriv.lean`) — the same split for `HasRevFDeriv`, `HasRevFDerivUpdate`,
  `revFDeriv`, `revFDerivUpdate`; `Decomposition.lean`: `Decomposition K p₁ p₂ q` (an orthogonal `X ≃ X₁ × X₂`, the
  hypothesis of the two `proj_rule`s), `Lens K get set`, `Reassoc K r r'`, and the restrictions
  `HasRevFDerivUpdate.restrict`, `restrictLens`, `restrict.Prod.fst`/`snd`; `Gradient.lean`: `∇` is Mathlib's
  `gradient` (imported by `NumLeanAD.lean`, it needs the notation).
- `HasVecFwdFDeriv/` (imported by `HasVecFwdFDeriv.lean`) — vectorized forward mode: `Basic.lean` (`VecTangent`,
  `VecSpread`, `HasVecFwdFDeriv`, `vecFwdFDeriv`), `Lambda.lean`, `Uncurry.lean`, `Fold.lean`, `Rev.lean`
  (`vecRevFDeriv` through `revFDeriv`).
- `Monad/Fwd.lean`, `Monad/Rev.lean`, `Monad/Tape.lean` — forward and reverse mode of monadic functions
  (`FwdFDerivMonad`, `RevFDerivMonad`, instances `Id`, `StateT`, `ReaderT`; `HasRevFDerivTapeM`); `Monad/Ref.lean` —
  differentiable references (`MonadRefOf`, the model in `StateT`, the `IO` instances `Refs` and `DiffRefs`).
- `Tape/Basic.lean` — `HasRevFDerivTape K f τ fP fB` (reverse mode with an explicit tape), `HasRevFDerivTapeUpdate`,
  the tape forms of the lambda and arithmetic rules; `Tape/Stack.lean` — `TapeStack τ n S` and the tape rule of
  `Fin.foldl`; `Tape/Vector.lean` — `TapeStack.vector`, the stack by reference.

## `NumLeanAD/` — supporting mathematics and data

- `Analysis/IsContinuousLinearMap.lean` — `IsContinuousLinearMap R f` with its `fun_prop` rules, the side condition
  of `proj_rule`.
- `Mathlib/AdjointSpace/Adjoint.lean` — additions to NumLean's `AdjointSpace` and `HasAdjoint`: finite sums and
  differences in the inner product, an adjoint as a continuous linear map, the adjoint of a finite sum.
- `Mathlib/Analysis/BoundedBilinear.lean` — a bilinear map out of finite-dimensional spaces is
  `IsBoundedBilinearMap`.
- `Mathlib/Data/Fin/Foldl.lean` — `Fin.foldl` of an addition is `init + ∑`.
- `Data/Nat/RecOn.lean` — `natRecOn`, compiled recursion on `Nat`, the program of a recursive `autodiff` primitive.
- `Data/Sparse/Batch.lean` — `SparseRep n X` and `SparseBatch n X`, a sparse batch of tangents, with its
  `VecTangent` and `VecSpread` instances; `Data/Sparse/Vector.lean` — `SparseVector R n`, a prototype.

## `NumLeanAD/Meta/Tactic/` — the engine

- `DataSynth/Attr.lean` — `@[data_synth]`: relations, rules, priority and selection order.
- `DataSynth/Rule.lean` — rule compilation: kinds, the `Sym` pattern over the body, the key; slots with binders,
  packed slots (the folds) and binders-first slots (`dite`).
- `DataSynth/Fwd.lean` — the forward engine (`synthFwd`) and the node machinery both engines share;
  `data_synth.debugMatch`.
- `DataSynth/Rev.lean` — the reverse engine (`synthRev`), everything in `HasRevFDerivUpdate`; `shareLets`; `Layout`,
  the bracketing of a let level's context as a tree.
- `DataSynth/Close.lean` — closing a mixed lambda/let telescope in one pass; the split proof telescope.
- `DataSynth/Struct.lean` — `@[data_synth_struct]`: structures the engine sees through as it does `Prod`.
- `DataSynth/Emit.lean` — the smart constructor of the output: sharing, dead bindings, tuple splitting.
- `DataSynth/HoistProj.lean` — `hoistProjections`, run on every `autodiff` program: projections move to right after
  the binding of the tuple, so that the tuple dies before a component is updated in place.
- `DataSynth/SimpAttr.lean`, `DataSynth/Simp.lean` — `@[data_synth_simp]`, `@[data_synth_disch]`; the
  propositional tier applied on emit.
- `DataSynth/Discharge.lean` — side conditions: `Discharger`, `defaultDischarger`.
- `DataSynth/Memo.lean` — `withMemo`/`memoized`: one synthesis and one kernel check per goal inside a scope.
- `DataSynth/Preprocess.lean` — `@[data_synth_preprocess prio]`: a `Preprocessor` rewrites the function of a goal
  before the engine runs (`withPreprocess`, around `synthOf` and the simprocs); the proof is carried back.
  `rewriteBelowLets`: a rewriting by `Simp` applied also below the `let`s at the head of a function whose body
  depends on the value (a kernel site that captures the variable of a `let`); `letsToHaves` for what the engine
  returns.
- `DataSynth/Simproc.lean` — `fwdFDeriv_simproc`, `revFDeriv_simproc`, `revFDerivUpdate_simproc`.
- `DataSynth/Elab.lean` — the `data_synth` tactic, `data_synth.check`, the term `data_synth% (R … f)`.
- `Assuming.lean` — `assuming [insts] (_ : RCLike R := rclikeOfOps R) in e rewrite_by conv`: elaborate under assumed
  instances, then normalize the result free of them.

## `NumLeanAD/Meta/` — commands and notation

- `Autodiff.lean` — `@[autodiff x y]` and the command `autodiff foo in x y`: a user function as an AD primitive.
- `Deriving/ProdEquiv.lean` — `ProdEquiv K S P`: a structure as the product of its fields, with the Mathlib tier
  and the transport lemmas; `Deriving/Structure.lean` — `derive_ad_structure S (scalar := R)`.
- `Notation/Deriv.lean` — `set_default_scalar K`; `∂`, `∂>`, `<∂`, `∇` and the computing forms `∂>!`, `<∂!`, `∇!`;
  `assuming lawful R in …`. `Notation/LetPrime.lean` — `let' (x, y) := v` as projections.

## `NumLeanAD/Rules/NumLean/` — the rules for `Tensor`

- `Basic.lean` — `R^[n]` in the analytic hierarchy at a generic lawful real scalar through `rclikeOfRCOps R`;
  `starOfRCOps`; `Inner` of tensors, small vectors, products and the scalar in few instance steps.
- `Dot.lean` — `dot`, the pattern every Tensor rule follows.
- `Norm.lean` — `‖x‖₂²` everywhere and `‖x‖₂` away from `0`, for tensors, `SmallTensor` vectors, the scalar and
  (reverse mode) their products.
- `MatVecMul.lean`, `VecMatMul.lean`, `MatMul.lean` — `A *ᵥ x`, `x *ᵥ A`, `A *ᵥ B` (also with block columns
  `Fin a × Fin b`).
- `BatchMatMul.lean` — `Tensor.batchMatMul` (slice `s` is `A[s] *ᵥ B[s]`); its vectorized forward rule is in
  `VecFwd.lean`.
- `SparseMatMul.lean` — `A *ᵥ B` for a constant sparse `A` (NumLean's `SparseMatrix`): forward and vectorized
  forward rules.
- `LogSumExp.lean` — `sumExp`, `logSumExp` (gradient `softmax`), `has*FDeriv_comp_grad`.
- `TensorOps.lean` — `•` at a real scalar, `Axpy.axpy`, `reindex`, `reshape`.
- `GetElem.lean`, `Set.lean`, `OfFn.lean`, `Replicate.lean` — `x[i]`, `x.set i v`, `Tensor.ofFn`, `Tensor.replicate`.
- `OfFnK.lean` — a `Tensor.ofFnK` site in a differentiated function is its specification `Tensor.ofFn`: the
  preprocessor `ofFnKSpec`, which runs after those of the kernel library.
- `Map.lean` — `x.map f` and `x.zipWith f y` in a differentiated function are their specifications
  `⊞ i => f x[i]`, `⊞ i => f x[i] y[i]`: the preprocessor `mapSpec`, which runs after those of the kernel library.
- `UntypedRead.lean` — a read at an untyped index (`x[i, 0]`, NumLean's `UntypedIndex`) is the read at the index
  it names: the preprocessor `untypedReads` (it runs last), `Tensor.Lemmas.getElem_untyped`.
- `RealFun.lean`, `Trig.lean` — `ROps.exp`, `log`, `sqrt`; `ROps.sin`, `cos`, `tanh`.
- `Scalar.lean` — the scalar derivatives at a lawful real scalar and the `ops_simp` lemmas.
- `DivConst.lean` — division by a constant, with no side condition.
- `Domain.lean` — side conditions of division and `sqrt` from a positivity hypothesis on the data;
  `Positivity.lean` — `scalar_ne_zero`, a side condition `f x ≠ 0` by `positivity` through `toReal`.
- `Ite.lean` — `if` and `dite` on a condition independent of the variable.
- `Platform.lean` — `Platform.select R (cpu := a) (gpu := b)`: rules for every relation, a premise on each branch.
- `ForAllIn.lean`, `MProd.lean` — `for_all_fast` loops as `forAllInAcc`; `MProd` (the state of a loop with several
  mutable variables) in the analytic hierarchy.
- `VecFwd.lean`, `VecFwdSparse.lean` — vectorized forward mode on `Tensor`, over dense and sparse batches.
- `SmallTensor/Basic.lean`, `SmallTensor/Rules.lean` — NumLean's `SmallTensor R s` in the analytic hierarchy, and
  its rules.
- `Tape/Stack.lean`, `Tape/Rules.lean`, `Tape/OfFn.lean`, `Tape/Stacked.lean` — the dense `TapeStack` instance on
  `R^[n]`; the tape forms of `getElem`, `dot` and the `for_all_fast` loop; the stack rule of `Tensor.ofFn`;
  `Tensor.ofFnStacked` and `forAllInAccStacked`, the tape form chosen at one site.
- `SimpAttr.lean` — `@[ops_simp]`, `@[for_all_simp]`.

## `NumLeanADKernel/` — AD of the kernel language

Namespace `NumLean.KernelLang`. Every theorem is over a generic scalar `R` with the lawful classes, never over `ℝ`
alone. The design is `docs/design/kernels.md`. The files that `Site/Lift.lean` needs (the transformations, their
proofs, the commands, the sites) are in the module system; the examples and the timing files are plain files.

- `Basic.lean` — the example programs `axpy` and `groupDot`.
- Forward mode, the transformation: `Fwd/Map.lean` (`VMap`, `SMap`, `PrimRule`), `Fwd/Transform.lean`
  (`Expr.tan`, `Stmt.fwd`, `Prog.fwd`, `Kernel.fwd`; activity), `Fwd/Rules.lean` (`fmaRule`, `tanhRule`),
  `Fwd/RuleAttr.lean` (`@[kernel_fwd_rule]`, `fwd_rules%`, `fwd_rules_correct%`).
- Forward mode, smoothness: `Fwd/Smooth.lean` (`Kernel.Smooth`), `Fwd/SmoothFree.lean` (`Kernel.SmoothFree`,
  `kernel_smooth_free`, `Kernel.smoothCheck`), `Fwd/Staged.lean` (staged loops with a symbolic number of
  statements; `kernel_closed`).
- Forward mode, correctness: `Fwd/Tangent.lean` (`HasTan`, the relations), `Fwd/ExprCorrect.lean`,
  `Fwd/StmtCorrect.lean`, `Fwd/Shared.lean`, `Fwd/ProgCorrect.lean`, `Fwd/KernelCorrect.lean`
  (`Kernel.Lemmas.fwd_stores`, `fwd_run`), `Fwd/Tensor.lean` (`Kernel.Lemmas.hasFDerivAt_outputs`,
  `hasFwdFDeriv_evalTensorAt`).
- Forward mode, every model: `Fwd/Shape.lean` (the derivative program computes the values of the program),
  `Fwd/Independent.lean` (it is race-free when the program is), `Fwd/SelectOut.lean` (`Kernel.selectOut`),
  `Fwd/Launch.lean` (`hasFwdFDeriv_run`: the derivative is one launch), `Fwd/MapIndependent.lean`
  (`map_independent`).
- Forward mode, commands and examples: `Fwd/Command.lean` (`kernel_fwd`, `kernel_rev` on a `Kernel.run`),
  `Fwd/CommandExample.lean`, `Fwd/RuleExample.lean`, `Fwd/Examples.lean`.
- Reverse mode, own index: `Rev/Local.lean` (`Kernel.localAt`), `Rev/Diagonal.lean`, `Rev/Map.lean`,
  `Rev/Parts.lean` (the adjoint on a product, argument by argument), `Rev/Shift.lean` (`shiftT`, an access pattern
  as a linear launch with its transpose), `Rev/Example.lean`.
- Reverse mode, kernels given as access patterns and a local function: `Rev/Pattern.lean` (`PatternKernel`, the
  launches `forward`, `tanK`, `slotCot`, `gatherT`), `Rev/PatternEval.lean`, `Rev/PatternRun.lean`,
  `Rev/PatternDeriv.lean`, `Rev/PatternRev.lean` (the theorems), `Rev/PatternConditions.lean`
  (`smoothConditions`: the conditions of the operations of a local function read off the program, as the
  premises of the rules of a launch that does not pass the check of smoothness), `Rev/PatternCommand.lean` (`kernel_fwd`,
  `kernel_rev … (adjoint := auto | tape | slots | one)`), `Rev/PatternExample.lean`,
  `Rev/PatternDiffusionExample.lean`, `Rev/PatternTiming.lean` (run by hand).
- Reverse mode, the sweep: `Rev/Sweep.lean` (`Expr.sweepG`), `Rev/SweepStmt.lean` (`Stmt.revC`,
  `Stmt.Lemmas.revC_spec`), `Rev/PatternTape.lean`, `Rev/PatternTapeExample.lean` (launch A by one reverse sweep with
  a tape; `adjointCosts`).
- Reverse mode, other adjoints: `Rev/PatternOne.lean`, `Rev/PatternOneExample.lean` (one launch per input);
  `Rev/PatternDirect.lean` (`AccessPattern.Direct`, `PatternKernel.ofSlots`: no launch B for an input whose slots
  are its entries in order);
  `Rev/PatternBroadcast.lean`, `Rev/PatternBroadcastExample.lean` (a scalar input, and a tensor with `s` entries that every item reads: `Rel.broadcastN`, `AccessPattern.broadcastN`); `Rev/PatternAxis.lean`,
  `Rev/PatternAxisExample.lean` (an input read along one axis of a launch with two axes: `Rel.axisFst`,
  `Rel.axisSnd`, `AccessPattern.axisFst`, `axisSnd`); `Rev/PatternOffset.lean` (an input read at a fixed
  distance after the item, in a tensor longer than the launch: `Rel.offset`, `AccessPattern.offset`; and at a
  distance of either sign in a tensor with the entries of the launch, nothing outside: `Rel.shift1`,
  `AccessPattern.shiftBy`, `AccessPattern.shift1`; on a grid, a neighbour in another row,
  `AccessPattern.shiftFst`, and in the row of the item, `Rel.shiftSnd`, `AccessPattern.shiftSnd`);
  `Rev/PatternAppend.lean` (two patterns of one input side by side, for a tensor read in several ways:
  `Rel.append`, `AccessPattern.append`, `AccessPattern.Lemmas.append_computes`, `slotVal_append_left`,
  `slotVal_append_right`); `Rev/PatternSeq.lean` (a pattern of one slot read through another: `Rel.seq1`,
  `AccessPattern.seq1`, `AccessPattern.Lemmas.seq1_computes`; the neighbour along both axes of a grid,
  `Rel.shiftGrid`, `AccessPattern.shiftGrid`, `Rel.gridPos`).
- Kernel sites (a `Tensor.ofFnK` inside a function that the engine differentiates): `Site/Launch.lean`
  (`ElemKernel.launch`, `Tensor.Lemmas.ofFnK_eq_launch`: a site is one launch of the work-group program of its
  kernel), `Site/Lift.lean` (the preprocessor `kernelSites`: the site becomes a named launch `foo.jitOfFn_1.launch`
  whose rules are generated by `kernel_rev`/`kernel_fwd`; a site without rules is left to `ofFnKSpec`;
  `autodiff.kernelSites`, `trace.NumLeanAD.kernelSite`), `Site/Reads.lean` (the reads of a kernel as the slots of
  access patterns: `ReadAbs`, `Expr.abs`/`Body.abs` with the check `absOk` and `Body.Lemmas.eval_abs`;
  `ReadKind` (own index, row, one axis of a launch over pairs, a fixed offset, scalar, a fixed entry of a
  tensor that every item reads, a neighbour under its guard on a line or along an axis of a grid, or under two
  guards along both; a buffer is
  one input, with the kinds of its reads side by side, `ReadKind.app`, `BufRole.input a`), `ParamRole`, `PatternKernel.ofSite`,
  `PatternKernel.Lemmas.ofSite_run`: the pattern kernel of a site runs to its launch), `Site/Literals.lean`
  (the integer parameters of a kernel that are literals at its launch, as literals of the program: `ParamLit`,
  `ElemKernel.lits`, `Tensor.Lemmas.ofFnK_eq_launch_lits`; the staged indices of a row gathered into a small
  tensor), `Site/Unroll.lean` (a loop with literal bounds as its iterations, each with its index as a literal:
  `Expr.known`, `Stmt.unroll` with the check `unrollOk` and `Stmt.Lemmas.eval_unroll`, `ElemKernel.unroll`,
  `Tensor.Lemmas.ofFnK_eq_launch_lits_unroll`; a fold over a row), `Site/FoldInt.lean` (the integer
  operations on literals that the two leave, evaluated, the literals of an index and of a comparison joined, and
  the guard of a read written at the read: `Expr.ibinC` (`Expr.ibinLit`, `Expr.plusC`, `Expr.nonneg`),
  `Expr.icmpC`, `Expr.andC`, `Expr.bounds` (`Expr.lineShift?`, `Expr.fstShift?`, `Expr.sndShift?`),
  `Expr.guardPair?`, `Expr.guardIdx`, `Expr.cfold`, `Stmt.mapE`, `ElemKernel.cfold`,
  `Tensor.Lemmas.ofFnK_eq_launch_folded`, the kernel in which the reads of a site are looked at, and
  `Tensor.Lemmas.ofFnK_eq_launch_prepared`, the same with its program given as a term),
  `Site/Pattern.lean` (`patternLaunch?`: the
  launch `foo.jitOfFn_1.reads_b₀…` of a site through access patterns, with the reverse rules of
  `Rev/PatternCommand.lean`; `siteLits`, `siteUnroll?`: the two transformations above for a site;
  `foldedKernel?`: the transformed program as the definition `foo.jitOfFn_1.folded`, checked against the proved
  transformations by the kernel of Lean), `Site/Map.lean` (`Tensor.map` and
  `Tensor.zipWith` as sites: the kernel of the tree `MapExpr.elemKernel` as the certificate, `OfFnKernel.ofEval`,
  `Tensor.Lemmas.map_eq_ofFnK`, `mapSite?`), `Site/Example.lean`, `Site/ModuleExample.lean` and
  `Site/ModuleExampleTest.lean` (sites in a file of the module system, and their derivatives run from a module
  that imports it).

## `Tests/NumLeanADTests/` — the engine's tests

- `DataSynth/RuleTest.lean` — rule compilation.
- `DataSynth/FwdTest.lean`, `DataSynth/RevTest.lean` — the two engines on first-order bodies, let telescopes, the
  proof's shape.
- `DataSynth/HoistProjTest.lean`, `DataSynth/CloseTest.lean`, `DataSynth/EmitTest.lean`, `DataSynth/Oracle.lean` —
  `hoistProjections`, telescope closing, normalization on emit, the pure reference for let normalization.
- `DataSynth/KernelScalingTest.lean` — the kernel's cost of the engine's proofs grows linearly (heartbeats).
- `DataSynth/SimpTest.lean`, `DataSynth/SimpFixturesTest.lean`, `DataSynth/SimprocTest.lean`,
  `DataSynth/ElabTest.lean`, `DataSynth/LocalHypTest.lean`, `DataSynth/RevFixturesTest.lean` — the propositional
  tier, the simprocs, the tactic, local hypotheses, user-level fixtures of reverse mode.
- `DataSynth/PortedTest.lean` — SciLean's `data_synth` tests, ported.
- `DataSynth/LLSQTest.lean` — GradBench's `llsq` at `m = 4`, end to end.
- `AssumingTest.lean` — `assuming … in … rewrite_by …` with plain Mathlib instances.
- `Sparse/BatchTest.lean`, `Monad/RefTest.lean` — sparse batches; a program over `MonadRefOf`.
- `Naive.lean`, `NaiveTest.lean` — the naive reference synthesizer.
- `SilentSorry.lean` — `silent_sorry`: `sorry` without the warning, for the side conditions a test is not about;
  never imported by the library.
- `Bench/Generators.lean`, `Bench/Harness.lean`, `Bench/Synthesizers.lean`, `Bench/GeneratorsTest.lean` — benchmark
  inputs, the timing harness, the registry of synthesizers.
- `Spike/FinalPass.lean`, `Spike/FunVars.lean`, `Spike/Packing.lean`, `Spike/Rev.lean` (each with a `*Test.lean`) —
  design spikes kept as records: one final simplification pass, function variables, packing, reverse mode over
  packed contexts.

## `Tests/NumLeanADNumLeanTests/` — the Tensor rules

- `FiniteDifference.lean` — `fdGrad`, `fdDeriv`, `maxAbsDiff` at `Float64`; `DataSynthTrace.lean` —
  `data_synth_trace`.
- `<Op>RuleTest.lean` — the engine applied to `<Op>` at a generic `R`, the raw and the normalized outputs pinned:
  `Dot`, `Norm`, `Pow`, `MatVecMul`, `VecMatMul`, `MatMul`, `LogSumExp`, `TensorOps`, `GetElem`, `RealFun`, `Trig`, `Ite`,
  `Platform`, `Scalar`, `OfFn`, `Map`, `Replicate`, `Set`, `ForAllIn`, `DivConst`, `SmallTensor`, `Stack`.
- `<Op>Test.lean` — the pullback extracted with `assuming`, pinned, run at `Float64` against the exact gradient and
  finite differences: `Dot`, `Norm`, `Pow`, `MatVecMul`, `VecMatMul`, `MatMul`, `LogSumExp`, `TensorOps`, `Map`, `Replicate`, `Trig`,
  `RealFun`, `Ite`, `Platform`, `Set`, `ForAllIn`, `SmallTensor`, `VecFwd`.
- `BatchMatMulRuleTest.lean`, `BatchMatMulTest.lean` — `batchMatMul`'s rules through the engine, and its
  pullbacks at `Float64` against central differences.
- `SparseMatMulRuleTest.lean`, `SparseMatMulTest.lean` — the sparse product's forward rules through the engine,
  and its tangent at `Float64` against the exact one and central differences.
- `GradientTest.lean` — `∇` as Mathlib's `gradient`; `WideTupleTest.lean` — the instances of products of many factors.
- `Vector3Test.lean`, `ParticleTest.lean` — `derive_ad_structure`.
- `AutodiffTest.lean`, `NotationTest.lean`, `LetUnderBinderTest.lean` — `autodiff` end to end; the derivative
  notation; a `let` under a binder in reverse mode.
- `TapePrograms.lean`, `TapeTest.lean`, `TapeKMeans.lean`, `TapeGmm.lean`, `TapeLstm.lean`, `TapeEvalsTest.lean` —
  hand-written tape-form gradients and their checks; `TapeEngine.lean`, `TapeEngineTest.lean` — the engine's tape
  form of `llsq`; `StackedSiteTest.lean` — the tape form chosen at one site.
- `SparseTest.lean` — `SparseVector` against its dense form.

## `Benchmarks/` and `Tests/NumLeanADGradBenchTests/`

- `Benchmarks/NumLeanADGradBench/` — `Common.lean`, `Json.lean`; one file per eval (`Hello`, `Llsq`, `Lse`, `Det`,
  `Ode`, `KMeans`, `Gmm`, `Lstm`, `Ba`, `Ht`, `Particle`, `Saddle`), generic over `[RealModelOps R Rs]`;
  `GradientDescent.lean`, the solver of `particle` and `saddle`; `Kernel.lean`, the `@[kernel_rewrite]` equations of
  the `Float64` fast paths (`<name>K`, kernels compiled from the primals' bodies by `Tensor.ofFnK`).
- `Tests/NumLeanADGradBenchTests/` — `Common.lean`, `<Eval>Test.lean` (the reference checks at `Float64`),
  `HypothesesUseTest.lean` (how the proofs of `ba`, `ht` and `particle` use their data hypotheses),
  `ProgramsTest.lean` (the programs the engine synthesizes for the primals, pinned).
- `Benchmarks/gradbench/reference/*.json` — GradBench reference outputs, one file per eval and size.
- `Benchmarks/Run.lean` — the driver of the engine benchmarks; `Profile.lean` — where the time of one cell goes;
  `RevProf.lean` — a kernel-only decomposition of the reverse proof; `scilean/LLSQ.lean` — `llsq` through SciLean's
  `data_synth`, elaborated against a SciLean checkout.
- `Benchmarks/NumLeanADSiteBench.lean` — `sitebench`: value and pullback of kernel sites (a row read, a read of
  two inputs, a map), through launches and through the specification (`docs/design/kernels.md`, "Compiled
  launches").
- `Benchmarks/RESULTS.md` — the engine benchmark sections, written by the scripts.
- `Benchmarks/scripts/bench.sh`, `ab.sh`, `merge_results.sh`, `example_llsq.sh`, `scilean_llsq.sh` — the engine
  benchmarks (`docs/performance/engine.md`).
- `Benchmarks/scripts/gradbench_*.py`, `gradbench_site.html`, `update_pins.py`, `prof/sampler.c`,
  `prof/symbolize.py` — GradBench and profiling tools (`docs/design/gradbench.md`).
- `.github/workflows/lean_action_ci.yml` — CI: the default targets.
