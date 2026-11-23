# NumLeanAD: file map and working rules

The tree of `master`. The top level: `NumLeanAD/` (the library `NumLeanAD`, root
`NumLeanAD.lean`; NumLean is a dependency of everything), `Tests/` (the three test
libraries, their `srcDir`), `Benchmarks/` (the GradBench primals, the executables, the drivers,
results and scripts, their `srcDir`), `ai/notes/`. Module names do not carry the directory:
`Tests/NumLeanADTests/DataSynth/RevTest.lean` is `NumLeanADTests.DataSynth.RevTest`.

## Libraries and executables (`lakefile.lean`)

| target | kind | root | holds |
|---|---|---|---|
| `NumLeanAD` | `lean_lib` (default) | `NumLeanAD.lean` | everything: the engine (relations, generic rules, `data_synth`, the simprocs, `assuming`), the rules for NumLean's `Tensor`, `autodiff`, `derive_ad_structure`, the notation |
| `NumLeanADKernel` | `lean_lib` (default) | `NumLeanADKernel.lean` | AD of the work-group programs (`Kernel`) of NumLean's kernel language (`NumLean/Kernel/`, namespace `NumLean.KernelLang`; it was the repository NumLeanKernel); imports `NumLeanAD` and the exact `NumLean.Kernel.…` modules, files are not `module`s; the map is the section `NumLeanADKernel/` below |
| `NumLeanADTests` | `lean_lib` (default) | `Tests/NumLeanADTests.lean` | the engine's tests and benchmark harness |
| `NumLeanADNumLeanTests` | `lean_lib` (default) | `Tests/NumLeanADNumLeanTests.lean` | pins of the Tensor rules through the engine and `Float64` finite-difference checks |
| `NumLeanADGradBench` | `lean_lib` | `Benchmarks/NumLeanADGradBench.lean` | the twelve GradBench primals over `Tensor`, generic in the scalar |
| `NumLeanADGradBenchTests` | `lean_lib` | `Tests/NumLeanADGradBenchTests.lean` | the primals at `Float64` against `Benchmarks/gradbench/reference` |
| `gradbench` | `lean_exe` | `Benchmarks/NumLeanADGradBenchTool.lean` | the GradBench tool `scilean` (JSON lines on stdin/stdout) |
| `gradbench-time` | `lean_exe` | `Benchmarks/NumLeanADGradBenchTime.lean` | compiled timing of the served functions on the reference inputs, computation and JSON encoding apart |
| `microbench` | `lean_exe` | `Benchmarks/NumLeanADMicroBench.lean` | per-element cost of `Tensor.ofFn`/`getElem` on `Float64` against raw `FloatArray` loops |
| `tapebench` | `lean_exe` | `Benchmarks/NumLeanADTapeBench.lean` | the hand-written tape-form gradients (`Tests/NumLeanADNumLeanTests/Tape*.lean`) against the closure form on the `llsq`, `ode`, `kmeans`, `lse`, `gmm` and `lstm` reference inputs, the by-reference tapes as a variant column |
| `NumLeanADKernelDevice` | `lean_lib` | `Tests/NumLeanADKernelDevice.lean` | the derivative launches of `NumLeanADKernel` on an OpenCL device against the host, checked at build time (needs a device with `cl_khr_fp64`); the only library that imports NumLeanOpenCL |
| `kernelDeviceBench` | `lean_exe` | `Benchmarks/KernelDeviceBench.lean` | the five-point stencil `flux2` and its derivatives (tangent, pullback by tape, slots, one launch) on the device (`CL Float64`, `CL Float32`) against host `Float64`, timed |
| `finindexbench` | `lean_exe` | `Benchmarks/FinIndexBench.lean` | NumLean's index paths (`Fin`, `Nat`, `Idx64` loops and reads, `ofFn` over a product, `setElem`) against raw `USize` loops; imports `NumLean` only |

## `NumLeanADKernel/` — forward and reverse mode of work-group programs (experiment)

Everything is in the namespace `NumLean.KernelLang`, about the `Kernel` of NumLean's kernel language (branch
`kernel-port` of NumLean, pinned by its full hash in `lakefile.lean` and the manifest). **The OpenCL backend**
is NumLeanOpenCL's branch `kernel-port` (`KernelOps (CL Float32)`, `KernelOps (CL Float64)`), required by the
package and pinned the same way, with the same NumLean pin; only `NumLeanADKernelDevice` and `kernelDeviceBench`
import it (Lake has no per-target `require`: the package is fetched, nothing of it is built for the default
targets).
**The launch grid**: a program reads the position of its group from its context (`Expr.gid`, `Expr.gaxis`,
`Expr.odim`: constants for differentiation), there is no `group` parameter, and `Prog.eval`, `RaceFree`, `wctx`,
`uctx` and everything stated with them take the extents `gdims` of the grid. The index of the work item `lid` of a
group of `l` is `gid * l + lid`. **Outputs** are flat buffers of scalars: the stores to an output are
`Write.scalarsAt` (a store of a small array is the stores of its components). **Every theorem is over a generic
scalar `R` with the lawful classes** (`[ROps R] [ToReal R] [LawfulROps R]`; on tensors also `[TensorRingOps Rs R]
[LawfulTensorRingOps Rs R]`), never over `ℝ` alone: the field structure is NumLeanAD's `rclikeOfOps R`, whose normed
field the files have as the local instance `NumLean.KernelLang.nnfOfOps` (`attribute [local instance] nnfOfOps`; a
tensor-valued statement is under `letI := rclikeOfOps R`). The scalar facts come from the laws through `toReal`.

- `Basic.lean` — the two example programs `axpy` and `groupDot`.
- `Fwd/Map.lean` — `VMap Γ Γ'` (where a variable and its tangent are in the derivative program), `dualList` and
  `VMap.ofMask` (the activity mask by position), `VMap.keep`/`dual`/`weaken`/`pre`/`append`, `SMap`.
- `Fwd/Transform.lean` — the transformation: `Expr.prim`, `Expr.tan`, `Stmt.fwd`, `Prog.fwd` and
  `Kernel.fwd k (params := …) (bufs := …) (rules := …) (acts := …)` (lists of flags by position); total.
  **Activity**: `Expr.active` (may depend on something differentiated); `acts : Nat → Bool` says which private
  variables get a tangent (by the number of variables in scope at the declaration), by default `Kernel.activity`
  (found by iteration); `Stmt.Closed`/`Kernel.Closed` is the check that a choice is sound.
- `Fwd/Smooth.lean` — the generated proposition: `Expr.Smooth`, `Stmt.Smooth`, `Prog.Smooth`,
  `Kernel.Smooth k params bufs gdims pa ba rules acts` (the run meets no point where an operation has no
  derivative, **at an active operand**).
- `Fwd/SmoothFree.lean` — two ways to get `Smooth` at every input: `Kernel.SmoothFree k rules` (a proposition
  about the program alone, closed by `kernel_smooth_free`; any flags) and `Kernel.smoothCheck k pa ba rules acts`
  (a `Bool` for given flags: non-smooth operations only at operands that are not active; closed by `kernel_rfl`).
- `Fwd/Staged.lean` — staged loops with a symbolic number of statements (`Stmt.seqOf (List.ofFn …)`,
  `Stmt.groupFor`): `SmoothFree` and `Closed` of a sequence from its statements; `kernel_smooth_free` goes through
  them, and `kernel_closed` closes `k.Closed … acts = true` by walking (for symbolic sizes, with `acts` given).
- `Fwd/Tangent.lean` — `HasTan` (a Fréchet derivative and its value in a direction), `TyRel`, `VMap.Rel`,
  `VMap.BufsRel`, `CtxRel`: a family of runs over a normed space and the run of the derivative program. A variable
  or buffer without a tangent is constant near the point (`VMap.TanRel`).
- `Fwd/ExprCorrect.lean` — `Expr.prim_eval`, `Expr.tan_correct'` (the tangent, and an expression that is not
  active is constant near the point), `PrimRule.Correct`.
- `Fwd/StmtCorrect.lean` — `VMap.Wf`, `WritesRel`, `Stmt.fwd_correct` (under `Stmt.Closed`).
- `Fwd/Shared.lean` — `WritesRel.valueAt` (a shared array and its tangent array after the stores of a step).
- `Fwd/ProgCorrect.lean` — `StRel`, `Prog.fwd_correct` (steps, private variables, uniform loops).
- `Fwd/KernelCorrect.lean` — `Kernel.Lemmas.fwd_stores` (the theorem), `WritesRel.run` and
  `Kernel.Lemmas.fwd_run` (an output and its tangent output), `VMap.BufsRel.dual`/`keep_const` (the inputs).
- `Fwd/Rules.lean` — derivative rules of primitives, given apart from the primitive: `PrimRule` (in `Fwd/Map.lean`:
  name, tangent, the proposition `ok`), `PrimRule.Correct` (in `Fwd/ExprCorrect.lean`), `fmaRule` with
  `fmaRule_correct`. Every theorem takes `∀ r ∈ rules, r.Correct`.
- `Fwd/RuleAttr.lean` — `@[kernel_fwd_rule]` on a theorem `r.Correct` registers the rule; `fwd_rules%` (the list
  of the registered rules, `k.fwd (rules := fwd_rules%)`) and `fwd_rules_correct%` (the proof for the theorems).
- `Fwd/Tensor.lean` — on NumLean tensors `R^[n]`: `Kernel.evalTensorAt` (the output number `j` of a launch;
  `evalTensorAt_zero`: number `0` is `Kernel.evalTensor`), `Kernel.Lemmas.hasFDerivAt_outputs` (the
  output as a tensor-valued function has a Fréchet derivative, its value in a direction is the tangent output of
  `k.fwd`), `VMap.BufsRel.tensor` (an input tensor that is differentiated); `hasFwdFDeriv_evalTensorAt`: the same as
  `HasFwdFDeriv R` with the inputs functions of a variable, the form of a rule (`HasTan.of_hasFwdFDeriv`,
  `HasTan.of_hasFwdFDeriv_tensor` for the premises).
- `Fwd/SelectOut.lean` — `Kernel.selectOut k j`: the program with the output `j` as its only output (the stores to
  the others erased); `stores_selectOut`, `outStores_selectOut`, `raceFree_selOuts`, `independent_selectOut`.
  Needed because a launch returns one output.
- `Fwd/Shape.lean` — what holds **in every model** (`[ROps R]` only, floats included), for every input, without
  smoothness, by the structure of `fwd`: `VMap.PrimEq`, `VMap.BufsSh`, `CtxSh`, `Expr.prim_eval_sh` (the
  derivative program computes the values of the program), `WritesSh` (its stores are the stores of the program,
  each followed by a store at the same index of the tangent), `Stmt.fwd_sh`, `Prog.fwd_sh`,
  `Kernel.Lemmas.fwd_stores_sh`, `fwd_outStores_prim` (the output of `k.fwd` is the output of `k`, for an output of reals or of
  small arrays: `WritesSh.scalarsAt_prim`).
- `Fwd/Independent.lean` — the derivative program is independent when the program is, from `Shape.lean` (every
  model, every input): `WritesSh.sharedKeys_nodup`, `Prog.Lemmas.fwd_raceFree`, `WritesSh.outIdx`,
  `Kernel.Lemmas.fwd_raceFree`, `fwd_outStores_independent` (both outputs), `fwd_independent`.
- `Fwd/Launch.lean` — on the launch of every backend (`[KernelOps R]`): `fwd_independentAll` (the launch of
  `k.fwd` is independent for both outputs when the launch of `k` is), `fwd_runAll_fst` (its first output is
  `k.run`, in every model), `hasFwdFDeriv_run` (`HasFwdFDeriv R` of `fun x => k.run …`; the derivative is **one**
  launch `(k.fwd …).runAll` returning the value and the tangent). `Kernel.selectOut` is not on this path any more.
- `Fwd/MapIndependent.lean` — the command `map_independent k` for a family `k l` that stores once per work item
  at its own index `gid * ↑(l) + lid` (after `derive_steps k`): `k_outKeys`, `k_independent`. Used for `axpy` and `rsqrt`.
- `Fwd/Command.lean` — the command `kernel_fwd foo in x y` for a function `foo` that is one `Kernel.run` of a
  closed program: generates `foo.kernel`, `foo.fwdKernel` (+ `_rules`, `_acts`: the closed parts as constants),
  `foo.fwdKernel_closed`, `foo.fwdKernel_smooth`, `foo.fwdKernel_independent`, `foo.fwdDeriv` (one `runAll`) and
  the `@[data_synth]` rule `foo.arg_xy.HasFwdFDeriv_rule`. Its proof is the proof of `Fwd/RuleExample.lean`
  written by a program. **Every tuple the command writes carries its exact type** (`Env R (Kernel.sig k).params`,
  never `Env R _`) and the program is a constant, not a spliced term: otherwise the elaborator compares the
  inputs by unfolding the semantics and does not finish. Options `kernel_fwd.heartbeats`, `kernel_fwd.stage`
  (cut the rule's proof after some steps, to find a slow one).
- `Fwd/CommandExample.lean` — `kernel_fwd` end to end with `[RealModelOps R Rs]`: the rule pinned, the engine on a
  caller, `autodiff energy in x` on a function that calls the launch, runs at `Float64`, the rejections.
  `axpyIn` (the initial output a named argument: an update in place).
  `rsqrtL` with `(assuming := (heps : 0 < eps)) (smooth := rsqrt_smooth …)`: the rule carries the condition, the
  engine discharges it from the caller's context or names it.
  Also the tiled matrix product `gemmM` on matrices `R^[I, K]` (`VMap.BufsRel.tensor` and
  `HasTan.of_hasFwdFDeriv_tensor` are for any index type) with `autodiff normAB in A` over it.
  Also the reductions of NumLean's kernel library: `sumPartials`, and `dotPartials`, a local launch of NumLean's
  dot lanes `dotLanesN8` on two vectors (as `Ops.dotPartialsRef`; an active accumulator, `fma`, a shared array,
  barriers) and `autodiff dotK in x y` over both. A rule takes `[TensorRingOps Rs R]` of the caller as a binder
  when the function's own context only has NumLean's host default (`withClasses`).
- `Tests/NumLeanADKernelDevice.lean`, `Tests/NumLeanADKernelDevice/` (library `NumLeanADKernelDevice`, not a
  default target: imports NumLeanOpenCL and runs on an OpenCL device with `cl_khr_fp64` at build time) — the
  derivatives on the device against the host. `Backend.lean`: the model bundle `RealModelOps` of `CL Float64`
  and `CL Float32` (assembled from NumLeanOpenCL's instances; the pattern kernels are stated with the bundle),
  `Backend R Rs` (test data in and out of host `Float64`, host `Float32`, `CL Float64`, `CL Float32`), `Run`,
  `verdict`, `four% f args` (an example on the four scalars), `withLaunches` (the launch counter). `Launch.lean`:
  `axpyR.fwd`, the lanes of the dot product, the tiled matrix product, `rsqrtD.revDeriv` on `CL Float64`, bit for
  bit. `Pattern.lean`: `quad1`, `lap1`, `slope1`, `react`, `grad1`, `lap2`, `flux2`, `lap3` forward and reverse;
  `Mesh.lean`: `p1Energy`, `ellMul` (tables, two inputs, in place); `Diffusion.lean`: `stepS` (the parameter
  through `autodiff`), `twoSteps`, the three adjoints, the launches of one pullback. Each check: device = host
  bit for bit at `Float64` and `Float32`, `CL Float32` within `2e-6` of `Float64`, the dot-product test on the
  device (`1e-12`, `1e-5`); the device's own dot products are not the host's bit for bit (NumLean's lanes).
- `Rev/` — reverse mode: the **own index** access pattern of a work-group program, and **kernels given as
  access patterns and a local function** (`Rev/Pattern*.lean`: stencils, tables, patterns of the user, several
  differentiated inputs and outputs, tensors over any index types; forward and reverse mode); design and state
  in `ai/notes/kernel_reverse_design.md`.
  - `Rev/Local.lean` — `Kernel.localAt k act`: no shared array, the buffers `act` marks are loaded at the index
    `gid * l + lid` of the work item only (`Expr.isOwn`, `Ctx.own`; `l = k.lsize`; plain `gid` when `l = 1`: the
    program of a per-element kernel), stores at it; `Expr.loads_of_localAt`, `Stmt.loads_of_localAt` (the check as
    NumLean's `Expr.Loads`/`Stmt.Loads`), `CtxAgree`, `CtxAgree.agreeOn`, `Expr.eval_localAt`,
    `Stmt.eval_localAt` (NumLean's `congr_of_loads`), `Prog.Lemmas.eval_localAt`,
    `Kernel.Lemmas.mem_stores_localAt` (the stores to a destination depend on the marked buffers there only; every
    model); `Bufs.AgreeAt` built along the tuple (`nilL`, `cons_sameL`, `cons_atL`).
  - `Rev/Diagonal.lean` — `NumLeanAD.hasRevFDeriv_of_local`: a function `R^[n] → R^[n]` with a local forward
    derivative has the pullback `w ↦ (tangent in the direction of ones) ⊙ w` (no kernels in it).
  - `Rev/Map.lean` — `run_outStores_localAt`, `runAll_snd_local` (for an output of reals: `k.sig.outs[j]? = some .real`),
    `hasRevFDeriv_run_local` (the theorem for a launch).
  - `Rev/Parts.lean` — the adjoint of a derivative on a product, argument by argument: `HasAdjoint.prod_parts`,
    `IsLinearMap.restrict_fst/_snd`, `hasAdjoint_of_local` (an own-index tensor), `hasAdjoint_scalar_dot` (a
    scalar parameter: `w ↦ ⟪Λ 1, w⟫`), `hasRevFDeriv_of_hasAdjoint`.
  - `Rev/Shift.lean` — **an access pattern as a linear launch with its transpose**: `shiftT off x` (`i ↦ x[i + off]`),
    `getElem_shiftT`, `shiftCLM`, `shiftT_adjoint` (the transpose is `shiftT (-off)`), its forward and reverse
    rules. A stencil is shifts followed by an own-index kernel; the engine composes.
  - `Rev/Example.lean` — `kernel_rev` end to end: `axpyV`, `rsqrtV` (under `0 < eps`), `autodiff … (rules := rev)`
    on a caller, several arguments, a nonlinear stencil through `shiftT`, a refusal.
  - The command `kernel_rev foo in x` is in `Fwd/Command.lean` (it does `kernel_fwd` and then: `foo.fwdKernel_local`,
    `foo.fwdDeriv_local`, `foo.revDeriv`, `foo.arg_x.HasRevFDeriv_uncurried`, the `HasRevFDeriv` and
    `HasRevFDerivUpdate` rules, `foo.fwdDeriv_local_x` per tensor). One to four named arguments, each a tensor of
    the size of the output read at the index of the work item, or a scalar parameter (its pullback: the tangent in the direction `1`
    and a dot product). A local derivative is diagonal,
    so its own adjoint (`hasRevFDeriv_of_local_self`): the pullback at `w` is **one launch of the derivative
    program with `w` as the tangent input**; no adjoint program is needed for this pattern.
  - `Rev/Pattern.lean` — `PatternKernel` (`params`, `bufs`, `pats`: one `AccessPattern` per differentiated input,
    `outs`: the number of outputs of an item, `fn`: the local function, a body whose first parameters are the
    small arrays of the slot values, one per input, and whose value is a small array of the outputs;
    `PatternKernel.ofReal` for one output from a body of reals: `Body.vec1`, `Body.mapRet`) and the programs
    assembled from it. The slot values of all the inputs are one small array of `K.slots` reals (the input `a`
    starts at `K.off a`; `K.inputs`, `K.patAt a`), of which the arrays of the local function are slices
    (`sliceE`). `forward` (a per-element kernel over `xs ++ bufs`), `tanK` (**forward mode**: the slots and the
    slots of the tangents, one run of `tanStmt` = `Stmt.fwd` of the statement of the local function; over
    `xs ++ dxs ++ bufs`), `slotCot` (**launch A**, a per-element kernel of small arrays over `w :: xs ++ bufs`:
    per slot one run of `tanStmt` in the direction of the slot, dotted with the cotangents `w[i, ·]` of the
    outputs), `gatherT p off` (**launch B** of one input, a per-element kernel over `a :: dx :: bufs`:
    `dx[j] + ∑ a[pos(bwd(j, k'))]`, `slotPosE`). The patterns are moved into the signatures by NumLean's
    `AccessPattern.lift` (`wk`), the local function by `Subst` (`fnSubst`, `localSubst`), the derivative
    statement by `Stmt.subst` (`tanStmtIn`).
  - `Rev/PatternEval.lean` — every model: lists of blocks (`getD_blocks`, `blocks_cases`), `Ins.append`,
    `Body.Lemmas.eval_mapRet`, `AccessPattern.slotVal` with `eval_slotE`, `slotVal_eq` (the forward term of the
    relation), `eval_lift_fcount/fwd/bcount/bwd`, `sliceEnv`, `PatternKernel.slotVals`, `localVal`,
    `Lemmas.slotVals_block`, `slot_cases`, `forward_evalAt`, `gatherT_evalAt` (`accSum` of the backward terms),
    `gatherT_inPlace` (for every pattern: the launch in place needs no proof from the caller).
  - `Rev/PatternRun.lean` — the launches on tensors over any index types (the items are the indices of `I`, the
    outputs a tensor over `O` with `nI * K.outs = nO`: `O = I` for one output, `O = I × Fin outs`; the tactic
    `pattern_out`): `PatternKernel.run`, `tanRun`, `slotBuf`, `gather` (launch B by `ElemKernel.runInPlace` into
    `dx`); `ElemKernel.Lemmas.getElem_runFlat_reindex`, `Lemmas.getElem_run`, `getElem_tanRun`, `read_slotBuf`,
    `getElem_gather`.
  - `Rev/PatternDeriv.lean` — lawful scalars: `localFn`, `SmoothAt`, `SmoothRun`, `closed`, `smoothCheck`;
    `Lemmas.tanStmt_correct` (`Stmt.fwd_correct` for the family of runs over the slot values),
    `localFn_hasFDerivAt`, `tanK_evalAt` (the item of the tangent program returns the derivative of the local
    function at the slot values of the tangents), `slotCot_evalAt` (the item of launch A returns, per slot, the
    derivatives of the outputs in the direction of the slot times the cotangents of the outputs).
  - `Rev/PatternRev.lean` — **the theorems**: `InsTan` (the tangents of a tuple of inputs; `nil`, `cons_tensor`,
    `cons_const`), `InsOnly`/`InsZero` (the tangent in one input alone); `Lemmas.hasFwdFDeriv_run` (**forward
    mode**: one launch of the tangent program, the inputs functions of a variable); `PatternKernel.cotOf` and
    `Lemmas.hasAdjoint_tanRun_of_cot` (**the adjoint of the tangent launch in one input, from the entries of any
    pullback**: the adjoint identity is `Rel.Lemmas.Transposed.sum_eq`), `hasAdjoint_tanRun` (launch A then
    launch B of that input), `getElem_gather_sum`, `gather_add` (launch B accumulates). For every pattern with
    `AccessPattern.Computes r` at the numberings `toFin`.
  - `Rev/PatternCommand.lean` — `kernel_fwd foo in x y` and `kernel_rev foo in x y (computes := hx, hy)
    (assuming := …) (smooth := …) (adjoint := auto | tape | slots | one)` for a function that is
    `PatternKernel.run` with the inputs `(↑x, ↑y, ())`: `foo.fwdRules`, `foo.fwdKernel_closed`,
    `foo.fwdKernel_smooth`, `foo.fwdDeriv` (one `tanRun`), `foo.arg_xy.HasFwdFDeriv_rule`; `foo.revDeriv` (the
    pullback from zero), `foo.pullbackInto`, `foo.arg_xy.HasRevFDeriv_uncurried` (from the forward rule and
    `HasAdjoint.prod_parts` over the adjoint of each input), `foo.arg_xy.HasRevFDerivUpdate_inPlace`, and the
    `HasRevFDeriv`/`HasRevFDerivUpdate` rules. **The choice of the adjoint**: `tape` (launch A by the transpose
    of the local function, `foo.revTape` with `foo.revTape_isSome` by `rfl`, then launch B per input;
    `hasAdjoint_tanRun_tape`), `slots` (launch A by one forward run per slot, then launch B;
    `hasAdjoint_tanRun`), `one` (one launch per input, `pullOne`; `hasAdjoint_tanRun_one`, its `hO` by `rfl`).
    `auto` (the default) takes the cheapest available by `PatternKernel.adjointCosts`; a local function without
    a transpose gets `slots`, never a refusal. Second elaborators of the syntax of `kernel_fwd` and `kernel_rev`
    (they leave a `Kernel.run` to `Fwd/Command.lean`).
  - `Rev/PatternExample.lean` — end to end with checks at `Float64` (finite differences, the dot-product test
    of the pullback against the tangent): stencils on a line (`quad1`, `lap1`, `slope1` under a condition), on a
    matrix `R^[ny, nx]` (`lap2`, `flux2`) and on `R^[nz, ny, nx]` (`lap3`), a P1 mesh energy through a table
    (`p1Energy`), a matrix in ELL form in the vector and the values at once (`ellMul`), a stencil next to an
    own-index input (`react`), two outputs (`grad1`), forward mode alone, the refusals.
  - `Rev/Sweep.lean` — **the sweep of an expression** (reverse mode of one expression in the locals of a
    forward derivative): `Expr.sweepG` (the grammar at active positions: locals with a cotangent, components with
    a literal index, the real operations, `select` transposed to an `if`), `Expr.sweepComps`, `Expr.sweepVal`,
    `RBin.cotL`/`cotR`, the algebra (`RUn.Lemmas.tanVal_mul`, `RBin.Lemmas.cotVal_mul`, `Lemmas.sum_vset_add`,
    `Ty.dotVal`, `Ty.selPart`), `Expr.Lemmas.tan_isZero_of_inactive`, `eval_prim_congr`, `eval_prim_weaken`.
  - `Rev/SweepStmt.lean` — **the transpose of a statement** in continuation-passing style: `Cont` (the program
    of what follows, asked for in the locals where it runs), `Stmt.revC` (lets, assignments with a tape local
    for the old value, `if` on the primal condition, loops with literal bounds unrolled, sequences; `none` for a
    store, a component assignment, a loop with other bounds), `pairS` (the pairing of tangents and cotangents
    over the locals of the source, two maps `mF`, `mR`), `ContSpec`; `Lemmas.sweepG_spec2` (the identity of the
    sweep of an expression), `contSpec_under_dual`/`_keep`, `unroll_spec`, **`Stmt.Lemmas.revC_spec`** (the
    transpose is the adjoint of `Stmt.fwd`; algebra, no smoothness).
  - `Rev/PatternTape.lean`, `Rev/PatternTapeExample.lean` — **launch A by one reverse sweep with a tape**:
    `PatternKernel.tapeStmt` (`K.localStmt.revC …`), `tapeK`, `slotBufTape`; `Lemmas.tapeK_evalAt` (the
    statement and the hypotheses of `slotCot_evalAt`), `read_slotBufTape`, `hasAdjoint_tanRun_tape`;
    `adjointCosts` (the cost model of `kernel_rev`), `oneShapeOk`. Examples: what has a transpose, the tape
    against forward runs at `Float64` (a `select` whose other branch divides by zero), `(adjoint := …)`.
  - `Rev/PatternDiffusionExample.lean` — end to end: a step of nonlinear diffusion on a grid in the state and a
    scalar parameter (broadcast pattern; a function of `κ : R`, composed by `autodiff`), two steps, the three
    adjoints, reverse against forward and finite differences; several outputs as a tuple (`grad1T`).
  - `Rev/PatternTiming.lean` — `timeAdjoints n reps`: the three adjoints of a five- and a nine-point stencil
    timed in the interpreter (run by hand; nothing at build time).
  - `Rev/PatternOne.lean`, `Rev/PatternOneExample.lean` — **the one-launch adjoint**: `oneK` (the work item of a
    source recomputes the cotangent of every slot that reads it, at the item of the slot: `Subst.atItemOf`),
    `pullOne`; `Lemmas.oneK_inPlace`, `getElem_pullOne_sum`, `pullOne_add`, `hasAdjoint_tanRun_one`;
    `kernel_rev … (adjoint := one)`.
  - `Rev/PatternBroadcast.lean`, `Rev/PatternBroadcastExample.lean` — a scalar input: `Rel.broadcast`,
    `AccessPattern.broadcast` (every item reads the one entry of an `R^[1]`), `broadcast_computes_toFin`;
    `diffuse` (a stencil and a scalar coefficient), `autodiff` on a caller with the coefficient a scalar `a : R`.
- `Fwd/RuleExample.lean` — a launch as a primitive of NumLeanAD: `axpyT` (generic in the scalar), its `data_synth`
  rules `axpyT.arg_a0a1a2.HasFwdFDeriv_rule` and, at a constant scalar, `axpyT.arg_a1a2.HasFwdFDeriv_rule` (other
  flags, another derivative program), and the engine's output on functions that call it, pinned; `axpy_independent`,
  `axpyR`, `axpyR.fwd` (one `runAll` launch of the derivative program) and the rule
  `axpyR.arg_a1a2.HasFwdFDeriv_rule`: the same on `Kernel.run`.
- `Fwd/Examples.lean` — the derivative programs of the examples, `Smooth` discharged (`axpy_smooth`,
  `gemmTiled_smooth` with the rule of `fma`, `gemmRegB_smooth` (NumLean's register-blocked product of a batch, every
  shape), `rsqrt_smooth`, `shade_smooth` by the check for the flags), `axpy_hasDerivAt`, `axpy_hasFwdFDeriv` (NumLeanAD's
  `HasFwdFDeriv` on tensors), and runs at `Float64` against exact derivatives.

## `NumLeanAD/` — the engine (the modules below do not use NumLean; nothing enforces it)

- `AD/HasFwdFDeriv/` (imported by `AD/HasFwdFDeriv.lean`) — `Basic.lean`: `HasFwdFDeriv K f f'`, `fwdFDeriv` and the conversions; `Lambda.lean`: `id`, `const`, `comp`, `let`, `pi`, `proj`, `Prod`; `Arith.lean`: `+ − neg • * /`, `x⁻¹`, `x ^ n`, `Real.exp/sin/cos`; `Fold.lean`: `Finset.sum`, `Fin.foldl`; `Uncurry.lean`: the arity lemmas of `autodiff` (`fn_rule_of_uncurried₁` to `₄`, right-nested pairs, turning the uncurried theorem into the rule). All proved.
- `AD/HasRevFDeriv/` (imported by `AD/HasRevFDeriv.lean`) — the same split for `HasRevFDeriv`, `HasRevFDerivUpdate`, `revFDeriv`, `revFDerivUpdate` (`Basic.lean`, with the two conversions; `Lambda.lean`, the lambda and `Prod` rules); `Decomposition.lean` holds the structure behind a part of the variable: `Decomposition K p₁ p₂ q` (an orthogonal `X ≃ X₁ × X₂`, the hypothesis of the two `proj_rule`s, with the lemmas the engine builds its instances from: `fst`, `snd`, `consLive`, `consDead`, `snocLive`, `snocDead`, `prod`, `id`, `mapLive`), `Lens K get set` (`fst`, `snd`, `pair`, `comp`, `compose`, `Lens.step.<proj>`, `lens_prove`), `Reassoc K r r'` (a re-bracketing of a tuple and its inverse: `pushL`, `pushR`, `mapL`, `mapR`, `comp`) and the restrictions `HasRevFDerivUpdate.restrict`, `restrictLens`, `restrict.Prod.fst`/`snd` (a `simple` rule on a projection chain of the variable, applied at the component; found by name).
- `AD/HasVecFwdFDeriv/` (imported by `AD/HasVecFwdFDeriv.lean`) — vectorized forward mode
  (`ai/notes/vectorized_ad.md`): `Basic.lean`: `VecTangent K I X XI` (a batch of tangents read by
  columns, `XI` the `outParam`; `ofCols`), `VecSpread` (the outer product of a scalar batch with a
  vector), `HasVecFwdFDeriv K I f f'` (`col (f' x dX).2 i = fderiv f x (col dX i)`), `vecFwdFDeriv`,
  `HasVecFwdFDeriv.of_fwd`; `Lambda.lean`: `id`, `const`, `comp`, `let`, `Prod`, `+ - neg • * / ⁻¹ ^`,
  `if`, `dite`; `Uncurry.lean`: the arity lemmas of `autodiff (rules := vfwd)`; `Fold.lean`:
  `Fin.foldl`; `Rev.lean`: `vecRevFDeriv` through `revFDeriv` (one forward pass, the pullback per
  cotangent).
- `AD/Monad/Fwd.lean` — forward mode of monadic functions (`ai/notes/monadic_ad.md`):
  `FwdFDerivMonad K m m'` (`HasFwdFDerivM`, `pure`, `comp`, `bind` with a joint continuation),
  instances `Id`, `StateT` (nesting; `get`, `set`, `run` rules), `ReaderT` (`read`).
- `AD/Monad/Rev.lean` — reverse mode of monadic functions: `RevFDerivMonad K m m'`
  (`HasRevFDerivM f f'`, `f' : X → m' (Y × (Y → m' X))`), instances `Id`, `StateT` (the pullback's
  state the state's cotangent; `get`, `set`, `run` rules), `ReaderT` (through its lift to `StateT`;
  `read`, `run`); `AD/Monad/Tape.lean` — `HasRevFDerivTapeM` (the closure relation of the recombined
  forward pass and tape), the `pure`/`comp`/`bind` and `StateT` `get`/`set` tape rules.
- `AD/Monad/Ref.lean` — differentiable references: the interface `MonadRefOf ρ α m`, the model (a
  store `Fin n → α` in `StateT`, writes `Function.update`, `updateCLM` and its adjoint), the forward
  and reverse `getRef`/`setRef` rules, the `IO` instances `Refs` and `DiffRefs`.
- `Data/Sparse/Batch.lean` — `SparseRep n X` (sorted `(direction, value)` entries, `merge`, `map`,
  `toFun` the batch denoted) and `SparseBatch n X` (the batch type, a `def`), its `BatchOps`, `SMul`,
  `VecTangent K (SparseDir n) X` and `VecSpread` instances.
- `Data/Sparse/Vector.lean` — `SparseVector R n` (increasing indices, values), a prototype for
  NumLean (`ai/notes/sparse.md`).
- `AD/Tape/Basic.lean` — `HasRevFDerivTape K f τ fP fB` (reverse mode with an explicit tape: `fP` returns the value and the tape, `fB : τ → Y → X` the shared backward pass; the closure relation on the recombined pair, the tape type an output), `HasRevFDerivTapeUpdate`, the conversions and the tape forms of the lambda and arithmetic rules with their tapes (`ai/notes/tape_reverse_mode.md`); `AD/Tape/Stack.lean` — `TapeStack τ n S` (`Unit`, products) and the tape rule of `Fin.foldl` (forward `set` at `i`, backward `Fin.foldr` reading `get`), proved by induction on a prefix of the fold; `AD/Tape/Vector.lean` — `TapeStack.vector`, the stack by reference (`Vector τ n`, no copy), a definition selected with `letI`, and `Zero (Vector τ n)`.
- `Analysis/IsContinuousLinearMap.lean` — `IsContinuousLinearMap R f` with its `fun_prop` rules, the side condition of `proj_rule`.
- `Meta/Notation/LetPrime.lean` — `let' (x, y) := v` as projections, the shape of every witness.
- `Data/Nat/RecOn.lean` — `natRecOn`, compiled recursion on `Nat`, the program of a recursive `autodiff` primitive.
- `Mathlib/AdjointSpace/Basic.lean` — `AdjointSpace 𝕜 E` (an inner product up to norm equivalence), its `Prod` and `Pi` instances, `WithLp 2` bridge, inner-product lemmas (`inner_add_left'`, `sum_inner'`, `pi_inner_apply'`, …).
- `Mathlib/AdjointSpace/Adjoint.lean` — `HasAdjoint 𝕜 f f'`, `adjoint`, the adjoint calculus (`comp`, `prodMk`, `add`, `smul_left`, `sum`, …), `HasAdjoint.clm` (the adjoint of a continuous linear map is continuous), `toContinuousLinearMap` (finite dimension).
- `Mathlib/Analysis/BoundedBilinear.lean` — a bilinear map out of finite-dimensional spaces is `IsBoundedBilinearMap`.
- `Mathlib/Data/Fin/Foldl.lean` — `Fin.foldl` of an addition is `init + ∑`.
- `Meta/Tactic/DataSynth/Attr.lean` — `@[data_synth]`: relations, rules, priority and selection order.
- `Meta/Tactic/DataSynth/Rule.lean` — rule compilation: kinds, the `Sym` pattern over the body, the key; slots with binders (`∀ i`), packed (the folds) and binders-first (`dite`).
- `Meta/Tactic/DataSynth/Fwd.lean` — the forward engine (`synthFwd`), the node machinery both engines share (rule instances, `comp` and the restriction to a component of a projection chain), `data_synth.debugMatch`.
- `Meta/Tactic/DataSynth/Rev.lean` — the reverse engine (`synthRev`), everything in `HasRevFDerivUpdate`; `shareLets`, the values used more than once let-bound before the telescope (E16); `Layout`, the bracketing of a let level's context as a tree (a new entry pushed down into the smaller component from the fourth on, `nextLayout`), so that an entry is reached in logarithmic depth.
- `Meta/Tactic/DataSynth/Close.lean` — closing a mixed lambda/let telescope in one pass; a proof telescope split (`split := true`): the data its last equation's statement mentions first, the rest in an inner block `@id T …`, so that the kernel removes no dead let from a large type.
- `Meta/Tactic/DataSynth/Struct.lean` — `@[data_synth_struct]`: the structures the engine sees through as it does `Prod` (a virtual constructor value, a projection chain, the lemmas `<rel>.restrict.<proj>` and `Lens.step.<proj>` found by name); `Prod` and `MProd` are registered, `derive_ad_structure` registers its structure.
- `Meta/Tactic/DataSynth/Emit.lean` — the smart constructor: sharing, dead bindings, tuple splitting.
- `Meta/Tactic/DataSynth/HoistProj.lean` — `hoistProjections`, run on every `autodiff` program (`addDefinition`): in each `let` telescope the projections (chains) of a variable used only through projection `let`s move to right after its binding, so that the tuple dies before a component is updated in place (a pullback updating `dxy.1` before projecting `dxy.2` copied the tensor, `performance_2026-11-17.md` F3). Definitionally equal.
- `Meta/Tactic/DataSynth/SimpAttr.lean`, `Meta/Tactic/DataSynth/Simp.lean` — the attributes `@[data_synth_simp]` and `@[data_synth_disch]`; the propositional tier applied on emit.
- `Meta/Tactic/DataSynth/Discharge.lean` — the side conditions: `Discharger := Expr → SymM (Option Expr)`, `defaultDischarger` (a hypothesis of the context, then `Sym.simp` with the `@[data_synth_disch]` set of numeral facts, then `decide` on a closed decidable condition (`2 < 3`, a read's bound), then the user's tactic through `Discharger.ofTactic`), `trace.data_synth.discharge`.
- `Meta/Tactic/DataSynth/Memo.lean` — `withMemo`/`memoized`: inside a scope (`autodiff`, one per primitive) a derivation is kept by its goal with its proof as an auxiliary theorem, so that the program's simproc and the theorem's `data_synth` share one synthesis and one kernel check; `trace.data_synth.memo`.
- `Meta/Tactic/DataSynth/Simproc.lean` — `fwdFDeriv_simproc`, `revFDeriv_simproc`, `revFDerivUpdate_simproc` (the default discharger, `simp`'s own as its last stage).
- `Meta/Tactic/DataSynth/Elab.lean` — the `data_synth` tactic (`(disch := tac)` added to the default discharger), `data_synth.check`; the term `data_synth% (R … f)`, the synthesized output (the program of a sparse batch, where `vecFwdFDeriv` does not apply).
- `Meta/Tactic/Assuming.lean` — `assuming [insts] (_ : RCLike R := rclikeOfOps R) in e rewrite_by conv`: elaborate under assumed instances (the term at precedence 2, above NumLean's trailing `rewrite_by`), then check and normalize the result free of them; `elabInContext`, the same over a context that is already open (`autodiff`).

## `NumLeanAD/Rules/NumLean/` — the rules for `Tensor`

- `Basic.lean` — `R^[n]` in the analytic hierarchy at a generic lawful real scalar through `rclikeOfRCOps R`; pins of the instances at `R` and at `ℝ`; `starOfRCOps`, `Star K` from the operations ahead of Mathlib's path (G34).
- `Dot.lean` — `dot`: the pattern of every Tensor rule (component classes, `letI := rclikeOfOps R`, `fn` form, bilinear proof); `dot_zero_left/right` `@[data_synth_simp]` (the zero laws of the products, here and in the three files below, belong in NumLean: G30).
- `MatVecMul.lean` — `A *ᵥ x`; `Tensor.finiteDimensional`, `inner_eq_sum`, the bounded-bilinear route.
- `VecMatMul.lean` — `x *ᵥ A`.
- `MatMul.lean` — `A *ᵥ B` over `R^[n, m]`, `R^[m, k]`; transposes as `ofFn`.
- `LogSumExp.lean` — `sumExp`, `logSumExp` (gradient `softmax`), the scalar transport `hasDerivAt_of_toReal`, `has*FDeriv_comp_grad` for any scalar function of a tensor.
- `VecFwd.lean` — vectorized forward mode on `Tensor`: the batches `R^[M]`, `R^[J, M]`, the rules of
  `dot`, `x[i]`, `ofFn`, `exp`/`sin`/`cos`/`sqrt`/`log`, `*ᵥ` (per column), `•` of a tensor, the
  `for_all_fast` loop; `col`/`ofCols`/`spread` as `ops_simp`.
- `TensorOps.lean` — `•` at a real scalar (`HSMul.hSMul.arg_*.<Relation>_tensor_rule`, priority 1100), `Axpy.axpy`, `reindex`, `reshape`; which generic rules apply as they are.
- `GetElem.lean` — `x[i]` at any index type (one-hot adjoint, `set` update).
- `Set.lean` — `x.set i v` (`fn` form, premises on `x` and `v`): forward `dx.set i dv`, pullback `(dz.set i 0, dz[i])` (the entry goes to the value and is cleared, in place when the cotangent is unshared); `setLM`/`setL`, `hasAdjoint_set`. A loop of `set`s writes a slice in place (lstm's `writeLayer`).
- `OfFn.lean` — `Tensor.ofFn` in the `pi_rule`'s shape; the reverse rules store the entries' `(value, pullback)` pairs once in a `Vector` (`ydf`), read by the value tensor and the pullback's fold, so an entry's forward pass is not recomputed in the backward pass; `ofFnCLM` (`ofFn` as a continuous linear map) and `hasAdjoint_ofFn` (adjoint `dy ↦ (dy[i])ᵢ`).
- `Replicate.lean` — `Tensor.replicate` (the constant tensor) as `simple` rules; `replicateCLM`, `hasAdjoint_replicate` (the sum of the entries as `dy.dot (replicate 1)`).
- `RealFun.lean` — `ROps.exp`, `ROps.log`, `ROps.sqrt`.
- `Trig.lean` — `ROps.sin`, `ROps.cos`, `ROps.tanh` (`Real.hasDerivAt_tanh'`).
- `Domain.lean` — `Scalar.ne_zero_of_pos`, `Scalar.sqrt_ne_zero_of_pos`: the side conditions of the division and `sqrt` rules from a positivity hypothesis on the data (`autodiff … (assuming := (h : ∀ rot, 0 < rot.dot rot)) (disch := …)`, the hypotheses form of E14).
- `VecFwdSparse.lean` — vectorized forward mode over a sparse batch (`SparseDir n`): the instances at
  `R` and `R^[I]`, `x[i]`, `exp`/`sin`/`cos`/`sqrt`/`log`, `dot`/`*ᵥ`/`•` (one bilinear lemma: the
  merge of two maps), `ofFn` (`SparseBatch.stack`, the union of the entries' directions), the
  `for_all_fast` loop; the `ops_simp` forms of the operations and the zero laws on emit.
- `Ite.lean` — `if c then f x else g x` with `c` independent of `x` (Mathlib-generic, pair shape); `dite` with the branches under the proof binder (a binders-first slot, `Rule.slotFirst`).
- `MProd.lean` — `MProd α β` (the state of a `for_all_fast` loop with several mutable variables) in the analytic hierarchy: the componentwise operations, `AddCommGroup`/`Module`/`NormedAddCommGroup`/`NormedSpace`/`AdjointSpace` along `toProd` (a linear isometry equivalence to `α × β`), the `MProd.mk`/`fst`/`snd` rules mirroring the `Prod` ones, and the two-variable loop as `forAllInAcc` (`@[for_all_simp] forAllIn'_mprod2_eq_forAllInAcc`).
- `ForAllIn.lean` — `for_all_fast` loops: `forAllInAcc` (NumLean's `ForAllIn'.forAllIn'` over a native range `Std.Rco α` with the accumulator first, the engine's packed-slot shape), its three rules in the `Fin.foldl` shape with the membership proof a binder of the premise, the `@[for_all_simp]` set (the `do` block's `Id` wrappers, `forAllIn'` as `forAllInAcc`, a `Nat`-indexed read as a `Fin` read) and `finOfMem`; proved through `forAllInAcc_eq_fin_foldl` (NumLean's `foldRcoNativeLoop_eq_foldl`).
- `Scalar.lean` — `conj_eq_self`, the `ops_simp` lemmas, `Scalar.hasDerivAt_of_toReal` and the scalar derivatives at a lawful real scalar.
- `SimpAttr.lean` — `@[ops_simp]`, the normalization simp set; `@[for_all_simp]`, a `for_all_fast` block to the shape of the `forAllInAcc` rules.
- `Tape/Stack.lean` — the dense `TapeStack` instance `τ ↦ Tensor τ (Fin n)` (`R^[n]`, the stacked tensors) through `Tensor.set`/`getElem`; `Tape/Rules.lean` — the tape forms of `getElem` (`Unit`), `dot` (the operands) and the `for_all_fast` loop over `0...n` (`forAllInAcc_zero_range_eq_fin_foldl`, the backward loop at the reversed index).

- `SmallTensor/Basic.lean` — NumLean's `SmallTensor R s` (fixed shape, unrolled at `Float64`) in the analytic hierarchy at an `RCLike R`: the inner product pulled back from `EuclideanSpace R (FinHTuple s)` along `linearEquivFun` (`core`), `NormedAddCommGroup`, `InnerProductSpace`, `FiniteDimensional`, `AdjointSpace` through the generic instance; `inner_eq_dot`; at `letI := rclikeOfOps R` NumLean's `+`, `•` are the module's (pinned). NumLean's own `Inner R (SmallTensor R h(n))` (`dot`) is not definitionally the hierarchy's: lemmas name `instInnerOfAdjointSpace`.
- `SmallTensor/Rules.lean` — the rules of small vectors: `SmallTensor.ofFn1` (`⊞ i => …`, `pi_rule` shape), reads at a `Nat` index (bound a side condition) and at a `Fin` index, `dot`, `cross₃` (bounded bilinear, through Mathlib's `⨯₃`), `•` by a varying scalar with `dot` in the pullback (priority 1100); forward, closure and accumulating forms. `normed_zero_add`/`normed_add_zero` (`@[data_synth_simp]`): `0 + x` at the instance paths of the generic rules. `Fin.is_lt` is `@[data_synth_disch]`. `autodiff` accepts `SmallTensor` arguments (`isModuleType`). Used by `ba` (`Ba.lean`).

## `NumLeanAD/Meta/` — the NumLean-aware metaprograms

- `Deriving/ProdEquiv.lean` — `ProdEquiv K S P`: a structure as its product of fields; the Mathlib tier of `S` (`addCommGroup`, `module`, `normedAddCommGroup`, `normedSpace`, `innerProductSpace`, inner product the sum of the fields', `L₂` norm) and the transport lemmas (`has*_toFun`/`_invFun`, `hasRevFDerivUpdate_of_hasRevFDeriv`).
- `Deriving/Structure.lean` — `derive_ad_structure S (scalar := R)`: generates the Ops-tier instances, `S.prodEquiv` (built here, not NumLean's proxy equivalence: G26), the Mathlib instances and the `@[data_synth]` rules of the projections and the constructor (`ai/notes/derive_ad_structure.md`).
- `Autodiff.lean` — `@[autodiff x y]` and the command `autodiff foo in x y`: a user function as an AD
  primitive (the programs `foo.revDeriv`, `foo.fwdDeriv` with `foo`'s binders, the uncurried
  theorems by `data_synth`, the `@[data_synth]` `fn` rules with one premise per named argument, the
  programs `@[inline]` for the compiler and made irreducible once their rules are registered; one
  context per primitive, with the scalar's `RCLike` one let-bound local instance, for every program,
  statement and proof, under `DataSynth.withMemo`; `(conv := …)`, `(disch := …)`,
  `(assuming := …)`, `(rules := rev fwd tape vfwd svfwd)`, `(reducible := true)`, `(unsafe := true)`; `tape`:
  `foo.Tape`, `foo.revDerivPrimal`, `foo.revDerivPullback`; for one named argument also
  `foo.revDerivUpdate` and its `simple` rule, E17; structural recursion on `Nat` by induction).
- `Autodiff.lean`'s `(rules := vfwd)`: `foo.vecFwdDeriv` under a batch index `M`; several named arguments also get `foo.revDerivUpdate` over the tuple, `foo.uncurried` and the tuple's `simple` rule, which the engine applies through a lens of disjoint projection chains (`HasRevFDerivUpdate.restrictLens`, E17).
- `Notation/Deriv.lean` — `set_default_scalar K`; `∂`, `∂>`, `<∂`, `∇` (old SciLean's notation, lambda-like binders, several variables as one of the product) and `∂>!`, `<∂!`, `∇!` (`rewrite_by autodiff`, the conv tactic); `assuming lawful R in …`; the scalar's view (`RCLike` instance, lawful classes in context: `letI := rclikeOfOps K`, operations only: the `!` forms under `assuming lawful`).

## `Tests/NumLeanADNumLeanTests/`

- `FiniteDifference.lean` — `fdGrad`, `fdDeriv`, `maxAbsDiff` at `Float64`; `DataSynthTrace.lean` — `data_synth_trace`, `data_synth` followed by the synthesized function as a message.
- `<Op>RuleTest.lean` — the engine applied to `<Op>` at a generic `R`: one `#guard_msgs` pin of the raw output (`data_synth_trace`) per file, the normalized outputs pinned as equalities closed by `revFDeriv_simproc`/`fwdFDeriv_simproc` (with `ops_simp` where the scalar tier shows): `Dot`, `MatVecMul`, `VecMatMul`, `MatMul`, `LogSumExp`, `TensorOps`, `GetElem`, `RealFun`, `Trig`,
  `Ite`, `Scalar`, `OfFn`, `Replicate`, `Set`, `ForAllIn` (a `for_all_fast` sum and a two-variable
  `MProd` loop, `for_all_simp` first).
- `<Op>Test.lean` — the pullback extracted with `assuming` as an Ops-tier program, pinned by `rfl`, run at `Float64` against the exact gradient and central finite differences: `Dot`, `MatVecMul`, `VecMatMul`, `MatMul`, `LogSumExp`, `TensorOps`, `Replicate`, `Trig`,
  `RealFun` (the scalar domain `R` itself), `Ite` (tensor branches, E3), `Set` (a write of a
  value depending on the tensor, then a contraction), `ForAllIn` (a
  `for_all_fast` sum of squares and a two-variable sum-plus-product, the closure-form tapes pinned
  by `rfl`).
- `Vector3Test.lean`, `ParticleTest.lean` — `derive_ad_structure` on `Vector3 (R : Type)` (the scalar a parameter) and `Particle (X : Type)` (a fresh scalar, `X := R^[3]` at the test): pins of the generated names, the two tiers' coincidence by `rfl`, the engine's output, the `assuming`-extracted program at `Float64`.
- `TapePrograms.lean` — the hand-written tape-form gradients `gradientTape`/`gradientTapeAcc` (`llsq`) and `rk4StepP`/`rk4StepB`/`odeGradientTape` (`ode`, five stacked tensors per step through `TapeStack`), in the shape of the tape rules; `TapeTest.lean` — them at `Float64` against `Llsq.gradient`/`Ode.gradient` and the reference files.
- `TapeKMeans.lean` (`kmeans`, the point tape `v_i`, by copy and by reference; `lse`, the input by reference), `TapeGmm.lean` (`gmm`, the point tape `R^[k+1] × (R^[d]^[k+1])²`, the prior's rows, `exp q` by reference), `TapeLstm.lean` (`lstm`, the layer tape as four slabs, the step's four vectors and loss scalar; one pass through the layers or the closure form's two) — the tape-form gradients of the other evals; `TapeEvalsTest.lean` — them at `Float64` against the engine's programs and the reference files.
- `SmallTensorRuleTest.lean` — the `SmallTensor` rules through the engine (one raw output pinned); `SmallTensorTest.lean` — two pullbacks of small-vector functions extracted with `assuming` and run at `Float64` against the exact gradient and central differences.
- `AutodiffTest.lean` — `autodiff` end to end: the generated programs and rules pinned, the rules
  applied inside a bigger function (`data_synth_trace`), the extracted gradient at `Float64`, the
  rejections.

## `Tests/NumLeanADTests/` — the engine's tests

- `DataSynth/RuleTest.lean` — rule compilation: kinds, patterns, sample matches.
- `DataSynth/FwdTest.lean`, `DataSynth/RevTest.lean` — the two engines on first-order bodies, let telescopes, the proof's shape, scaling.
- `DataSynth/HoistProjTest.lean` — `hoistProjections` on small terms (moved, kept, chains, inside a fold).
- `DataSynth/CloseTest.lean`, `DataSynth/EmitTest.lean`, `DataSynth/Oracle.lean` — telescope closing, normalization on emit, the pure reference for let normalization.
- `DataSynth/KernelScalingTest.lean` — the kernel's cost of the engine's proofs grows linearly: the heartbeats of the check at 128 nodes against 64, and of every equation of a proof on its own at depth 96 against 24 (deterministic, load-independent).
- `DataSynth/SimpTest.lean`, `DataSynth/SimpFixturesTest.lean` — the propositional tier and its user-level fixtures.
- `DataSynth/SimprocTest.lean` — the simproc form.
- `DataSynth/ElabTest.lean` — the `data_synth` tactic.
- `DataSynth/LocalHypTest.lean` — local hypotheses of the relations.
- `DataSynth/PortedTest.lean` — SciLean's `data_synth` tests, ported.
- `DataSynth/RevFixturesTest.lean` — user-level fixtures of reverse mode.
- `DataSynth/LLSQTest.lean` — GradBench's `llsq` at `m = 4`, end to end.
- `AssumingTest.lean` — `assuming … in … rewrite_by …` with plain Mathlib instances.
- `Sparse/BatchTest.lean` — the merge at `Float`, vectorized forward mode on a sparse batch.
- `Monad/RefTest.lean` — a program over `MonadRefOf`: its forward and reverse derivatives proved in
  the model, the derivative programs run in `IO` on `Float` (tangent and cotangent references).
- `Naive.lean`, `NaiveTest.lean` — the naive reference synthesizer.
- `SilentSorry.lean` — `silent_sorry` (`silentSorry`, an axiom): `sorry` without the warning, for
  the side conditions a test is not about (`silentSides` in `FwdTest`/`RevTest`, `simp (disch :=
  silent_sorry)` in `RealFun*Test`); tests only, never imported by the engine or the rules.
- `Bench/Generators.lean`, `Bench/Harness.lean`, `Bench/Synthesizers.lean`, `Bench/GeneratorsTest.lean` — benchmark inputs, the timing harness, the registry of synthesizers.
- `Spike/FinalPass.lean`, `Spike/FunVars.lean`, `Spike/Packing.lean`, `Spike/Rev.lean` (each with a `*Test.lean`) — design spikes kept as records: one final simplification pass, function variables, packing, reverse mode over packed contexts.

## `Benchmarks/NumLeanADGradBench/` — the primals

- `Common.lean` — the shared surface (`sum`, index helpers) of the primals; `Json.lean` — GradBench inputs as `Float64` tensors.
- `Hello.lean`, `Llsq.lean`, `Lse.lean`, `Det.lean`, `Ode.lean`, `KMeans.lean`, `Gmm.lean`, `Lstm.lean`, `Ba.lean`, `Ht.lean`, `Particle.lean`, `Saddle.lean` — one eval each, generic over `[RealModelOps R Rs]`; `GradientDescent.lean` — the solver of `particle` and `saddle`.
- `Tests/NumLeanADGradBenchTests/Common.lean`, `<Eval>Test.lean` — the reference checks at `Float64` (`#guard_msgs`).
- `Benchmarks/NumLeanADGradBenchTool.lean`, `Benchmarks/NumLeanADGradBenchTime.lean` — the tool and the timing executable.

## `Benchmarks/`, `Benchmarks/scripts/`, `.github/`

- `Benchmarks/RESULTS.md` — engine benchmark sections (`## <name>`), written by the scripts; `Benchmarks/GRADBENCH.md` — one table per GradBench eval.
- `Benchmarks/Run.lean` — the benchmark driver; `Profile.lean` — where the time of one cell goes; `RevProf.lean` — kernel-only decomposition of the reverse spike's proof; `scilean/LLSQ.lean` — `llsq` through SciLean's `data_synth`, for the side-by-side.
- `Benchmarks/gradbench/reference/*.json` — GradBench reference outputs, one file per eval and size.
- `Benchmarks/scripts/gradbench_messages.py` (a GradBench log's `evaluate` messages, one file each), `gradbench-time --message FILE --reps N` (one message computed `N` times, the result not encoded), `Benchmarks/scripts/gradbench_ab.py` (A/B of two `gradbench-time` binaries on a suite of messages, interleaved, pinned), `gradbench_replay.py` (a log's evaluations replayed against a tool binary through the protocol), `gradbench_site.py` + `gradbench_site.html` (a local results page from GradBench logs, several tools against the last), `update_pins.py` (`#guard_msgs` docstrings updated from a build log's diffs), `prof/sampler.c` + `prof/symbolize.py` (an `LD_PRELOAD` `SIGPROF` sampler, for when `perf` is not permitted).
- `Benchmarks/scripts/bench.sh` — build, run the driver, update `RESULTS.md`; `Benchmarks/scripts/ab.sh` — A/B against an older commit, interleaved on one quiet machine; `Benchmarks/scripts/merge_results.sh` — merge sections into `RESULTS.md`; `Benchmarks/scripts/example_llsq.sh`, `Benchmarks/scripts/scilean_llsq.sh` — the `llsq` example side by side with SciLean; `Benchmarks/scripts/gradbench_reference.py` — the reference outputs from GradBench's tools; `Benchmarks/scripts/gradbench_run.py` — run the `gradbench` executable on an eval; `Benchmarks/scripts/gradbench_manual_time.py` — time GradBench's C++ `tools/manual` binaries on the reference inputs, for comparison with `gradbench-time`.
- `.github/workflows/lean_action_ci.yml` — CI: the default targets.

## `ai/notes/`

- `numlean_ad_rules.md` — the design of the Tensor rules: generic `R`, `rclikeOfRCOps`, `assuming`, the instance normalization, the `dot` test.
- `numlean_gaps.md` — NumLean gaps met by the rules and the primals (what, where, proposed signature) and the engine limits met by the rules.
- `vectorized_ad.md`, `sparse.md`, `monadic_ad.md` — the explorations of 2026-11-06: vectorized
  forward and reverse mode, sparse tangents, monadic differentiation (status, design, next steps).
- `performance_2026-11-17.md` — where the time goes against GradBench's `manual` at the default sizes (summary first): `Nat` offsets of product indices (NumLean), small tensors (`SmallTensor` AD, ba), gmm's `qTimesX` and the tuple projections (`HoistProj`), the experiments kept and reverted, the GradBench runs; `numlean_index_offset_brief.md` — the brief for NumLean's machine-word offsets (`FinIndexBench`).
- `engine_review.md` — the review of 2026-11-10: why the kernel's check of a reverse proof was quadratic and where the elaboration of the primals went, the remedies taken (measured before and after) and those left.
- `performance.md` — where the time of the primals and derivatives goes against GradBench's C++ (the generated C, the programs, the causes ranked, the plan).
- `derive_ad_structure.md` — the AD support of a structure: the two tiers, the product equivalence, the generated rules, the command's syntax, limits.
- `tape_reverse_mode.md` — reverse mode with an explicit tape (`HasRevFDerivTape`): the relation, the rules' tapes, `TapeStack`, the measurement against the closure form (`tapebench`), what the engine would need, the recommendation.
- `autodiff_command.md` — `autodiff foo in x y`: syntax, what is generated, the assumption invariant, the rule shape, the planned attribute and tape forms, the limits met.
- `domain_restricted_ad.md` — derivatives restricted to a domain (`HasRevFDerivOn K D f f'`): rules carrying their domain, the `ite` on a value condition, what `autodiff` would expose, the engine changes and cost; the hypotheses form of ba and ht as its special case. Not implemented.
- `gradbench_tool.md` — the GradBench tool, its shim and the decisions behind the primals.
- `kernel_reverse_design.md` — reverse mode of work-group programs: the decisions (the adjoint identity as the
  contract, access patterns outside the IR, two launches or one), the state (own index; the split form with
  `shiftT`; **the fused form of 2026-11-21: `PatternKernel`, launch A and launch B, what is not done**; the tape and
  the choice of the adjoint; **the derivatives on the GPU through NumLeanOpenCL (2026-11-23): results, launches,
  timings**).
- `numleankernel_requests.md`, `numleankernel_reverse_requests.md` — what the AD of kernels asks of NumLean's
  kernel language: forward mode; reverse mode N1 to N5 (delivered on NumLean's `kernel-port`) and N6 (after
  their first use: a pattern in a larger signature, patterns on flat tensors, a tree at an item of another
  launch, a per-element kernel in place).
- `overnight_decisions.md`, `overnight_report.md` — the overnight run: choices with reasons, the running report.
- `data_synth_fast_plan.md` — the plan of the fast `data_synth` (the engine in the tree); `data_synth_symm_plan.md` — the plan of the `SymM`-based design, kept as a record; `data_synth_retention.md` — baseline and retention inventory.
- `HasFwdDeriv.md`, `FwdDerivTacticPlan.md`, `FwdDerivTacticPlanNew.md`, `FwdDerivSymMRedesign.md`, `FwdDerivBenchmarks.md` — the forward-derivative design records and benchmarks that preceded the engine.
- `lean_sym_simp_tohave_bug.md` — a Lean bug report draft (`Sym.simp` on `have` telescopes); `DataSynthSymmProbe.lean` — its probe.
- `ai/data-synth-symm-4.34.1-investigation.md` — the source investigation of `SymM` behind the engine.

## How to work here

- Build: `lake build` (the default targets: the library and the two test libraries, the engine's
  and the Tensor rules'),
  `lake build NumLeanADGradBench` (the primals), `lake build NumLeanADGradBenchTests` (the
  reference checks at `Float64`), `lake build gradbench gradbench-time` (the executables),
  `lake build NumLeanADKernelDevice` (the device checks; needs an OpenCL device), `lake build kernelDeviceBench`.
  The checkout of NumLeanOpenCL in `.lake/packages/NumLeanOpenCL` may be a `git clone --shared` of a local
  checkout at the pinned commit with its `.lake/build` copied (`cp -a --reflink=auto`): Lake accepts the build
  when NumLean is the same commit, so nothing of NumLeanOpenCL is rebuilt.
- Never build Mathlib: `lake exe cache get` first; never `lake clean`.
- Never edit NumLean (`.lake/packages/NumLean`): a missing or awkward thing goes to
  `ai/notes/numlean_gaps.md` (what, where hit, proposed signature); a general Mathlib fact goes to
  `NumLeanAD/Mathlib/`.
- Rules are proved; no `axiom`, no `native_decide`; a statement believed false stays `sorry` with a
  `-- FALSE/INCOMPLETE: <why>` comment, never patched silently. A side condition the engine cannot
  discharge fails the rule; `set_option data_synth.sorrySides true` (exploration only) closes it
  with `sorry`; a test that is not about it closes it with `silent_sorry` (`Tests/NumLeanADTests/SilentSorry.lean`),
  so the build stays silent.
- Derivatives use NumLean's kernels (`dot`, `axpy`, `matVecMul`, …), never hand-written numeric
  loops; `R^[n, m]` and `x[i, j]`, never flat indices by hand.
- Timings (`Benchmarks/scripts/bench.sh`, `gradbench-time`) run on a quiet machine, pinned, with the machine
  recorded; a loaded number is never presented as a result.
- Every Tensor rule has a `<Op>RuleTest.lean` (pinned engine output) and a `<Op>Test.lean`
  (`assuming`-extracted program at `Float64` against finite differences).
