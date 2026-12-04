# Reverse mode of work-group programs: design, before any code

Written 2026-11-24 on `exp/kernel-ad`; the state sections below record what was built since (latest: 2026-11-23,
the derivatives on the GPU). Forward mode is done (`NumLeanADKernel/Fwd/`,
the command `kernel_fwd`); this note says what reverse mode has to decide and what I recommend.

## Decisions of the owner (2026-11-24), which replace parts of what follows

* **No by-hand route** ("writing it by hand is not interesting"): D2's `kernel_rev … (adjoint := …) (identity := …)`
  is dropped as a goal.
* **A kernel that supports reverse mode declares its access patterns** in a rigid way, so that they can be
  transposed into deterministic gathers. The patterns are **outside the IR and user-extensible**: a family of
  access patterns with their transposes (`Rel` with IR index maps), and library families (the tiled product) that
  declare which member is their transpose.
* The kernel is then *pattern + local function*; reverse mode differentiates the local function only, and
  assembles the adjoint as **two launches (slot buffer, then a generic transposed gather) or one launch
  (recomputing the neighbours)**. Both are to be tried.
* Order: own index and scalar parameters first, then stencil shifts, then tables.
* What this needs from NumLeanKernel: `ai/notes/numleankernel_reverse_requests.md` (no new IR constructor).

D1 (the adjoint identity as the contract), D4 (recompute the primal) and D5 (the pullback accumulates) stand.

## State (2026-11-24, later)

Done, for the own-index pattern and one tensor argument: the contract and its proof (`Rev/Local.lean`,
`Rev/Diagonal.lean`, `Rev/Map.lean`) and the command `kernel_rev` (`Rev/Example.lean`). The pattern is recognised
on the derivative program by a check (`WKernel.localAt`), so the existing programs (`axpy`, `rsqrt`) need no new
front end. The derivative of such a launch is diagonal, hence its own adjoint: the pullback at `w` is one launch
of the derivative program with `w` in the place of the tangent input (`hasRevFDeriv_of_local_self`); device =
host in `Tests/NumLeanADKernelDevice/Launch.lean`. No adjoint program is needed for this pattern. Several
arguments and scalar parameters are done (`Rev/Parts.lean`): the pullback of the tensor `x_b` is the tangent with
`w` in the place of `dx_b` and zero elsewhere, the pullback of a scalar is the tangent in the direction `1` dotted
with `w`; that is **one launch of the derivative program per named argument**. One adjoint program with an
output per argument would do it in one launch. Not done: that program. The patterns with slots: the next
section (the fused form), and the split form after it.

## State (2026-11-21, on NumLean `kernel-port` at `76eecb4c`): the fused form, two launches

Done, for **one tensor read through an access pattern, one output**: the kernel is *pattern + local function*
(`PatternKernel`, `Rev/Pattern.lean`), and the two-launch scheme of the owner's decision is built and proved for
**every pattern with `AccessPattern.Computes`** (NumLean's N3), the identity, the grid shifts and the tables
among them.

* **The kernel.** `PatternKernel` has the parameters and buffers that are not differentiated, the pattern, and
  the local function: the body of a per-element kernel whose first parameter is the small array of the slot
  values (`kernel% (v : real[3]) … => …`, N4 in the form "the slots are a parameter"). The differentiated tensor
  is not in its signature, so the local function cannot read it past the pattern.
* **The forward launch** (`PatternKernel.run`, `K.forward`): one per-element launch, the item loads its slots
  (zero for nothing and beyond its number of slots) and runs the local function. This is the fused forward
  launch that the split form of 2026-11-25 lacked.
* **Launch A** (`K.slotCot`, `PatternKernel.slotBuf`): a per-element kernel with a small array as its element:
  the item `i` loads its slots once and returns the cotangents of its slots; the flat storage of the launch is the
  slot buffer, `i * slots + k`. **The local function is not differentiated in reverse**: its statement is
  differentiated by forward mode (`Stmt.fwd`, with nothing of the signature active and the slot values a local),
  and launch A runs that derivative statement once per slot, in the direction `w[i]` at the slot. Over the reals
  this is the cotangent of the slot (the derivative is linear); the proof is `Stmt.fwd_correct` for the family
  of runs over the slot values and the uniqueness of the derivative (`Lemmas.slotCot_evalAt`). So D4 (recompute
  the primal) holds, and no tape and no reverse transformation of the IR exist. Cost per item: one load per
  slot, and `slots` runs of the derivative statement (a reverse sweep would be one).
* **Launch B** (`K.gatherT`, `PatternKernel.pullback`): a store kernel, the item `j` stores
  `dx[j] + ∑ a[bwd(j, k')]` at `j`, by `StoreKernel.runInPlace` into the buffer of `dx` (N1). Independence and
  the in-place proposition are proved once for every pattern (`gatherT_independent`, `gatherT_inPlace`): the
  pattern loads the buffers of the kernel, which are behind `a` and `dx`.
* **The theorem** (`Rev/PatternRev.lean`): `hasRevFDeriv_run` and `hasRevFDerivUpdate_run` (D5: the pullback
  accumulates, here in place), over a scalar with the lawful classes, under `K.closed` (a check), `K.SmoothAt`
  at the slot values of every item (the hypotheses of forward mode, for the local function alone) and `Computes`
  of the pattern for a relation between `Fin m` and `Fin n`. D1 is how it is proved: the derivative of the
  launch is the derivative of the local function after the slot gather (linear), and the adjoint identity is
  `Rel.Lemmas.Transposed.sum_eq`.
* **The command**: `kernel_rev foo in x (computes := h) (assuming := …) (smooth := …)` (`Rev/PatternCommand.lean`),
  the rules for the engine, and `foo.pullbackInto` (launch B into a given cotangent). The rules of the engine
  call `foo.revDeriv`, whose launch B starts from a tensor of zeros: the engine's rule of a function of one
  argument has no place for the cotangent that exists already. `foo.arg_x.HasRevFDerivUpdate_inPlace` is the
  theorem of the in-place form, for a caller that has it.
* **Examples with checks at `Float64`** (`Rev/PatternExample.lean`): stencils on a line and on a grid, the
  Laplace operator in one and two dimensions, a local function under a condition, a P1 mesh energy through a
  table, a matrix in ELL form in the vector (a table) and in the values (a pattern written by hand).
* The own-index check accepts `gid` for a program with one work item per group (`Rev/Local.lean`), and its
  congruence is NumLean's `Stmt.Lemmas.congr_of_loads`.

Not done, and why:

* **The one-launch variant** (the item of the source `j` recomputes the local function of every item that reads
  `j`). Its program is launch B with the load of the slot buffer replaced by launch A's body placed at the item
  `bwd(j, k') / slots` (`Body.toAssignAt`, `Subst.atItem`, N4), and its theorem is the same adjoint identity
  with another `hPB`. Two things are in the way: `Subst.atItem` keeps the extents of the launch it is placed
  in, which is the launch over the sources and not over the items (request N6.3), and the proof of the body is
  a loop with a branch and the derivative statement inside. Nothing in the two-launch proof has to change.
* **Several differentiated inputs through patterns in one kernel, several outputs, a scalar parameter or an
  own-index tensor differentiated next to the pattern input.** `PatternKernel` has one slot array. The
  generalisation is a list of patterns with one slot array each (launch A then stores one slot buffer per
  input, launch B runs once per input); the proofs of `Rev/PatternDeriv.lean` and `Rev/PatternRev.lean` are
  written for one. What works today: one pattern kernel per differentiated input for the same function
  (`ellMulX`, `ellMulVal`), which are two functions for the engine.
* **Tensors over other index types than `Fin n`** (`R^[ny, nx]`): the launches and the theorem are flat; a
  relation over another index type is moved by `Rel.relabel` (`Rev/PatternInstances.lean`).
* **Forward mode of a pattern launch** as a command (`kernel_fwd` refuses a `PatternKernel.run`); its derivative
  exists in the proof (`hasRevFDeriv_run` constructs it) but no forward launch is generated.
* **Reverse mode of the local function inside the IR** (one reverse sweep instead of `slots` forward runs), a
  minimal activity analysis for the local function (every local is active), sharing between the `slots` runs.
* **A device**: the OpenCL backend is not ported to NumLean's `kernel-port`; the launches run by the interpreter.

## State (2026-11-21, later, on NumLean `kernel-port` at `0b834e61`): several inputs and outputs, index types, forward mode

What the section above lists as not done, and what became of it. The files are `Rev/Pattern*.lean`; the map is in
`AGENTS.md`.

* **The kernel** is now *a list of patterns + a local function with several outputs*: `PatternKernel` has
  `pats` (one `AccessPattern` per differentiated input), `outs`, and `fn`, whose first parameters are the slot
  arrays of the inputs (`(xv : real[3]) (av : real[3]) …`) and whose value is `real[outs]`
  (`PatternKernel.ofReal` for a body of reals). Inside the assembled programs the slot values are one small
  array of `K.slots` reals (the input `a` at `K.off a`); the arrays of the local function are slices of it.
* **Tensors over any index types** (`R^[ny, nx]`, `R^[nz, ny, nx]`): the items of a launch are the indices of an
  index type `I` (the launch runs over the axes of `I`), an input is a tensor over any index type, the outputs
  are a tensor over `O` with `nI * outs = nO` (`O = I`, or `O = I × Fin outs`: the outputs of an item are a
  row). The patterns are stated at the numberings `IndexType.toFin` (`shift2_computes_toFin`,
  `Computes.onIndex`). Launch B stores into the storage of the cotangent (`ElemKernel.runInPlace`, N6.4) and the
  result is reindexed (no copy).
* **Forward mode** (`kernel_fwd foo in x y`): `PatternKernel.tanK`, one launch: the item loads its slots and the
  slots of the tangents of the inputs and runs the derivative statement once. `Lemmas.hasFwdFDeriv_run`, with the
  inputs functions of a variable (`InsTan`).
* **Reverse mode in several inputs** (`kernel_rev foo in x y (computes := hx, hy)`): the theorem is per input,
  `Lemmas.hasAdjoint_tanRun`: the tangent launch in a tangent of the input `a` alone has the adjoint *launch A,
  then launch B of that input*; the command assembles the product with `HasAdjoint.prod_parts` and the forward
  rule (`hasRevFDeriv_of_hasAdjoint`), as `kernel_rev` does for the own-index case. **Launch A is one launch for
  all the inputs** (one slot buffer, `K.slots` entries per item); **launch B is one launch per input**, over the
  entries of that input. One launch for all the cotangents (`KernelOps.runAllInPlace`) was not taken: the
  launches B run over different grids (the entries of each input), and one grid for all would be a launch over
  the largest with a guard per output; the proof is the same sum per input either way.
* **Several outputs**: launch A dots the tangent of the outputs with the cotangents `w[i, ·]` (`Expr.dot` with
  `Expr.loadv`), per slot. Several outputs as a tuple of tensors are not offered: a per-element kernel has one
  output buffer, so the outputs of an item are interleaved (`R^[n, outs]`).
* **An own-index input** is an input with `AccessPattern.identity`; **a scalar input** is an input `R^[1]` with
  the broadcast pattern (`Rev/PatternBroadcast.lean`): launch B over its one entry is one work item that sums
  over the items, in their order (a serial reduction; `sumPartials` is not used). A scalar *parameter* of the
  kernel (an entry of `params`) is not a differentiated input of a pattern kernel.
* **The core of the proof is now independent of how the pullback is computed**:
  `Lemmas.hasAdjoint_tanRun_of_cot` takes any function whose entry `j` is the sum over the backward slots of `j`
  of `K.cotOf` (the cotangent of a slot: the derivatives of the outputs in the direction of the slot times the
  cotangents of the outputs). The two launches, the one launch and the reverse sweep are instances.

* **One reverse sweep of the local function** (`Rev/PatternSweep.lean`): for a **straight-line** local function (a
  chain of `let`s ending in the returned small array; no `Body.seq`, so no loops, branches or assignments;
  `select` is allowed) the lets are inlined (`Body.inline?`, NumLean's `Expr.inst`) and every output is swept in
  reverse over its expression tree (`PatternKernel.sweepE`): at a slot component `v[k]` the cotangent is added to
  the accumulator, at an operation the cotangents of the operands are the factors of `RUn.tan`/`RBin.tan`
  (`RBin.cotL`, `cotR`; the division in the form that needs no `≠ 0`). Active positions admit the unary and
  binary real operations, `select`, and components of slot arrays with a literal index; anything else there
  (vector operations, `dot`, `call`) makes `K.sweepBody?` return `none`, and launch A by forward mode remains.
  Proved: `sweepE_spec` (the identity `⟨dV, A'⟩ = ⟨dV, A⟩ + ct * tangent(dV)`, pure algebra, no smoothness),
  `sweepK_evalAt` (the item returns what `slotCot_evalAt` says launch A returns), `hasAdjoint_tanRun_sweep`
  (the adjoint with `K.slotBufSweep` in the place of `K.slotBuf`). The extra hypothesis is the smoothness of the
  kernel with the inlined body (`(K.withFn e).SmoothRun`, by the same check). **There is no tape**: a primal
  subexpression is recomputed in every cotangent that needs it, and inlining copies a `let` to each use; the
  cost is the size of the tree times its depth in the worst case, against `K.slots` forward runs. The sweep with
  the lets kept as the tape, loops and branches, and a minimal-activity analysis beyond `Expr.active` are not
  done. It is not offered by `kernel_rev` yet (the theorems and the launch are there; the command generates
  launch A by forward mode).
* **The one-launch variant** (`Rev/PatternOne.lean`): `PatternKernel.oneK p off r`, a launch over the sources of
  one input: the work item of `j` goes through its backward slots, and for the pair `(i, k)` that a slot names
  it loads the slots of the item `i`, runs the derivative statement in the direction of the slot `k` and adds
  the dot product with `w[i, ·]`; no slot buffer. The trees of the item are placed at `i` with
  `Subst.atItemOf` (N6.3), the extents of the launch over the items read from the buffer of `w`
  (`hO`: the first axes of `O` are those of `I`; `rfl` for `O = I` and `O = I × Fin outs`). Proved for every
  pattern with `Computes` (not only the shifts): `oneK_inPlace` (every model), `getElem_pullOne_sum`,
  `pullOne_add`, `hasAdjoint_tanRun_one`. On `Float64` it gives exactly the cotangents of the two launches in
  the examples. Its value is proved over the lawful scalars only (a slot that names nothing is skipped by an
  `ite`, where launch B adds a zero). Not offered by `kernel_rev` yet.

Not done: the wiring of the sweep and of the one launch into `kernel_rev` (a choice of the adjoint); the sweep
with a tape; a scalar parameter as a differentiated input; several outputs as a tuple of tensors; the device
(the OpenCL backend of `Kernel` is not in NumLean's `kernel-port`).

## State (2026-11-22, branch `kernel-port`): the tape, the choice of the adjoint, the review

**Review of the predecessor's sweep and one launch.** `Rev/PatternSweep.lean` (inlined lets, no tape) proved what
its names said (`sweepE_spec`, `sweepK_evalAt`, `hasAdjoint_tanRun_sweep`; `he`, `hb` by `rfl`), nothing vacuous,
but (a) it needed a second smoothness hypothesis, that of the *inlined* kernel (`(K.withFn e).SmoothRun`),
dischargeable only by `smoothCheck` (not for a kernel with `(smooth := …)`, e.g. `slope1`), and (b) **at `Float64`
it was wrong where the model is not lawful**: `select` was swept in both branches with the masked cotangent
`select c ct 0`, so a branch that is not taken and whose partial is infinite gives `0 * ∞ = NaN`
(`select(v₁ > 1/2, 1/v₀, v₁)` at `v₀ = 0`: NaN in the slot buffer, launch A gives 0). Inlining also copies a `let`
to each use (exponential in nested lets). The file is removed; the tape below replaces it. `Rev/PatternOne.lean`
is right as stated (`oneK_inPlace` in every model, the value over lawful scalars; `hO` by `rfl` for `O = I`; it
runs the forward derivative once per backward slot and reloads the slots of the item); it is now wired.

**The tape** (`Rev/Sweep.lean`, `Rev/SweepStmt.lean`, `Rev/PatternTape.lean`). Launch A by **the transpose of
the forward derivative of the local function**, `K.localStmt.revC …` (continuation-passing style): every `let`
is evaluated once and kept as a local, its cotangent local is accumulated by the transpose of its scope and then
swept into its operands; an assignment keeps the old value in a tape local, runs the rest, restores it and
transposes (`c := x̄; x̄ := 0; sweep e with c`); an `if` is transposed on the primal condition (only the taken
branch is swept: no NaN); a loop with literal bounds is unrolled (`for%` staged loops are sequences already).
The identity `Stmt.Lemmas.revC_spec` is against `Stmt.fwd` itself (a pairing of tangents and cotangents over the
locals of the source, two maps), so `tapeK_evalAt` and `hasAdjoint_tanRun_tape` have **exactly the hypotheses of
launch A by forward runs** (`K.closed`, `K.SmoothRun`): no smoothness of another kernel, nothing to transfer.
Cost per item: every `let` once; inside one expression the primal subexpressions are printed again in the
cotangents of their operands (no sharing below the `let`s). An `if` copies the continuation into both branches
(the program doubles per `if` in sequence; every path is linear). Not covered (fall back to forward runs per
slot, no refusal): `v[i]` with an index that is not a literal (a runtime loop over the slots), an assignment to
a component `v[k] := e`, vector operations, `dot` and calls of primitives at differentiated operands.

**`kernel_rev` chooses the adjoint**: `(adjoint := auto | tape | slots | one)`. `tape` when `foo.revTape_isSome`
holds by `rfl`; `one` when the first extents of the outputs are those of the items by `rfl`; `auto` takes the
least of `PatternKernel.adjointCosts` (nodes of the generated statements evaluated per item: `slots`:
`slots · T + 2 slots + outs + Σ sₐ`, `tape`: `P + 2 slots + outs + Σ sₐ`, `one`: `Σ sₐ (slots + T + outs)` with `T`
the size of the forward derivative and `P` of the transpose), ties to the tape. In all examples `auto` picks the
tape. The generated theorems discharge everything by evaluation (`closed`, `smoothCheck`, `revTape_isSome`, `hO`).

**Parameters and tuples** (by composition, not by a new launch): a scalar parameter that is differentiated is an
input `R^[1]` read by the broadcast pattern; a function of `κ : R` calls the launch with `↑(⊞ _ => κ)` and
`autodiff` composes (its cotangent is the entry of the cotangent of the `R^[1]`, a serial sum over the items in
launch B; NumLean's parallel `sumPartials` is not used). A parameter of `params` named in `kernel_rev` is **not**
done: moving it into an input needs the number of items as an expression and patterns that do not read it.
Several outputs as a tuple: a function that splits the interleaved `R^[n, outs]` (`⊞ i => Y[(i, q)]`), which
`autodiff` differentiates (`grad1T`). End to end: `Rev/PatternDiffusionExample.lean`.

**Timing** (interpreter, `Rev/PatternTiming.lean`): `timeAdjoints 64 3` on 2026-11-22, 3 pullbacks from zero on a
grid `64 x 64` at `Float64`: the five-point nonlinear stencil `flux2K` (a `let`): slots 61.7 s, **tape 19.5 s**,
one 213.6 s; the nine-point `nine2K`: slots 232.7 s, **tape 75.0 s**, one 1396 s. The tape is about 3.1 times
faster than forward runs per slot on both; the one launch is 3.5 to 6 times slower than forward runs (it runs the
forward derivative once per backward slot and reloads the slots of the item each time). The three agree to the
last bit on these data. `adjointCosts` orders them the same way ([slots, tape, one] = [1921, 315, 1935] and
[5698, 493, 5760]); it overestimates the gain of the tape (the loads and the launch overhead are not in it).
In the interpreter the absolute numbers are large; the ratios are what the choice uses.

## State (2026-11-23, branch `kernel-port`): the derivatives on the GPU through NumLeanOpenCL

**Retired 2026-12-04:** the NumLeanOpenCL dependency, `NumLeanADKernelDevice` and `kernelDeviceBench` were
removed from `main`; the code below is on the branch `archive/kernel-device`.

**Ported.** NumLeanAD requires NumLeanOpenCL (`kernel-port` at `3c0e378e`, pinned by its full hash, the same
NumLean `fb851c2f`). Only the library `NumLeanADKernelDevice` (`Tests/NumLeanADKernelDevice/`) and the executable
`kernelDeviceBench` import it; Lake has no per-target `require`, so the package is fetched for every user, but none
of it is built for the default targets. Nothing in `NumLeanADKernel/` changed: the launches are generic in
`[KernelOps R]`, and `KernelOps (CL Float32)`/`(CL Float64)` of NumLeanOpenCL run each of them as one launch of
NumLean's generated OpenCL. The one missing piece was the bundle `RealModelOps (CL K) (CLBuffer K)` (the pattern
kernels are stated with it); it is assembled from NumLeanOpenCL's instances in `Backend.lean` (NumLeanOpenCL does
not declare it; nothing else was missing in NumLean or NumLeanOpenCL).

**Results** (RTX 5070 Ti, `lake build NumLeanADKernelDevice`, checked at build time against NumLean's interpreter on
host `Float64` and host `Float32`): for `quad1`, `lap1`, `slope1`, `react`, `grad1`, `lap2`, `flux2`, `lap3`,
`p1Energy`, `ellMul` (also in place), the diffusion step with its parameter through `autodiff` and two steps
through the engine, **the value, the tangent and the pullback on the device are the host's bit for bit, at
`Float64` and at `Float32`**, for the three adjoints (tape, slots, one) each. The device runs the same operations
in the same order (`FP_CONTRACT OFF`, `fma` only where the program calls it, launch B sums in the order of the
backward slots). `CL Float32` is within `2e-6` of `Float64` (relative to the largest entry). The dot-product test
`⟪tangent(v), w⟫ = ⟪v, pullback(w)⟫` holds on the device to `1e-12` (`Float64`) and `1e-5` (`Float32`); the
device's dot products themselves are NumLean's lanes, not the host's sum bit for bit. On the device the slots and
the one launch agree bit for bit, the tape differs in the last bits (`2.9e-16` relative at `Float64`, `1.6e-7` at
`Float32`: its reverse sweep associates the chain rule otherwise).

**Launches of one pullback** (`CL Float64`, steady state): `flux2` (one input): tape 3, slots 3 (a fill of the zero
cotangent, launch A, launch B), one 2 (the fill, the one launch); the step (two inputs): tape 4, slots 4, one 3. The
forward run is 1 launch, the tangent (`fwdDeriv`: value and tangent) 2. The first pullback of a process fills a
constant zero tensor once more.

**Timing** (`kernelDeviceBench --profile`, `flux2`, ms per call; `kernels` = the device time of the kernels):

| grid | operation | CL Float64 | CL Float32 | kernels F64 | kernels F32 | host Float64 |
|---|---|---|---|---|---|---|
| 256² | forward | 0.020 | 0.020 | 0.006 | 0.004 | 15617 |
| 256² | tangent | 0.130 | 0.130 | 0.009 | 0.005 | 38851 |
| 256² | pullback tape | 0.208 | 0.207 | 0.021 | 0.017 | 24381 |
| 256² | pullback slots | 0.167 | 0.164 | 0.022 | 0.017 | 93586 |
| 256² | pullback one | 0.207 | 0.209 | 0.036 | 0.017 | 272941 |
| 1024² | forward | 0.033 | 0.020 | 0.032 | 0.014 | |
| 1024² | tangent | 0.130 | 0.130 | 0.075 | 0.017 | |
| 1024² | pullback tape | 0.209 | 0.208 | 0.170 | 0.101 | |
| 1024² | pullback slots | 0.184 | 0.168 | 0.181 | 0.101 | |
| 1024² | pullback one | 0.407 | 0.214 | 0.404 | 0.132 | |
| 4096² | forward | 0.453 | 0.229 | 0.452 | 0.228 | |
| 4096² | tangent | 1.0 | 0.274 | 1.0 | 0.273 | |
| 4096² | pullback tape | 2.6 | 2.0 | 2.6 | 1.3 | |
| 4096² | pullback slots | 2.8 | 2.0 | 2.8 | 1.3 | |
| 4096² | pullback one | 5.7 | 1.8 | 5.7 | 1.8 | |

The host column is NumLean's interpreter of the kernel language, compiled (`instKernelOpsDefault`; there is no
compiled host code for a generated kernel): one call at 256², 0.24 ms per item for the forward run (the host's
ratios are those of the interpreter of 2026-11-22: tape 1.6, slots 6.0, one 17.5 forward runs). Every entry the
benchmark read on the device was the host's bit for bit. It is linear in
the items, so 1024² and 4096² would take 16 and 256 times as long (minutes to hours per call) and were not run.
What the device numbers say:

* **Up to 1024² a derivative launch costs about 0.12 ms on the host side** (the wall time against the kernels: the
  forward launch `K.forward` 0.02 ms, the tangent and every launch of a pullback about 0.06 to 0.12 ms more). The
  derivative kernels (`K.tanK rules acts`, `K.slotCot`, `K.tapeK`, `K.gatherT`, `K.oneK`) are the values of functions,
  so a new kernel object at every call; NumLeanOpenCL's driver memo goes by the object first. Not measured further;
  building them once (`Kernel.built` with a constant, as NumLean's library does) is the likely remedy.
* **At 4096² the pullbacks are bandwidth-bound**: the slot buffer is `slots = 5` values per item (670 MB at
  `Float64`), written by launch A and read by launch B; the tape and the slots take the same time (the derivative
  arithmetic is not the cost). The one launch writes no slot buffer but recomputes the derivative per backward slot:
  at `Float32` it is the fastest (1.8 ms against 2.0), at `Float64` the slowest (5.7 ms: the consumer GPU's `double`
  rate). `adjointCosts` (which counts operations, not memory) picks the tape; on the device the choice between tape
  and slots does not matter here, and `one` wins only at `Float32`.
* A pullback is 4 to 6 forward runs at 4096² (tape: 2.6 / 0.45 at `Float64`, 1.3 / 0.23 kernels at `Float32`).

## How the slot patterns are done (2026-11-25): the pattern is a launch of its own

A kernel that reads `x[ρ(i, k)]` is split into **the access pattern as a linear launch** (a gather with no
arithmetic of the user: `shiftT off x`, later a table gather) and **a kernel that reads its inputs at its own
index** (one input tensor per slot). Then:

* the pattern launch is linear, so its derivative is itself, and its transpose is another launch of the same
  family, proved once (`shiftT_adjoint`: the transpose of `shiftT off` is `shiftT (-off)`); a user adds a
  pattern by giving the pair and the identity `⟪Pᵀ w, x⟫ = ⟪w, P x⟫`;
* the own-index kernel is differentiated by `kernel_rev`, which exists;
* NumLeanAD's engine composes them. The cotangent of `x` is the sum of the pullbacks of its uses, each a launch
  with one writer per entry: deterministic gathers, a fixed order of additions, nothing to prove about races.

This is the two-launch scheme of the earlier discussion with the slot buffer split into one tensor per slot, and
with the forward pass split the same way. `Rev/Example.lean`: `zᵢ = xᵢ² + xᵢ₋₁ xᵢ₊₁` in reverse.

Cost, against a fused stencil kernel: the forward pass materialises one shifted copy per slot (a launch and a
tensor each), the reverse pass one launch of the derivative program per slot and one transposed shift per slot.
**Fusing** (one forward launch that reads `x[i + off]` directly, one adjoint launch) is the optimisation that
remains; the split form is its specification. The one-launch variant with recomputation of the neighbours is not
built.

## What is already there

**NumLeanAD.** `HasRevFDeriv K f f'` is: `(f' x).1 = f x`, a Fréchet derivative `df x`, and
`HasAdjoint K (df x) (f' x).2`. `HasRevFDerivUpdate` is the same with the pullback accumulating into a cotangent
(`dx + df' x dy`). So a reverse rule of a launch is **the derivative (which forward mode already gives, proved)
plus one adjoint identity** `⟪df x dx, dy⟫ = ⟪dx, pullback dy⟫`.

**NumLeanKernel `main`.** Three ways to write to many locations, each with theorems:

* *relations with their transpose* (`Scatter/Relation.lean`): an index map given in both directions (`Rel.shiftN`
  for stencils, `Rel.table` for a connectivity with its CSR transpose, checked once). The adjoint of a gather is
  then a gather again. Proved pairs: `gridMul`/`gridMulAdj`, `tableMul`/`tableMulAdj`, each with
  `⟪A u, w⟫ = ⟪u, Aᵀ w⟫` over the reals. These pairs are written by hand.
* *store kernels with certified disjoint footprints* (`Scatter/Store.lean`), and updates in place.
* *scatter-add by colours* (`Scatter/Colour.lean`, `Accumulate.lean`): one in-place launch per colour class, no
  atomics, the colouring certified.

These are per-element or store kernels, not `WKernel`. A `WKernel` stores, it does not add into a location that
another work item also writes; a work item can read an input buffer but not an output.

## The problem in one paragraph

In a work-group program a work item *loads* inputs at indices it computes and *stores* outputs at indices it
computes. Reversed, every store becomes a load of the output cotangent (harmless) and **every load `x[i]` becomes
`dx[i] += …`**, an accumulation at a computed index. Two work items that loaded the same `x[i]` now add into the
same `dx[i]`: a race, and not expressible as a store. Shared arrays have the same problem inside a group. And the
reverse sweep of a work item needs the values of its forward sweep.

## Decisions, with my recommendation

### D1. What is the contract? **The adjoint identity against the forward derivative.**

Reverse mode is stated as: a second program `kᵀ` and the identity

    ⟪tangent output of k.fwd at (x, dx), w⟫  =  ⟪dx, output of kᵀ at (x, w)⟫     for all dx, w.

Then `HasRevFDeriv` of the launch follows from the forward theorem (already proved, any model, side conditions
and all) and this identity. Reasons: it is exactly NumLeanAD's definition; it is how NumLeanKernel already proves
its pairs; the calculus is not redone (the identity is algebra about sums, no limits); and it separates *who
produces `kᵀ`* from *why it is right*.

The alternative, a direct proof that a reverse transform computes the adjoint of the derivative, repeats the
whole forward proof in a harder form. I would not do it.

### D2. Who produces `kᵀ`? **Both: registered by hand first, generated for a class second.**

* **By hand, with the identity as the obligation.** `kernel_rev foo in x (adjoint := fooAdj) (identity := proof)`
  takes a launch `fooAdj` and the proof of the identity and generates the reverse rule. This is cheap (a theorem
  and a command, on top of `kernel_fwd`), it covers every kernel immediately, including the pairs NumLeanKernel
  already has, and it is the escape hatch for whatever the generator below does not cover.
* **Generated, by transposing the tangent program.** For fixed primal inputs the derivative program is *linear* in
  the tangents. Transposing a linear program is much simpler than reverse AD of the original: the primal part is
  recomputed as it is, and only the linear part (sums, products with primal coefficients, loads of tangent
  buffers, stores of tangent outputs) is reversed. The identity is then a theorem about the transposition, proved
  once per class.

### D3. In which order are the classes of programs covered?

1. **Maps**: every active load is at the work item's own index (`x[gid]`), one store at its own index. The
   transpose is again a map: no race, no scatter. This covers `axpy`, `rsqrt`, `gate`, `shade`, the pointwise
   layers. First target.
2. **Parameters.** The cotangent of a scalar parameter is a sum over all work items: a reduction. Either the
   adjoint launch writes one contribution per work item and a second launch sums them (`sumPartials` exists), or
   the function returns the tensor of contributions and NumLeanAD sums. I recommend the first.
3. **Gathers through a relation with its transpose** (stencils, tables): the transpose is the gather over the
   transposed relation, as in NumLeanKernel's pairs. This needs relation loops in `WKernel` (today they are in
   the per-element kernels) or stays in the by-hand route of D2.
4. **Shared arrays and barriers** (reductions, the tiled product): a read of a shared array reverses to an
   accumulation into the shared cotangent inside the group. It is a store only when each location is read once
   in a step; otherwise it needs an add. I would leave this to the by-hand route until 1 to 3 are solid. Note that
   the tiled product's adjoint is two tiled products (`dA = W Bᵀ`, `dB = Aᵀ W`), which is a by-hand pair with a
   short identity, not something a transposer should rediscover.
5. **General gathers** (an index read from a buffer, no transpose given): scatter-add by colours, or atomics.
   Last, and only if a use needs it.

### D4. Where do the primal values of the reverse sweep come from? **Recomputed inside the adjoint program.**

The adjoint work item first runs the forward computation of its own item (the same statements), then the reverse
of the linear part. One launch, no tape buffers, nothing between the two launches to keep consistent. It costs
the primal twice (once in the value launch, once in the adjoint launch); for the kernels above that is cheap.
A loop that overwrites a variable needs its values per iteration: a private small array (`real[n]`, exists in the
IR) or recomputation. A taped form (an augmented primal launch that also stores intermediate values in buffers)
is the alternative when the primal is expensive; NumLeanAD has the tape form of a primitive, so it can come
later without changing the contract.

### D5. Does the pullback accumulate? **Yes: `HasRevFDerivUpdate`, with a plain `HasRevFDeriv` derived from it.**

The adjoint launch takes the cotangent buffers as its initial outputs and adds into them (`dx[gid] := dx₀[gid] +
…`, with `dx₀` also passed as an input buffer, as `axpyIn` does). That is what a kernel does naturally (no
temporary, no extra add), and NumLeanAD's engine prefers the `Update` form for all arguments but the first.

### D6. What does this need from NumLeanKernel?

* For 1 and 2: nothing new. Several outputs per launch (`runAll`) and a buffer that is both input and initial
  output are there.
* A work item cannot read an output buffer. With `dx₀` passed as an input this is not needed for correctness, but
  on a device `WKernel.run` copies a buffer that is shared between an input and the output. An in-place launch
  for the case "a work item reads only the location it stores" would remove that copy. It exists for store
  kernels (`runInPlace`, `InPlace`), not for `WKernel`. Worth asking for, not blocking.
* For 3: relation loops in work-group programs.

## What I would build first, if the recommendations stand

1. `IsAdjointLaunch`: the identity as a proposition about two launches, and the theorem
   `HasRevFDerivUpdate` of a launch from `hasFwdFDeriv_run` and the identity. (Small.)
2. `kernel_rev foo in x (adjoint := …) (identity := …)`: the by-hand route, as a command on top of `kernel_fwd`.
   Tested on `axpy` with a hand-written adjoint, then on NumLeanKernel's tiled product with the two transposed
   products.
3. The transposer for maps (`WKernel.transposeMap` on the tangent program), its identity proved once, and
   `kernel_rev foo in x` without options for that class.

## Questions for the owner

* **Q1.** D1 and D2: the identity as the contract, by-hand registration first and a generator for maps second.
  Agreed?
* **Q2.** D3: is the order right for what you want to differentiate? If stencils or the mesh gathers matter more
  than pointwise maps, the relation loops move up, and that is NumLeanKernel work.
* **Q3.** D4: recompute, or do you already know that the primal of your kernels is too expensive to run twice?
* **Q4.** D2/D3.4: is "the adjoint of the tiled product is registered by hand" acceptable, or do you want the
  generator to reach shared arrays?
