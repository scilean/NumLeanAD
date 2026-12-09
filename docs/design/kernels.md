# Differentiating kernels: decisions and open items

The library `NumLeanADKernel` differentiates the kernels of NumLean's kernel language (`NumLean/Kernel/`, namespace
`NumLean.KernelLang`), in forward mode (`NumLeanADKernel/Fwd/`) and in reverse mode (`NumLeanADKernel/Rev/`). What
each file holds is in `docs/STRUCTURE.md`. How a launch becomes a rule of the `data_synth` engine is in
`docs/design/engine.md`; how `autodiff` uses those rules is in `docs/design/autodiff.md`. This document holds the
decisions, the alternatives that were rejected and why, what is proved under which hypotheses, and what is open.

## Terms

* A **kernel** is a work-group program, `Kernel`: a grid of groups, each group a number of work items that run
  statements, share arrays and meet at barriers. A **per-element kernel**, `ElemKernel`, has one work item per
  output entry. A **launch** runs a kernel on tensors (`Kernel.run`, `Kernel.runAll` for every output).
* A **model** is a scalar type `R` with `[ROps R]`. A **lawful scalar** also has `[ToReal R] [LawfulROps R]`
  (on tensors `[TensorRingOps Rs R] [LawfulTensorRingOps Rs R]`); its field structure is NumLeanAD's
  `rclikeOfOps R`. `Float64` is a model and not a lawful scalar.
* The **derivative program** of a kernel computes its outputs and their tangents. The **pullback** maps a
  cotangent of the output to cotangents of the inputs.
* An **access pattern** (`AccessPattern`, NumLean) says, for every **item** `i` (an entry of the output), which
  entries of an input it reads: slot `k` of item `i` reads entry `fwd(i, k)`. It also gives the transposed
  direction: for every **source** `j` (an entry of the input), the pairs `(i, k)` that read it (`bcount`, `bwd`).
  `AccessPattern.Computes r` says that its four expressions compute a relation `r : Rel I J` that satisfies the
  law `Rel.Transposed`.
* A **local function** is what one item computes from the values in its slots. It reads no differentiated buffer
  and stores nothing.

## Principles

* **Every theorem is over a lawful scalar `R`**, never over `ℝ` alone. Facts about floats are stated separately
  and hold in every model: the derivative program computes the values of the program, and it is race-free when
  the program is.
* **The launch is generic in the backend** (`[KernelOps R]`). Every theorem about a launch holds for every
  backend, because the laws of `KernelOps` make each launch equal to the reference semantics.
* **The IR is not extended for AD.** No constructor of `Expr`, `Stmt` or `Ty` was added. Access patterns live
  outside the IR, so a user can add one.
* **Every accumulation is a gather.** A cotangent entry is written by one work item, which adds its terms in a
  fixed order. There is no scatter-add, no atomic and no colouring.
  Scatter-add by colours and atomics were rejected: every case covered so far is a gather over a transposed
  relation, which needs no proof about races and is deterministic.
* **The primal is recomputed**, not stored between launches. No intermediate values of the forward launch are
  kept for the pullback.

## Forward mode

`Kernel.fwd k (params := …) (bufs := …) (rules := …) (acts := …)` is the derivative program. The lists of flags
mark, by position, which parameters and buffers are differentiated. Every differentiated parameter or buffer of
reals is followed by its tangent, and every output is followed by its tangent output (`[z]` becomes `[z, dz]`).
Steps, barriers and loops are those of `k`: loop bounds are integers and are not differentiated. The
transformation is total.

* **One launch gives value and tangent.** The derivative of a launch is `(k.fwd …).runAll`, which returns both
  outputs. A second program with only the tangent output was rejected: it computes the primal twice.
* **The derivative of a primitive is a rule supplied apart from the primitive** (`PrimRule`, registered by
  `@[kernel_fwd_rule]` on its proof `PrimRule.Correct`; `fwd_rules%` lists the registered rules). A rule is found
  by the name of the primitive and carries the proposition that the primitive is the function of the rule. Two
  primitives with the same name therefore cause a failed side condition, not a wrong derivative. `fmaRule` is the
  rule of `fma`.
* **Activity.** `Expr.active` says that an expression may depend on a differentiated input. `acts` says which
  private variables get a tangent; by default it is `Kernel.activity`, found by iteration. `Kernel.Closed` checks
  that a choice of `acts` is sound.
* **Smoothness is a generated proposition**, `Kernel.Smooth`: the run meets no point where an operation has no
  derivative, at an active operand (no division by zero, no `sqrt`, `log` or `abs` at zero, no `min`, `max`, `<`
  or `≤` at equal arguments, the rule's proposition at a call). Only the taken branch of `select` and `if` counts.
  It is discharged in one of three ways: `Kernel.SmoothFree` (the program has no such operation; tactic
  `kernel_smooth_free`), `Kernel.smoothCheck` (such operations only at inactive operands; a `Bool` closed by
  `kernel_rfl`), or a proof given by the user with `(smooth := …)` under hypotheses `(assuming := …)`.
* **`==` and `!=` of active reals are not accepted.** `BEq` on a scalar has no law, so there is nothing to prove
  the derivative from.
* **The command `kernel_fwd foo in x y`** applies to a function whose body is one `Kernel.run` of a closed
  program. It generates `foo.fwdKernel`, its checks, `foo.fwdDeriv` (one launch) and a `@[data_synth]` rule
  `foo.arg_xy.HasFwdFDeriv_rule`. Every tuple it writes carries its exact type (`Env R (Kernel.sig k).params`, not
  `Env R _`) and the program is a constant, not a spliced term. Otherwise the elaborator compares inputs by
  unfolding the semantics and does not finish.

## Reverse mode

The contract is **the adjoint identity against the forward derivative**: a pullback `G` is correct when
`⟪df x dx, w⟫ = ⟪dx, G w⟫`. `HasRevFDeriv` of a launch follows from the forward theorem and this identity
(`hasRevFDeriv_of_hasAdjoint`). The identity is algebra about sums, with no limits; the calculus is not redone.
A direct proof that a reverse transformation computes the adjoint was rejected: it repeats the forward proof in
a harder form.

A pullback may accumulate (`HasRevFDerivUpdate`: `dx + pullback w`), because a kernel adds into a buffer at no
extra cost. For a pattern kernel the engine's rules call `foo.revDeriv`, whose launch B starts from zero: a rule
of the engine has no place for a cotangent that exists already. The accumulating form is the separate theorem
`foo.arg_x.HasRevFDerivUpdate_inPlace`, with `foo.pullbackInto` as its launch.

A route where the user registers an adjoint kernel and proves the identity (`(adjoint := fooAdj)
(identity := …)`) was rejected: writing adjoints by hand is not the goal.

Two classes of kernels are covered.

### The own index

A kernel that reads each differentiated buffer only at the index of its work item (`gid * l + lid`) and stores
there has a diagonal derivative. `Kernel.localAt k act` checks this on the derivative program. A diagonal
derivative is its own adjoint (`hasRevFDeriv_of_local_self`), so the pullback at `w` is one launch of the
derivative program with `w` in the place of the tangent. No adjoint program is generated.

`kernel_rev foo in x` takes one to four named arguments. Each is a tensor read at the work item's index or a
scalar parameter. The pullback of a scalar parameter is the tangent in the direction `1` dotted with `w`
(`hasAdjoint_scalar_dot`). The product of the arguments is assembled argument by argument
(`HasAdjoint.prod_parts`): one launch of the derivative program per named argument.

### Access patterns and a local function

A kernel that reads `x[ρ(i, k)]` is written as a `PatternKernel`: one access pattern per differentiated input
(`pats`), the number of outputs per item (`outs`), and a local function (`fn`) whose first parameters are the
small arrays of slot values, one per input. Reverse mode differentiates only the local function. The loads, the
stores and the races are the pattern's, and the pattern's transpose is given.

The assembled programs, all per-element kernels:

* `PatternKernel.forward`: the item loads its slots (zero for an empty slot) and runs the local function.
* `PatternKernel.tanK` (forward mode): the item loads its slots and the slots of the tangents and runs the forward
  derivative of the local function (`Stmt.fwd`) once.
* **Launch A** stores the cotangent of every slot of every item into a **slot buffer** at `i * slots + k`. Each
  work item writes only its own locations.
* **Launch B** (`PatternKernel.gatherT`), one per differentiated input: the work item of source `j` stores
  `dx[j] + ∑ a[bwd(j, k')]` over its backward slots, in their order. It runs in place into `dx`
  (`ElemKernel.runInPlace`); the in-place condition is proved once for every pattern (`gatherT_inPlace`).

Launch A has three forms; `kernel_rev … (adjoint := auto | tape | slots | one)` chooses:

* **`slots`**: per slot, one run of the forward derivative of the local function in the direction of that slot,
  dotted with the output cotangents `w[i, ·]` (`PatternKernel.slotCot`). Over a lawful scalar this is the slot's
  cotangent, because the derivative is linear. It always exists.
* **`tape`**: one reverse sweep of the local function (`PatternKernel.tapeStmt`, from `Stmt.revC`). Every `let`
  is evaluated once and kept as a local. An assignment saves the old value in a tape local, runs the rest,
  restores it and transposes. An `if` is transposed on the primal condition, so only the taken branch is swept.
  A loop with literal bounds is unrolled. Inside one expression, primal subexpressions are printed again in the
  cotangents of their operands. An `if` copies the rest of the program into both branches, so the size doubles
  per `if` in sequence. The transpose is `none` for a store, an assignment to a component, a loop whose bounds are
  not literals, or a vector operation, `dot` or a primitive call at an active position.
* **`one`**: no slot buffer. One launch over the sources (`PatternKernel.oneK`, launched by `pullOne`): the work
  item of source `j` walks its backward slots and, for each pair `(i, k)`, loads the slots of item `i`, runs the
  forward derivative in the direction of slot `k` and adds the dot product with `w[i, ·]`. The local function is
  placed at item `i` with NumLean's `Subst.atItemOf`. It needs the first extents of the output to be those of
  the items (`hO`, by `rfl` for `O = I` and `O = I × Fin outs`).

`auto` (the default) takes the least of `PatternKernel.adjointCosts`, which counts the nodes of the generated
statements per item: `slots · T + 2 slots + outs + B` for `slots`, `P + 2 slots + outs + B` for `tape`, and
`Σₐ sₐ (slots + T + outs)` for `one`. Here `T` is the size of the forward derivative, `P` that of the transpose,
`sₐ` the slots of the named input `a`, and `B = Σₐ sₐ`. Ties go to the tape, then `slots`, then `one`. Without a
transpose, `auto` falls back to `slots` rather than refusing. The model counts operations, not memory or
launch overhead.

Rejected: a sweep that inlined every `let` into one expression tree and swept it. It needed a second
smoothness hypothesis, on the inlined kernel, that only the automatic check could discharge. It was wrong at
`Float64`: it swept both branches of `select` with a masked cotangent, so an untaken branch with an infinite
partial gave `0 * ∞ = NaN`. Inlining also copies a `let` to each use, which is exponential for nested `let`s.

**Inputs and outputs.**

* Several differentiated inputs: launch A is one launch for all inputs (one slot buffer, `K.slots` entries per
  item, input `a` at `K.off a`). Launch B is one launch per input. One launch for all cotangents was rejected: the
  launches B run over different grids, so one launch would run over the largest with a guard per output, and
  the proof is the same sum per input either way.
* An input read at the item's own index uses the identity pattern.
* A scalar input is an `R^[1]` read through the broadcast pattern (`AccessPattern.broadcast`). Its launch B is
  one work item that sums over the items in their order. A function of `κ : R` calls the launch with
  `↑(⊞ _ => κ)` and `autodiff` composes.
* Several outputs are interleaved: the result is `R^[n, outs]` (or any `O` with `nI * outs = nO`), because a
  per-element kernel has one output buffer. Outputs as a tuple of tensors are a function that splits them, which
  `autodiff` differentiates.
* Inputs and outputs are tensors over any index type (`R^[ny, nx]`, `R^[nz, ny, nx]`). Patterns are stated at the
  row-major numbering `IndexType.toFin` (NumLean's `Computes.onIndex`, `shift2_computes_toFin`).

**The split form.** A pattern can also be its own linear launch: `shiftT off x` is `i ↦ x[i + off]` and its
transpose is `shiftT (-off)` (`shiftT_adjoint`). A stencil is then shifts followed by an own-index kernel, and the
engine composes the derivatives. This costs one shifted copy per slot in the forward pass and one launch per slot
in the reverse pass; the pattern kernel is the fused form of the same computation.

## Kernel sites

A **kernel site** is a `Tensor.ofFnK f c` inside a function that the engine differentiates: `c` is the certificate
that NumLean's `compile_ofFn` wrote, with the kernel `c.kernel` (a closed per-element kernel), the captured
parameters and tensors, and the proof that the kernel computes `f`. The user writes the function once, generic in
the scalar, and `autodiff` (or `∇!`, `data_synth`) differentiates it as it is.

* **A site is a primitive, and its derivative is a launch of the derivative of its kernel.** The site is not
  unfolded to its specification `Tensor.ofFn f`: the derivative of the specification is a host loop, and
  compiling that loop again would differentiate the specification and not the kernel. Two alternatives were
  rejected. Marking `Tensor.Lemmas.ofFnK_eq` as `@[ad_inline]` and compiling the loops of the result again gives
  two kernels (value, tangent) that share nothing, and the pullback of a gather is not an `ofFn`. A rule
  `HasFwdFDeriv (ofFnK f c) …` whose output is another `ofFnK` needs the certificates of the derivative as
  arguments of the rule, and computes the primal once per certificate.
* **How the engine sees it** (`Site/Lift.lean`, the preprocessor `kernelSites`). For every site of the function
  of a goal:
  1. `Tensor.Lemmas.ofFnK_eq_launch`: the site is `(c.kernel.launch c.params c.ins sh.toList nJ).reindex rfl`,
     where `ElemKernel.launch` is one `Kernel.run` of the work-group program `c.kernel.toKernel` into a tensor
     over `Fin m` (`Site/Launch.lean`). Over `Fin n` the reindexing is dropped.
  2. The launch becomes a definition `foo.jitOfFn_1.launch p₀ … b₀ …` (named after the compiled launch of the
     site), whose arguments are the entries of the tuples of the certificate: a parameter, or the tensor of a
     buffer. The tensors are passed flat (`x.reindex rfl`, which has rules).
  3. **Activity is read off the goal**: an argument is differentiated when its entry mentions a variable that is
     bound inside the function of the goal. An active parameter must be a real; an active buffer a tensor of reals.
  4. The rules of the launch in its active arguments are generated once: `kernel_rev` (forward and reverse), and
     `kernel_fwd` alone when `kernel_rev` refuses. They are ordinary `@[data_synth]` rules of the constant
     `foo.jitOfFn_1.launch`, kept in the environment, so a second goal over the same site finds them.
  5. A site with no rule for the goal (no active argument, a small-tensor element, a refusal) is rewritten to its
     specification `Tensor.ofFn f` by `ofFnK_eq`, and the engine differentiates that. Nothing fails because a
     site is not covered; `set_option trace.NumLeanAD.kernelSite true` says what happened to each site.
     `set_option autodiff.kernelSites false` sends every site to its specification.
* **What a site gets today.**
  | site | forward | reverse |
  |---|---|---|
  | reads the active tensors at `gid` (a launch over `Fin n`), active scalars as parameters | one launch of `Kernel.fwd` (value and tangent) | own index: one launch of the derivative program per active argument |
  | any other read of an active tensor (a matrix at its row-major position, a row `x[i, k]`, a table) | one launch of `Kernel.fwd` | the specification |
  | an element that is a small tensor (`OfFnKernel` over `SmallTensor`) | the specification | the specification |
* **Cost.** Generating the rules of a site takes seconds of elaboration (the proofs of `kernel_fwd` are checked by
  evaluation of closed programs). It is paid once per site and active set in a file.
* **Tests**: `Site/Example.lean` (values, tangents and pullbacks at `Float64`, the programs pinned).

## What is proved

There is no `sorry` in `NumLeanADKernel`. (`kernel_fwd.stage` is a debugging option that cuts a generated proof
and ends it in `sorry`; it is off by default.)

Forward mode, over a lawful scalar, under `∀ r ∈ rules, r.Correct`, `Kernel.Closed` and `Kernel.Smooth`:

* `Stmt.fwd_correct`, `Prog.fwd_correct`, `Kernel.Lemmas.fwd_stores`: the tangent output of `k.fwd` is the
  derivative.
* `Kernel.Lemmas.hasFDerivAt_outputs`: the output as a tensor-valued function has a Fréchet derivative whose value
  in a direction is the tangent output.
* `Kernel.Lemmas.hasFwdFDeriv_run`: `HasFwdFDeriv` of a launch, with the derivative one launch `(k.fwd …).runAll`.

In every model, floats included, with no smoothness (`Fwd/Shape.lean`, `Fwd/Independent.lean`,
`Fwd/Launch.lean`):

* `Kernel.Lemmas.fwd_stores_sh`: the stores of `k.fwd` are those of `k`, each followed by a store of the tangent
  at the same index; so its first output is the output of `k` (`fwd_runAll_fst`).
* `Kernel.Lemmas.fwd_raceFree`, `fwd_independentAll`: the derivative program is race-free and independent when
  the program is.

Reverse mode, own index: `hasRevFDeriv_of_local_self` and `Kernel.Lemmas.hasRevFDeriv_run_local`, under the
hypotheses of forward mode and the check `Kernel.localAt`.

Reverse mode, pattern kernels, over a lawful scalar, under `PatternKernel.closed`, `PatternKernel.SmoothRun` (the
smoothness of the local function at the slot values of every item) and, per input, `AccessPattern.Computes r` of
its pattern:

* `Lemmas.hasFwdFDeriv_run`: forward mode, one launch of `tanK`.
* `Lemmas.hasAdjoint_tanRun_of_cot`: the core. Any function whose entry `j` is the sum over the backward slots of
  `j` of the slot cotangents (`PatternKernel.cotOf`) is the adjoint of the tangent launch in that input. The
  adjoint identity is NumLean's `Rel.Lemmas.Transposed.sum_eq`. The three forms of launch A are instances.
* `Lemmas.hasAdjoint_tanRun` (`slots`), `hasAdjoint_tanRun_tape` (`tape`, with `tapeStmt = some st`; the same
  hypotheses as `slots`), `hasAdjoint_tanRun_one` (`one`, with `hO`).
* `Stmt.Lemmas.revC_spec`: the transpose is the adjoint of `Stmt.fwd`, for a pairing of tangents and cotangents
  over the locals of the source. It is algebra, with no smoothness hypothesis.
* In every model: `gatherT_inPlace` and `oneK_inPlace` (the launches in place need no proof from the caller).

The examples check, at `Float64`, finite differences and the dot-product test
`⟪tangent(v), w⟫ = ⟪v, pullback(w)⟫` on stencils on a line and on grids of two and three axes, a P1 mesh energy through a table, an ELL matrix in the
vector and the values, a scalar parameter and two outputs.

## Timings of 2026-11-22 (interpreter)

`timeAdjoints 64 3` (`Rev/PatternTiming.lean`): three pullbacks from zero on a `64 × 64` grid at `Float64`, run by
NumLean's interpreter of the kernel language. The machine was not recorded.

| kernel | `slots` | `tape` | `one` | `adjointCosts` [slots, tape, one] |
|---|---|---|---|---|
| five-point nonlinear stencil `flux2K` | 61.7 s | 19.5 s | 213.6 s | [1921, 315, 1935] |
| nine-point stencil `nine2K` | 232.7 s | 75.0 s | 1396 s | [5698, 493, 5760] |

The tape was about 3.1 times faster than `slots` on both. `one` was 3.5 to 6 times slower than `slots`, because
it runs the forward derivative once per backward slot and reloads the item's slots each time. The three results
agreed to the last bit on these data. `adjointCosts` ordered the methods the same way and overestimated the gain
of the tape, since loads and launch overhead are not in it. Only the ratios are meaningful; the absolute times are
those of the interpreter.

A GPU backend (NumLeanOpenCL) ran these launches until 2026-12-04; that code is on the branch
`archive/kernel-device`.

## Open

* **Sharing.** The forward derivative prints primal subexpressions again in every tangent that uses them; the
  tape does the same below its `let`s.
* **Activity inside a local function.** Pattern kernels treat every local of the local function as active
  (`allActive`).
* **The tape beyond its grammar**: component assignments `v[k] := e`, loops with non-literal bounds, and vector
  operations, `dot` or primitive calls at active positions fall back to `slots`.
* **Own index in one launch.** One adjoint program with an output per named argument would replace the launch per
  argument.
* **A parameter of `params` as a differentiated input of a pattern kernel.** Moving it into an `R^[1]` input needs
  the number of items as an expression and patterns that do not read it. The user writes the broadcast
  input.
* **Shared arrays and barriers in reverse mode** (reductions, the tiled matrix product) are not covered. The plan
  was to give a library family with a known transpose (the product: `dA = W Bᵀ`, `dB = Aᵀ W`) its transpose
  as another member of the family.
* **Indices read from a buffer without a given transpose** (general gathers) are not covered.
* **On NumLean's side:** a per-element kernel with several output buffers, so that the outputs of a pattern kernel
  are a tuple without interleaving.
* **On NumLean's side:** `(h(n)).numel` and `n` are two forms of one number in the types of slot arrays, which
  forces casts in the statements.
* **On NumLean's side:** helpers written in `NumLeanADKernel` that belong with the kernel language (appending
  input tuples, the broadcast pattern, reading a tensor view at `toFin`, the reindexed flat launch, a few store and
  buffer lemmas).
