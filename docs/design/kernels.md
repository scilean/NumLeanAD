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

**No launch B for a direct input** (`Rev/PatternDirect.lean`). When the slots of an input are its entries in
order, the slot buffer of launch A is already its cotangent and launch B would copy it. A pattern is
`AccessPattern.Direct` when every source has one backward slot (`bcount j = 1`) that names the pair at the
position of the source (`bwd j k' = j`): two equations of expressions, `rfl` for the identity and the block
patterns. If the input also has all the slots of the kernel (`K.slots = p.slots`, so `K.off a = 0`), the pullback
is `K.ofSlots I A J`, the slot buffer over the index type of the input, a view. `kernel_rev` decides this per
named input by evaluation and proves the rule with `hasAdjoint_tanRun_tape_direct` (or `…_slots_direct`); the
accumulating pullback is `dx + K.ofSlots …`. This is the usual case of a kernel site in one tensor: the own index,
and the row of the item (the channels of a pixel). Two inputs with slots share the slot buffer, interleaved, and
keep their launches B.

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
  5. **Reverse mode through access patterns** (`Site/Reads.lean`, `Site/Pattern.lean`), when the reverse rules
     of step 4 are refused. The kernel is split into a gather and a local
     function *by a function of the kernel language*: `Body.abs` replaces every read `load x e` of an active
     buffer by a slot of the item (`comp (param slots) k`), after `ReadKind.slot` has recognised the index `e`
     as a slot of the pattern of the buffer; the buffers that are not active stay buffers. The check
     `Body.absOk` is decided by evaluation, and `PatternKernel.Lemmas.ofSite_run` says that the pattern kernel
     runs to the launch of the site, for every lawful scalar. The site is rewritten to the definition
     `foo.jitOfFn_1.reads_b₀… = PatternKernel.run …` and its rules are those of `kernel_rev` for pattern
     kernels: `one` (the reverse sweep writes the cotangent of the own entry: one launch) when every read is at
     the own index, else the sweep into the buffer of slot cotangents and one gather per active tensor.
     Recognised: the read at the index of the work item (`gid`, or `gaxis 2 1 + nx · gaxis 2 0` in a launch with
     two axes, where "the parameter `nx` is the extent" is the hypothesis `DimOK` of the theorem, proved at the
     site by `rfl`), and the read of the row of the work item, `c + s · i` (`AccessPattern.block`; in a launch
     with two axes also `(c + s · gaxis 2 1) + p · gaxis 2 0` with the parameter `p` holding `s` times the
     extent, the read `x[i, j, c]`). In a launch with two axes also the reads along one axis: `gaxis 2 a` and
     `c + s · gaxis 2 a` (`x[i]`, `x[i, c]`, `y[j]`, `y[j, c]` of the item `(i, j)`: `ReadKind.axisFst`,
     `axisSnd`, the patterns of `Rev/PatternAxis.lean`), whose transposes sum over the other axis. **A tensor
     is one input however it is read** (`readKinds?`): the kinds of its reads are side by side in one pattern
     (`ReadKind.app`, `AccessPattern.append`, `Rev/PatternAppend.lean`: the slots of the first kind, then
     those of the next), so `x[i] * x[j]` of the item `(i, j)` makes a launch with one input and two slots,
     `foo.jitOfFn_1.reads_b0 x`, and its cotangent is one launch over the entries of `x` that adds what every
     kind delivers. A read is the slot of the first kind that recognises the index.
     In a launch with one axis, `gid + c` with a literal `c ≥ 0` is the read at an offset (`ReadKind.offset c`,
     `Rev/PatternOffset.lean`): `x[i.succ] - x[i.castSucc]` over `Fin n` with `x : R^[n + 1]` is the offsets `1`
     and `0`, and `i.succ.succ`, which `compile_ofFn` writes `(gid + 1) + 1`, is the offset `2` (`Expr.offset?`).
     Next to an offset, or in a tensor that does not have the entries of the launch (`x[i.castSucc]` alone), a
     read at `gid` is the offset `0`: the tensor is longer than the launch, so it is not the identity pattern. That every read is in range is `n + c ≤ m` for the `m` entries of the tensor,
     proved at the site by `omega` from the types; the kernel has no branch for a boundary. An
     active
     scalar parameter is an input too (`ReadKind.scalar`, `ParamRole.input`): the launch takes it as a tensor
     with one entry, `Tensor.replicate a` at the site, which every item reads through the broadcast pattern; the
     parameter itself is replaced by its slot in the local function. The pattern kernel gets the number of
     items as its first parameter (the transpose of the broadcast pattern sums over the items) and the extent
     of the second axis of the launch as its second (the axis patterns divide by it; `1` with one axis). They
     are parameters, and not `Expr.odim`, because the gather is a launch over the entries of the input, whose
     extents are not those of the items.
  6. A site with no rule for the goal (no active argument, a small-tensor element, a refusal) is left as it is.
     The preprocessor that runs last, `ofFnKSpec` of the core library (`NumLeanAD/Rules/NumLean/OfFnK.lean`),
     rewrites every remaining site to its specification `Tensor.ofFn f` by `ofFnK_eq`, and the engine
     differentiates that. Nothing fails because a site is not covered;
     `set_option trace.NumLeanAD.kernelSite true` says what happened to each site.
     `set_option autodiff.kernelSites false` leaves every site to its specification.
* **Two preprocessors, two libraries.** The specification of a site needs nothing of the kernel language, so it
  is in the core library and every user of NumLeanAD has it: a function with `Tensor.ofFnK` is differentiable as
  written. `NumLeanADKernel`, when imported, runs before it and turns the sites it covers into launches. The
  library is in the module system (every file that `Site/Lift.lean` needs; the examples and the timing files
  are plain files), so a `module` file gets the launches with `public import NumLeanADKernel.Site.Lift`
  (`Site/ModuleExample.lean`, and `Site/ModuleExampleTest.lean` for the generated definitions seen from a
  module that imports it). The GradBench programs do not import it yet: none of their derivatives goes
  through a site that is covered (`KMeans.minDists` reads under loops, `Ba.reprojErr` has small tensors as
  elements, `Ht` reads integer tables), so they get the specification.
* **Maps are sites** (`Site/Map.lean`). `x.map f` and `x.zipWith f y` run a tree `k : MapExpr R _ _` that
  NumLean compiled from `f`, and NumLean gives the tree as a per-element kernel of the IR
  (`MapExpr.elemKernel k`: the item `g` reads the entry `g` of every input; the captured scalars and the
  literals of `f` are its parameters) with the theorem that it computes the tree (`evalAt_elemKernel`). So the
  map is `Tensor.ofFnK` of its entries with that kernel as the certificate (`Tensor.Lemmas.map_eq_ofFnK`,
  `OfFnKernel.ofEval`), over the entries in storage order, and it takes the route of every other site: the
  function `f` is not differentiated, the kernel of its tree is. The preprocessor evaluates
  `MapExpr.elemKernel k` to a closed term and writes the tuple of the parameters (`mapSite?`); the equation is
  checked by the kernel of Lean, by evaluation. The launch is named `foo.map_3.launch` after the auxiliary
  theorem `foo._proof_3` of the map. Without the kernel library a map is its specification (`mapSpec`,
  `NumLeanAD/Rules/NumLean/Map.lean`).
* **Sites inside sites.** The arguments of a lifted launch are visited, so a tensor that a site captures can be a
  site (`squash` in `Site/Example.lean`: a map of a `Tensor.ofFnK`).
* **Sites in sequence.** `let s := Tensor.ofFnK …; Tensor.ofFnK fun i => x[i] * s[i]` is the usual way to write
  two launches, and the certificate that `compile_ofFn` writes for the second site is about the value of `s`
  (its `result` is a function of the variables of the definition, with the `let` unfolded). The body of the `let`
  therefore depends on the value, and `Simp`, by which the preprocessors rewrite, only simplifies by definition
  there: until 2026-12-10 such a function was not differentiable at all, with or without the kernel library ("no
  rule for `Tensor.ofFnK`"). `DataSynth.rewriteBelowLets` (`NumLeanAD/Meta/Tactic/DataSynth/Preprocess.lean`)
  opens the binders and the `let`s at the head of the function, rewrites the body there, and then the value of
  every `let` whose rest no longer depends on it, from the innermost outwards; both preprocessors use it
  (`chain` in `Site/Example.lean`, `stages` in the timing program). A `let` inside an argument or under another
  term is not reached.
* **A site without the variable stays its launch.** The preprocessor of the specification leaves a site that
  mentions no variable bound inside the function of the goal: it is a constant of the goal, computed by the
  compiled kernel of the site (before, it became `Tensor.ofFn` and a loop on the host).
* **`set_option autodiff.kernelSites.required true`** makes it an error that a site which depends on the variable
  is left to its specification. `Site/Example.lean` sets it, so a change that sends one of its sites to the
  specification is noticed (it found two: `x[i.succ.succ]` and `x[i.castSucc]` of a longer tensor).
* **What a site gets today.**
  | site | forward | reverse |
  |---|---|---|
  | `x.map f`, `x.zipWith f y` (any index type; active tensors and captured scalars) | one launch of `Kernel.fwd` | own index: one launch of the derivative program per active argument |
  | reads the active tensors at `gid` (a launch over `Fin n`), active scalars as parameters | one launch of `Kernel.fwd` (value and tangent) | own index: one launch of the derivative program per active argument |
  | a matrix read at the index of the item (`x[ij]`, launch over `Fin n × Fin m`), active tensors only | one launch of `Kernel.fwd` | access patterns, `one`: one launch |
  | rows of the item (`x[i, c]` of the item `i`, `x[i, j, c]` of the item `(i, j)`), own reads, active scalars, in any mix | one launch of `Kernel.fwd` | access patterns: the sweep, then a gather per active input (none for an input that has all the slots: `ofSlots`) |
  | reads along one axis of a launch over pairs (`x[i]`, `x[i, c]`, `y[j]`, `y[j, c]` of the item `(i, j)`: an outer product, a matrix scaled along an axis, all pairs of rows), mixed with the above | one launch of `Kernel.fwd` | access patterns: the sweep, then per input a launch over its entries that sums the other axis |
  | one tensor read in several of these ways (`x[i] * x[j]`: a Gram matrix, the distances within one set of points) | one launch of `Kernel.fwd` | access patterns: the tensor is one input with the slots of every kind of read (`AccessPattern.append`); one launch over its entries adds what the kinds deliver |
  | reads at fixed distances after the item, in a tensor longer than the launch (`x[i.succ] - x[i.castSucc]`: a difference on a staggered grid, a window where it is inside the data) | one launch of `Kernel.fwd` | access patterns: a slot per offset; the launch over the entries copies, for each offset, the slot of the one item that read the entry |
  | the row of the item gathered into a small tensor (`⊞ (k : Fin 3) => x[i, k]`, then `dot`, a norm, …), or read in a fold with a literal bound (`Fin.foldl 3 fun s k => s + x[i, k] * x[i, k]`) | one launch of `Kernel.fwd` | access patterns, as the rows of the item (below: "The row of the item in a small tensor, and in a fold") |
  | the neighbours of the item in a tensor with the entries of the launch, each under the guard that says it exists, zero elsewhere (`if h : i + 1 < n then x[i + 1] else 0`, `if h : 0 < i then x[i - 1] else 0`: a stencil on a line with zero outside) | one launch of `Kernel.fwd` | access patterns: a slot per distance, of either sign (below: "Neighbours with zero outside") |
  | the neighbours of the item along an axis of a launch with two axes, each under the guard on its axis, zero elsewhere (`if h : i + 1 < ny then u[(⟨i + 1, h⟩, j)] else 0`, `if h : 0 < j then u[(i, ⟨j - 1, _⟩)] else 0`: a stencil on a grid with zero outside), with the centre or not; and the diagonal neighbours, each under the guards of its two indices, as one conjunction or one inside the other (a stencil of nine points) | one launch of `Kernel.fwd` | access patterns: a slot per neighbour (below: "Neighbours on a grid") |
  | another read (`x[j, i]` of the item `(i, j)`, a neighbour with another boundary rule, a neighbour whose distance is not a literal in the kernel); a read under a loop whose bound is a number of the launch; a read through a table; a launch with three axes | one launch of `Kernel.fwd` | the specification |
  | an element that is a small tensor (`OfFnKernel` over `SmallTensor`) | the specification | the specification |
* **The row of the item in a small tensor, and in a fold** (2026-12-10). Two ways to write a function of a row
  with a fixed number of entries compile to reads whose place in the row is not in the index expression:

  ```lean
  def rowNorm2 (x : R^[n, 3]) : R^[n] :=
    Tensor.ofFnK fun i => let v : SmallTensor R h(3) := ⊞ (k : Fin 3) => x[i, k]; v.dot v
  -- the staged indices are integer parameters of the kernel: `load x (p₀ + 3 * gid)`, … with `p = (0, 1, 2)`
  def lum (w : R^[3]) (img : R^[n, m, 3]) : R^[n, m] :=
    Tensor.ofFnK fun ij => Fin.foldl 3 (fun s k => s + w[k] * img[ij.1, ij.2, k]) 0
  -- a loop `for k in [0, 3)` with the reads `load img ((k + 3 * gaxis 2 1) + p * gaxis 2 0)`
  ```

  Both are facts that a transformation of the program can state, so the site reader states them **before** it
  looks at the reads, by two transformations of the per-element kernel with proofs that the launch is the same:
  `ElemKernel.lits L` (`Site/Literals.lean`) writes an integer parameter that is a literal at the site as the
  literal (`L`: what is known of every parameter, `ParamLit.Holds`: the parameters of the site hold it, proved
  by evaluation), and `ElemKernel.unroll` (`Site/Unroll.lean`) writes a loop whose bounds are literals at most
  `unrollMax = 16` apart as its iterations, iteration `k` being the body under the declaration of its index as
  the literal `lo + k`, with the index replaced by that literal in the body (`Expr.known`; the check
  `unrollOk`: the program does not assign the index). The site is
  `Tensor.Lemmas.ofFnK_eq_launch_folded : ofFnK f c = ((c.kernel.lits L).unroll.cfold.launch …).reindex rfl`,
  where `ElemKernel.cfold` (`Site/FoldInt.lean`) evaluates the integer operations on literals that the two
  steps leave (the entry `(b + 2 * a) + 4 * gid` of the matrix of an item, with `a` and `b` staged or loop
  indices: `frob`, `rowsDot` in `Site/Example.lean`), and `PatternKernel.ofSite` is applied to that kernel: the
  reads are block reads, and everything after is as for `x[i, c]` with a literal `c`. A parameter that is a literal is not an argument of the launch
  (`rowNorm2.jitOfFn_1.reads_b0 : R^[n * 3] → R^[n]`). The value of a variable that the fold assigns is unfolded
  in the conditions of smoothness (`normRatio`, `Site/Example.lean`: a division by the result of a fold asks
  `∀ v v_1, 0 + v * v + v_1 * v_1 ≠ 0`). The reader looks at the reads in a copy of the program with the
  literals written in and the loops evaluated; what it reads off is checked on the transformed kernel by
  evaluation (`Body.absOk`), so a mismatch between the two is a refusal, not an error in the rule. Not covered:
  the forward rule of such a site is still the one of the own-index launch (which takes the literals as
  arguments), a loop whose bound is a number of the launch (below, "Loops"), and a literal bound above
  `unrollMax`.

  **A tensor of coefficients read in the fold** (`w[k]` at the loop index, `C[j, l]` at the indices of two
  folds) is, after the unrolling, read at literals: the same entries for every item. That is the kind
  `ReadKind.fixed s` (`Site/Reads.lean`), for a tensor whose number of entries `s` is a numeral, with the
  pattern `AccessPattern.broadcastN` (`Rev/PatternBroadcast.lean`: every item has `s` slots, the slot `k` reads
  the entry `k`; the cotangent of an entry is the sum of its slot over the items, as for a scalar parameter).
  So `autodiff lum in w img` and `autodiff spread in C` (the sum of the squared distances of every point to
  two centres) are launches; a read `a[0]` that is written out was covered before, since `compile_ofFn` makes
  it a scalar parameter (`poly`).
* **Neighbours with zero outside** (2026-12-10). A stencil on a line that is zero outside reads each neighbour
  under the guard that says it exists: `if h : i + 1 < n then x[⟨i + 1, h⟩] else 0` compiles to
  `select (gid + 1 < n) (load x (gid + 1)) 0`, and `if h : 0 < i then x[⟨i - 1, _⟩] else 0` to
  `select (0 < gid) (load x (max (gid - 1) 0)) 0`. The reverse scheme replaces a load by a slot of its item, and
  that replacement knows nothing of the selection around the load; so the load alone has to say what it reads.
  It can: a read out of bounds is zero, so under the guard `g` the read `load x i` is `load x (select g i (-1))`.
  `Expr.cfold` (`Site/FoldInt.lean`, the pass that already evaluates the integer operations on literals) now
  carries the conditions under which an expression is evaluated (the conjuncts of the guards of the selections
  around it) and writes at every read the first condition that bounds its index (`Expr.guardIdx`,
  `Expr.bounds`: `gid + c < n` with the index `gid + c`, and `a < gid` with `max (gid - (a + 1)) 0`). It is the
  same program in every model (`Expr.Lemmas.eval_cfold`: under the conditions, the guarded index is the index),
  with no hypothesis on the sizes of the buffers. The index `select (gid + c < n) (gid + c) (-1)` is then the
  slot of the kind `ReadKind.shift c p d` (`Site/Reads.lean`, `Expr.shiftSlot`; `d = 0` here), whose pattern
  `AccessPattern.shift1` (`Rev/PatternOffset.lean`) is the relation "the item `i` reads `i + c`, nothing when
  that is outside" on a line, with its transpose "the entry `j` is read by `j - c`": one slot per distance,
  as for the offsets of a staggered grid, but with `c` of either sign and with the check of the one bound that
  the sign leaves open (no division, where the grid shift `shiftN` of NumLean computes the same relation from a
  row-major position). The guard `gid + c < n` compares with a parameter of the kernel; that this parameter is
  the number of items is the hypothesis `ItemsOK` of `PatternKernel.Lemmas.ofSite_run`, proved at the site by
  `rfl` (the parameter is not an argument of the launch: it is the number of items of the site).
  `lap`, `heat2`, `cdiff` (a guard that is a conjunction, over a difference) and `gate` (a selection that is
  not a guard of an index, unchanged) in `Site/Example.lean`; `heat` in `sitebench`.
  Not covered: a guard in another form (`i ≠ 0`, `i < n - 1`), the other branch of the selection (`if i = 0
  then 0 else x[i - 1]`), a boundary rule other than zero (a clamped or periodic neighbour is a read of another
  entry, not of nothing).
  **The transformed program is a definition** (2026-12-10). The transformations are proved functions on
  programs (`ElemKernel.lits`, `unroll`, `cfold`), and the elaborator has them again as functions on terms
  (`siteLits`, `siteUnroll?`, `foldViewAt`, `Site/Pattern.lean`), which is fast. The two are now tied: the
  elaborator computes the program, the site names it (`foo.jitOfFn_1.folded : ElemKernel .real`, a term of
  constructors that `#print` shows), and the kernel of Lean checks once that it is the program of the proved
  transformations (`foo.jitOfFn_1.folded.body_eq : (c.kernel.lits L).unroll.cfold.body = folded.body`, by
  `rfl`). The site is then the launch of `folded` (`Tensor.Lemmas.ofFnK_eq_launch_prepared`), and the reads are
  looked at, the traversal is checked (`Body.absOk`) and the pattern kernel is built on that term. Before, each
  of those evaluated the transformations again (`whnfD` of `absOk` on the unevaluated kernel, the check of the
  launch): the nine-point stencil took 144459 heartbeats and takes 108008, and the convolution below 223571
  (over the default limit) and 145347. A program with a function of a staged index (`Expr.vofFn`: `rowNorm2`,
  `rowDist`, `rowsDot` in `Site/Example.lean`) is not equal to its computed form by definition (the fold of the
  entries of the function is not the fold under its binder; it would be by `funext` and the cases of the
  index); such a site goes on as before, on the transformations as they are. Evaluating the proved fold in
  the elaborator instead of computing on terms was tried and rejected (`whnfD`: 3 to 5 times the time of the
  step, and unevaluated under a binder at 7 of 26 sites; the reducer of the kernel: its results contain
  auxiliary definitions that the compiler refuses, `Failed to find LCNF signature for List.map._f`).
* **Neighbours on a grid** (2026-12-10). In a launch over `Fin ny × Fin nx` the index of the work item is the
  pair `(gaxis 2 0, gaxis 2 1)` and the read `u[(i', j')]` has the row-major index `j' + nx * i'`, with `nx` a
  parameter. A neighbour moves one of the two under the guard on that axis:
  `select (gaxis 2 0 + 1 < ny) (load u (gaxis 2 1 + nx * (gaxis 2 0 + 1))) 0`,
  `select (0 < gaxis 2 1) (load u (max (gaxis 2 1 - 1) 0 + nx * gaxis 2 0)) 0`. `Expr.bounds` knows these forms
  (`Expr.fstShift?`, `Expr.sndShift?`: the guard `gaxis 2 a + c < n` with `gaxis 2 a + c`, or `k < gaxis 2 a`
  with `max (gaxis 2 a - (k + 1)) 0`, in a row-major index whose other part is the index of the item), so
  `Expr.cfold` writes the guard at the read as on a line. The two kinds:
  - `ReadKind.shiftFst c p d`, a neighbour `c` rows away. Its relation is the read at the distance `c * nx` on
    the line of the row-major positions (`Rel.shift1 (ny * nx) (c * nx)`): staying in the grid is staying on the
    line. The pattern `AccessPattern.shiftFst` is `shiftBy` (the pattern of `shift1`, with the distance an
    expression): one multiplication and one comparison per slot, no division.
  - `ReadKind.shiftSnd c p d`, a neighbour in the row. Here the line is not enough: `i + c` may be a position of
    the next row. The relation `Rel.shiftSnd ny nx c` reads `i + c` when the column `i mod nx` moved by `c` stays
    in the row, and `AccessPattern.shiftSnd` checks the one bound of the column that the sign of `c` leaves
    open (one remainder per slot).

  That the index expression under its guard is the index of the pattern is arithmetic on the grid
  (`Expr.Lemmas.grid_row`: the row `i + c` is before `ny` exactly when the position `gid + c * nx` is before
  `ny * nx`), and needs that the work item is one of the launch and that the parameter of the guard holds the
  extent of its axis. Both are in `ItemsOK`, which is now a statement at every work item of the launch
  (`PatternKernel.Lemmas.ofSite_run` takes it for `i < nJ`); `site_items` proves it by `rfl`.
  `stencil5` in `Site/Example.lean` (four neighbours with different weights and the square of the centre).
  **A diagonal neighbour** has both indices moved, so no condition bounds its index alone. `Expr.guardIdx` then
  takes the two conditions that bound its two indices (`Expr.guardPair?`), wherever they are among the
  conditions of the selections around the read (one conjunction, or one `if` inside the other), and writes their
  conjunction at the read. The read is the kind `ReadKind.shiftGrid c₁ p₁ d₁ c₂ p₂ d₂`, and its pattern is a
  composition (`Rev/PatternSeq.lean`): `AccessPattern.seq1 p q` reads through `p`, then through `q`, each with
  one slot (`Rel.seq1`, `AccessPattern.Lemmas.seq1_computes`), and `AccessPattern.shiftGrid` is the neighbour in
  the row, then the point `c₁` rows from it. So the diagonal neighbour reuses the two proofs above; what is new
  is that the index expression under its two guards is the position that the composition reads
  (`Rel.gridPos`, `Expr.Lemmas.grid_nbr`, `AccessPattern.Lemmas.eval_shiftGrid_fwd`).
  `stencil9` in `Site/Example.lean` (nine points; two diagonal neighbours multiplied, one squared; its value and
  cotangent agree with the stencil written out entry by entry).
  **A convolution as a fold over its window** (2026-12-10). `Fin.foldl 3 fun s a => Fin.foldl 3 fun s b =>
  s + if h : 1 ≤ i + a ∧ i + a < ny + 1 ∧ … then w[(a, b)] * u[(⟨i + a - 1, _⟩, ⟨j + b - 1, _⟩)] else 0` unrolls
  to reads at `max ((gaxis 2 0 + a) - 1) 0` under `1 ≤ gaxis 2 0 + a` and `gaxis 2 0 + a < param`, with `a` a
  literal and the parameter `ny + 1`: the neighbours of the stencils, but the literals are not adjacent, the
  comparison is `≤`, and the bound is the extent plus one. It was refused, and in the specification route
  `autodiff` of it ran out of heartbeats (with kernel sites switched off as well). Three things make it a site:
  - `Expr.cfold` joins literals (`Expr.ibinLit`): `(e + a) - b` is `e + (a - b)`, written `e + c`, `e` or
    `e - c` with `0 < c` (`Expr.plusC`), and `max e 0` is `e` when `e` is not negative by its form
    (`Expr.nonneg`: the index of the work item, a literal, a sum of such). The three indices are
    `max (gaxis - 1) 0`, `gaxis` and `gaxis + 1`.
  - `Expr.cfold` writes a comparison of a literal with `e + k` as `t < e` (`Expr.icmpC`), or as the literal
    that holds when `t < 0` and `e` is not negative, and drops that literal from a conjunction (`Expr.andC`).
    The guards `1 ≤ gaxis + a` are `0 < gaxis`, or gone.
  - The guard of a neighbour after the item may bound it loosely: `gaxis + k < p` with the index `gaxis + c`
    says the neighbour is inside when `p` holds the extent plus `k - c`. The shift kinds carry that literal
    (`ReadKind.shift c p d`, `shiftFst`, `shiftSnd`, `shiftGrid c₁ p₁ d₁ c₂ p₂ d₂`) and `ItemsOK` asks
    `params.get p = extent + d`, by `rfl` at the site (`↑(ny + 1) = ↑ny + 1`).

  All three are identities of the integers, in every model (`Expr.Lemmas.eval_ibinLit`, `eval_icmpC`,
  `eval_andC`, under `eval_cfold`). `conv1` (a line; its transformed program is pinned) and `conv3` (a grid:
  nine slots of `u`, nine weights at literals; value and cotangents agree with the convolution written out
  entry by entry) in `Site/Example.lean`. The guard of the centre, `gaxis + 1 < ny + 1`, stays in the program
  as a selection that always holds.
  Not covered: three axes, a window whose size is a number of the launch (a loop that is not unrolled), and a
  stride or a dilation (the index `s * gaxis + a`).
* **One tensor, several kinds of reads: one pattern.** A tensor was an input of the launch per kind of its
  reads, each with its own gather launch, the cotangents added by the engine; and `kernel_rev` takes at most
  four named arguments, so the five-point stencil with its centre was refused. Now the kinds of a tensor are
  one pattern (`Rev/PatternAppend.lean`). `Rel.append s₁ r₁ r₂` has the slots of `r₁` (padded to `s₁`), then
  those of `r₂`; an entry is read by the items of `r₁`, then by those of `r₂`
  (`Rel.Lemmas.append_transposed`). `AccessPattern.append p q` computes it
  (`AccessPattern.Lemmas.append_computes`): its forward function selects on the slot number, its backward
  function on the count of `p`, and re-encodes the slot positions of each (`slotPosE`). The slot numbers are
  literals at every use, so the selects are constant in the generated code. The functions of `p` and `q` are
  applied at variables and instantiated (`Expr.inst`), which gives their values without a hypothesis that a
  pattern function commutes with substitution. At the site, `ReadKind.app κ ρ` is that pattern
  (`ReadKind.Lemmas.slotVal_of_slot` by induction on the kind), `BufRole.input a` is one input, and the
  derivative of `stencil5` is `stencil5.jitOfFn_1.reads_b0.revDeriv u`: one sweep, one launch for the
  cotangent, no sum on the host. A kind alone stays its own pattern, so a tensor that is only read at the
  item keeps the direct path (`AccessPattern.Direct`).
* **Which operations a covered site may use.** A launch that passes the check of smoothness
  (`Kernel.smoothCheck`, `PatternKernel.smoothCheck`) has rules without a hypothesis: `+`, `-`, `*`, `exp`,
  `sin`, `cos`, `tanh` and `fma` (the primitives of NumLean's library, by their derivative rules), and a
  division by a value that is not differentiated (`x[i] / 2`, `x[i] / h`, `x[i] / y[i]` with `y` data).
* **Operations that have a derivative under a condition** (a division by a differentiated value, `sqrt`, `log`,
  `abs`, `min`, `max`, a comparison at a differentiated value; 2026-12-10). The site is the launch through
  access patterns, in both modes, and **the rules of that launch take the conditions of the operations as
  premises**, as the division rule of the engine takes `∀ x, g x ≠ 0`. `smoothConditions`
  (`Rev/PatternConditions.lean`) reads them off the program: it unfolds `PatternKernel.SmoothAt` along the local
  function, evaluates what the program decides (which operands are active), and states what is left in the
  operations of the scalar, with every read generalised to a variable:

  ```lean
  def softplus (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => ROps.log (1 + ROps.exp x[i])
  -- softplus.jitOfFn_1.reads_b0.arg_b0.HasRevFDeriv_rule : (∀ v : R, 1 + ROps.exp v ≠ 0) → …
  autodiff softplus in x                       -- `scalar_ne_zero`, the default discharger of `autodiff`

  def unitFst (eps : R) (x : R^[n, 2]) : R^[n] :=
    Tensor.ofFnK fun i => x[i, 0] / ROps.sqrt (x[i, 0] * x[i, 0] + x[i, 1] * x[i, 1] + eps)
  -- (∀ v v_1 : R, v * v + v_1 * v_1 + p0 ≠ 0) → (∀ v v_1 : R, ROps.sqrt (v * v + v_1 * v_1 + p0) ≠ 0) → …
  autodiff unitFst in x (assuming := (hpos : ∀ a b : R, 0 < a * a + b * b + eps)) (disch := …)
  ```

  The proof of smoothness from the premises is a term that the kernel checks (`foo.….fwdKernel_smooth`), so a
  part of the proposition that the reader does not recognise is a premise as it stands, never a gap. Three
  limits, all in the direction of asking more than is needed: a condition is asked **at every value of the
  reads**, also of a read of data (`x[i] / (x[i] + y[i])` asks `∀ v v_1, v + v_1 ≠ 0`, where the specification
  asks it of `y[i]` as it is), which fits the convention of the benchmarks (`(assuming := (h : ∀ r : R, 0 < r))`)
  and not a hypothesis on one tensor; the parameters of the launch stay (`eps` above), so a hypothesis on them
  works; and the launch is the one through access patterns also when the reads are at the own index, so the
  derivative of such a site is the sweep and a gather where a smooth site has one launch of the derivative
  program. The own-index commands (`Fwd/Command.lean`) still want `(smooth := …)` by hand: their proposition is
  about a work-group program (`Kernel.Smooth`, with the loop of the store kernel), which the reader does not
  unfold.
* **Cost.** Generating the rules of a site takes seconds of elaboration (the proofs of `kernel_fwd` are checked by
  evaluation of closed programs). It is paid once per site and active set in a file.
* **The launches of a generated definition take `[KernelOps R]` as a binder.** With the instance that
  `RealModelOps` gives, the unifier unfolds a launch to the semantics of its program when it compares two
  launches (the pattern rules: 25 to 100 s, then the heartbeat limit); with the instance opaque the same
  comparison is immediate. `foo.jitOfFn_1.reads_…` and its theorem `eq_launch` therefore abstract the instance,
  and the site instantiates it. The launch `foo.jitOfFn_1.launch` of step 2 does not do this yet.
* **Tests**: `Site/Example.lean` (values, tangents and pullbacks at `Float64`, the programs pinned).

## Direction: one scheme for every launch (2026-12-09)

What exists grew case by case: a transformation for forward mode, the re-launch of the derivative program for
the own index, and pattern kernels that the user writes by hand, each with a command and a generator of its
own. With sites the user no longer writes a kernel for AD, so the parts have to meet in one scheme that starts
from **the kernel that NumLean compiled**. This section is the plan; the table says what is done.

**The object is a launch.** `Tensor.ofFnK`, and later `Tensor.map`, `Tensor.zipWith` and the reductions, are each
one launch of a closed kernel (`ofFnK_eq_launch` for the first). The engine sees the launch; its derivative is
launches of programs computed from the kernel. The specification is used for one thing: a site that the scheme
does not cover yet.

**Forward mode is settled**: `Kernel.fwd`, total, one launch for value and tangent. Left: sites whose element is
a small tensor (the same transformation, launched with `runArr`), and vectorized forward mode (`m` directions in
one launch: the tangent buffers get an axis, the item loops over the directions and computes the primal once).

**Reverse mode: every per-element kernel is `local ∘ gather`.** The item `i` computes
`F(i, x[ρ(i, 0)], x[ρ(i, 1)], …)`: a **gather** of the entries it reads (linear in `x`) followed by a **local
function** of the gathered values. This is `PatternKernel`, with one change of who writes it: the split is
computed from the kernel, by a transformation that replaces every read `load x e` of an active buffer by a slot
of the item and is proved to preserve the launch. The pullback is then two steps, and neither depends on how
the kernel was written:

1. **The sweep**: the transpose of the local function (`Stmt.revC`, one reverse sweep with a tape; `slots` where
   the sweep has no transpose). One launch over the items, the primal of the item recomputed: it turns the
   cotangent `w[i]` into the cotangent of every slot of the item. This is the only place where the kernel is
   differentiated, and it is diagonal in the items whatever the kernel reads.
2. **The delivery**: the transpose of the gather, `dx[ρ(i, k)] += a[i, k]`. It is fixed by the **class of the
   read**, decided from the index expression `e`:

   | class | index | delivery | state |
   |---|---|---|---|
   | own | the index of the item (`gid`; the row-major position of a pair) | a store `dx[i] += a[i]`: no two items meet | done for sites (`ReadKind.own`; `gid` also by the derivative program): the mode `one`, or the slot buffer itself |
   | injective | `s · gid + c` (a row `x[i, c]`), a permutation | a store at `ρ(i, k)`: independent because `ρ` is injective | done for rows of sites (`ReadKind.block`). An input that has all the slots of the kernel is delivered with no launch: the slot buffer is its cotangent (`PatternKernel.ofSlots`, `Rev/PatternDirect.lean`); with other inputs next to it, by a gather launch (a store from the sweep with several outputs is open, ask 4 and 7) |
   | axis | one index of a pair (`x[i]`, `y[j, c]` of the item `(i, j)`) | a reduction over the other axis: one work item per entry sums its row (its column) of slots, the stores independent | done for sites over pairs (`ReadKind.axisFst`, `axisSnd`); three axes open |
   | broadcast | the same entries for every item (a scalar, a small array of coefficients) | a reduction over the items | done for the scalar parameters of sites (`ReadKind.scalar`), which covers a small tensor read at constant indices (`a[0] + a[1] * x[i]`: `compile_ofFn` makes each such read a scalar parameter); an array read at an index computed in the item is the table class |
   | stencil | `gid + off` on a grid | the gather with the opposite offsets | done for hand-written patterns (`shiftN`, zero beyond the boundary); for sites, the offsets `c ≥ 0` of a launch with one axis whose reads are all in range (`ReadKind.offset`), and the neighbours at a distance of either sign under their guards, zero outside, on a line (`ReadKind.shift`) and along an axis of a grid (`ReadKind.shiftFst`, `shiftSnd`); diagonal neighbours, three axes and other boundary rules are open |
   | table | an index read from a buffer | the gather through the transposed table when it is given; else `Tensor.scatterAdd` of the slot cotangents on the host | done for a given transpose; scatter open |
   | loop | an index that depends on a loop variable of the item | reduction, or scatter, per iteration | open (below) |

   A store class can share the launch of the sweep (one launch with an output per active input). The other
   classes are a second launch or a host operation on the slot buffer.

The own index by the derivative program (`Rev/Local.lean`, `Diagonal.lean`, `Map.lean`) stays for work-group
programs that are not per-element kernels (`axpy 64`). For a site it is the scheme above with the identity
pattern, and it will be replaced by it: the sweep costs one launch for all active inputs, the derivative program
one launch each.

**What blocks which kernels.**

* *Index forms.* `compile_ofFn` writes the own index of a launch over a pair as
  `gaxis 2 1 + m · gaxis 2 0` with `m` a parameter. That it is `gid` is a fact about the launch (the grid is
  `[n, m]` and the parameter is `m`), not about the program, so a syntactic check cannot see it. Either NumLean
  emits `load x gid` for a read at the index of the launch (asked below), or the split carries the fact as a
  hypothesis that the site proves. The second is done for two axes (`DimOK`: a list of parameters, each with
  the multiple of the extent that it holds, which covers `x[i, j]` and `x[i, j, c]` of the item `(i, j)`).
  Launches with three axes need the same for two extents.
* *Loops.* A loop with literal bounds is its iterations ("The row of the item in a small tensor, and in a fold"
  above). `KMeans.minDists` reads `points[i, l]` and `centroids[j, l]` under loops over `l < d` and `j ≤ k` with
  `d`, `k` numbers of the launch. The slots of an item are then not a fixed list. The sweep needs the transpose of
  an accumulation loop (`s := s + f(l)`: its iterations are independent, so the transpose is a loop too and
  needs no tape of the loop), slots indexed by the loop variable, and a delivery that accumulates inside the
  item (a reduction into a small array, per group, then over the groups). None of this exists.
* *Elements that are small tensors* (`Ba.reprojErr`: a row of `R^[p, 2]` per item, cameras read as rows through
  a table): the sweep exists for several outputs (`outs`); the reads are block reads through a table.
* *Operations without a derivative everywhere* (a division by a differentiated value, `sqrt`, `log`, `abs`,
  `min`, `max`, a comparison of differentiated values; a division by a value that is not differentiated asks
  for nothing, `RBin.asks`): the launch does not pass the check, and its rules take the conditions as premises
  ("Operations that have a derivative under a condition" above). What is open there: the conditions at the
  reads of the launch instead of at every value (a premise `∀ i, y[i] ≠ 0` for a read of data), and the same
  for the own-index launch, so that a site with own reads keeps its one launch. A call of a primitive of
  NumLean's library with a derivative everywhere (`tanh`, `fma`) passes the check: its rule accepts the
  primitive by its library operation (`PrimRule.total`, by `Prim.lib_spec`).

**The generators.** `kernel_fwd`, `kernel_rev` (`Fwd/Command.lean`) and the pattern commands
(`Rev/PatternCommand.lean`) write their definitions and proofs as syntax, argument by argument. With one scheme
they become one meta-program over a description of the launch (the kernel, the tuples, which entries are active,
the class of every read), which builds terms and applies generic theorems; the user commands stay as its
front ends. The cost per site (seconds, most of it elaboration of syntax and unification of tuples) goes with
it.

**Asked of NumLean** (not changed from here; each with where it was hit):

1. *A typed launch from scalar-generic code for a kernel with a buffer of integers.* `Host.plainSig` wants every
   buffer real, so a generic `Tensor.ofFnK` whose kernel reads a lookup table is an error of `kernel_extern`
   even under `@[jit_precompile Float64]`. Hit: `Ht.baryResiduals` (three lookup maps of the mesh), which keeps
   its second `Float64` definition for this reason. Also every kernel site that reads through a lookup table:
   `Tensor.ofFnK fun i => x[t.get i] * y[i]` with `t : Tensor.LookupMap n m` has no certificate (`kernel_extern`:
   "a typed launch into the JIT needs a kernel with a plain signature"), so the table class of reads cannot be
   reached from a site (2026-12-10). Proposed: `int64_t*` operands in the typed launch.
2. *Compiled launches of a constant kernel from generic code* (`Kernel.run`, `runAll` of a closed kernel at a
   host float: now the uniform launch of `KernelOps`, compiled at the first call, about 2 µs of fixed cost; a
   compiler at run time). Hit: every derivative launch. Proposed: `@[jit_precompile]` (or an elaboration hook)
   for a definition whose body is a launch of a closed kernel, as for `ofFnK` sites. The uniform launch also
   runs on one thread (`team = 1` in `jitFresh`, `Host/Jit/KernelOps.lean`), whatever `NUMLEAN_THREADS` says:
   the sweep and the gathers of a large site do not scale with the cores, the forward launch of the site does.
   Proposed with the same change: the team of the typed launch.
3. *`load x gid` for a read at the index of the launch*, whatever the index type (now the row-major arithmetic
   over `gaxis` and a parameter). Hit: `sq2` in `Site/Example.lean`; every site over a matrix.
4. *A per-element kernel with several outputs* (already under "Open"): one launch for the sweep and the stores
   of the own and injective classes.
5. *An accumulating store with an order* (`out[dest] += v`, the terms added in the order of the items), or a
   reduction of small arrays over the items: the delivery of the table and loop classes inside a kernel. Today
   the choice is a transposed table or `Tensor.scatterAdd` on the host.
6. *A site with a scalar parameter does not compile at a concrete float type.* The generated
   `<f>.jitOfFn_1.impl` passes the parameter as `unsafeCast a` to `launch32`/`launch64`; specialised at
   `Float64` the IR check of the compiler refuses it (`compiler IR check failed at
   f.jitOfFn_1.impl._at_.….spec_0. Error: unexpected type 'float', object expected`). Hit: `#eval` (and a
   monomorphic `def`) of `fun (a : R) (x : R^[n]) => Tensor.ofFnK fun i => a * x[i]` at `Float64`; the same
   with a natural number cast to `R`. A site without parameters is fine, and so are the derivative launches
   (they do not go through `impl`), which is why `blend` in `Site/Example.lean` is compared with the function
   written with `Tensor.ofFn`. Proposed: convert the scalar through `HostScalar` (or a boxed cast) instead of
   `unsafeCast` on an unboxed value.

7. *A compiled launch with several outputs.* On the host, `Kernel.runAll` with two outputs is run by the
   interpreter (`Host/Jit/KernelOps.lean`: compiled code for one output only), and the interpreter stops the
   program above `semanticsSmall = 2^16` work items. Hit: the derivative program of forward mode, whose outputs
   are the value and the tangent; before the work-around below, the pullback of a map over 16 000 entries took
   0.37 s. Proposed: `launchNewWith`/`launchWith` compiled for a list of outputs. With it `fwdDerivImpl` goes
   away and the value and the tangent are one pass again.

8. *`Tensor.map` and `Tensor.zipWith` with `tanh`.* `compile_map` knows `abs`, `sqrt`, `exp`, `log`, `sin`,
   `cos`, `min`, `max`; `x.map fun a => ROps.tanh a` is an error ("compile_map: unsupported term"), while
   `Tensor.ofFnK fun i => ROps.tanh x[i]` compiles to the call of `Lib.tanh`. Hit: the probe of `tanh` sites
   for this document. Proposed: the same translation in `compile_map`.

9. *An access pattern whose number of slots is a number of the launch.* `AccessPattern.slots : Nat`
   (`Kernel/Relation/AccessPattern.lean`) is fixed when the pattern is written, and the slot buffer is
   `i * slots + k`. A read inside a loop whose bound is a size of the launch (`points[i, l]` for `l < d`,
   `centroids[j, l]` for `j ≤ k`, `l < d` in `KMeans.minDists`) has a number of slots per item that is known only
   at the launch, so it is no pattern, whatever the reader of the site does. Hit: every loop of `kmeans` (and the
   coordinate loops of `gmm`), 2026-12-10. Proposed: `slots : {Γ : List Ty} → Expr S Γ .int` (an expression of
   the parameters, as `fcount` already is), with `Computes.fcount_le` against its value; the slot buffer is then
   allocated at the launch. Together with ask 5 (an accumulating store), which the broadcast read
   `centroids[j, l]` needs to be delivered without a slot buffer of `n · (k + 1) · d` entries.

## Compiled launches (2026-12-09)

What the compiled code of a derivative runs, and three things that made it slow. Measured with `sitebench`
(`Benchmarks/NumLeanADSiteBench.lean`): the value and the pullback of one cotangent, through the launches and
through the differentiated specification (`autodiff.kernelSites false`, loops of the host).

* **The launch of two outputs is interpreted** (item 7 above). `foo.fwdDeriv` is logically one launch of the
  derivative program, `runAll`, and the theorems are about that. Its compiled code is `foo.fwdDerivImpl`
  (`@[csimp]`, `foo.fwdDeriv_eq_impl`): the launch `foo` and the launch of the program of the tangent output
  alone, `Kernel.selectOut` (`Kernel.Lemmas.runAll_two_snd`, `fwd_runAll_fst`, `Fwd/Launch.lean`). Two launches
  of one output, both compiled; a pullback that uses the tangent only runs one of them.
* **The kernel object of a pattern launch was built at every call.** `PatternKernel.run`, `tanRun`, `slotBuf`,
  `slotBufTape`, `gather` and `pullOne` computed their program (`K.forward.toKernel`, `(K.tapeK st).toKernel`,
  …) inside the function, where `K` is an argument; the memo of the host then hashed and compared the new object
  with the kept one. About 100 µs per call. They now take the object as an argument with a default (`obj`,
  `hobj : obj = …`, the idiom of `ElemKernel.run`): the default is elaborated at the call, where `K` is a
  constant, so the object is a closed term that the compiled code builds once. For `pullOne` the number of axes
  of the items is `q.size` of the rank of the index type instead of `sh.toList.length`, which is not closed
  when the extents are variables.
* **Three launches for a read of the item's own row.** The value, launch A (the cotangents of the slots) and
  launch B (the gather), which for such an input copies the slot buffer. It is no longer run ("No launch B for
  a direct input" above): the pullback is launch A and a view.

Indicative numbers only: the machine was running other jobs (load average 4 to 9), one thread
(`NUMLEAN_THREADS=1`, pinned). µs, median of 20, value and pullback:

| site | items | launches | specification |
|---|---|---|---|
| `gray` (row of three channels, two axes) | 1 024 | 12 | 9 |
| | 16 384 | 42 | 131 |
| | 262 144 | 801 | 2 361 |
| `weighted` (row of two and a vector) | 1 024 | 9 | 3 |
| | 16 384 | 38 | 46 |
| | 262 144 | 649 | 767 |
| `smooth` (map, `v² + 2 sin v`) | 1 024 | 15 | 13 |
| | 16 384 | 233 | 229 |
| | 262 144 | 4 116 | 3 758 |

Before these changes the pullback alone took 487, 821, 1 512 µs (`gray`), 323, 821, 1 625 µs (`weighted`) and
13 ms, 367 ms, 929 ms (`smooth`) at 1 024, 16 384 and 65 536 items. With launch B still run, `weighted` took 98
µs at 16 384 items and `gray` 82 µs. What is left at 1 024 items is the fixed cost of two launches of a kernel
made at run time (item 2 asked of NumLean). `smooth` is two passes of `sin` and `cos` on either side.

**A read along an axis is not faster than the specification yet** (2026-12-10; a later run of the same kind,
load average 5, so compare the two columns of a row and not the rows of the two tables). `pdist`: the squared
distances of all pairs of `n` points and `n` centres of the plane, differentiated in the centres.

| site | items | launches | specification |
|---|---|---|---|
| `pdist` (rows of two along each axis, pullback in the second) | 1 024 | 29 | 13 |
| | 16 384 | 159 | 201 |
| | 262 144 | 4 264 | 3 206 |

The pullback of the specification is one pass over the items that accumulates into the `2 n` entries of the
centres. The launches are the sweep, which writes the cotangents of the slots of every item (`2 n²` numbers),
and a launch over the entries of the centres, each of which walks a column of that buffer: at 262 144 items the
buffer is 4 MB and the walk has a stride of 8 kB. A read along the first axis walks rows and has no such cost.
What the class wants is the pass of the specification, as a launch: the sweep adding into the cotangent of the
centres, per thread, and a sum of the threads at the end. That is the reduction of small arrays over the items
asked of NumLean (item 5); until then the axis classes are covered and correct, and the scheme is the general
one (one sweep, one delivery per input), not the fastest one for this class.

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
* `Lemmas.hasAdjoint_tanRun_direct`, `hasAdjoint_tanRun_tape_direct`, `hasAdjoint_tanRun_slots_direct`: for a
  direct input with all the slots, the slot buffer over the index type of the input (`ofSlots`) is the adjoint,
  without launch B. `AccessPattern.Lemmas.Direct.bwd_eq` is what `Direct` says of a relation that the pattern
  computes.
* `Rel.Lemmas.axisFst_transposed`, `axisSnd_transposed`, `AccessPattern.Lemmas.axisFst_computes`,
  `axisSnd_computes` (`Rev/PatternAxis.lean`): the reads along one axis of a launch over pairs are relations with
  their transposes, and the patterns compute them when their parameters hold the number of items and the extent
  of the second axis. `ReadKind.Lemmas.slotVal_of_slot` has the two kinds, so `ofSite_run` covers them.
* `Rel.Lemmas.offset_transposed`, `AccessPattern.Lemmas.offset_computes` (`Rev/PatternOffset.lean`): the read at
  a fixed offset, for a tensor with `n + c ≤ m` entries.
* `tanhRule_correct`, `fmaRule_correct` (`Fwd/Rules.lean`): the derivative rules of the two real primitives of
  NumLean's library; `PrimRule.total_ok`: a rule that accepts a primitive by its library operation holds at every
  argument, so `Expr.Lemmas.smooth_of_smoothCheck` covers calls of them at differentiated values.
* `RBin.hasTan'` (`Fwd/ExprCorrect.lean`): the tangent of a binary operation under the condition that the activity
  of its operands asks for (`RBin.asks`); a quotient by a family that is constant near the point needs none.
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
