# What reverse mode of work-group programs needs from NumLeanKernel

Written 2026-11-24 from the NumLeanAD worktree `NumLeanAD-exp-kernel` (branch `exp/kernel-ad`), against
NumLeanKernel `e1a7af5`. For the agent that merges NumLeanKernel into NumLean. The design it serves is in
`ai/notes/kernel_reverse_design.md` of the same worktree; the forward-mode requests are in
`ai/notes/numleankernel_requests.md`.

## The short answer

**No new constructor of `Expr`, `Stmt`, `WStmt` or `Ty` is required.** The owner decided that access patterns
are declared *outside* the IR, so that users can add their own. What reverse mode needs is around the IR: one
launch (N1), integer buffers in work-group programs (N2), an interface on the relations (N3), a piece of the
front end (N4), and five conventions that exist today and must survive the merge (N5).

So the IR can be merged as it is. Please keep the contract of the forward-mode note: say so in the commit
message when a constructor of `Expr`, `Stmt`, `WStmt` or `Ty` is added or changed (about ten inductions in
`NumLeanADKernel/Fwd/` list all the cases, and reverse mode will add as many).

## The design in ten lines, so that the requests make sense

A kernel that supports reverse mode is not written as a raw `WKernel`. It is written as

* **access patterns** for its differentiated inputs: an index map given in both directions with one law
  (`Rel`, `Scatter/Relation.lean`). Own index, a stencil shift, a connectivity table, a dense row are instances;
  users add more. A library family (the tiled product) may instead declare which member of the family is its
  transpose;
* **a local function**: what one work item computes from the values in its slots. It reads no differentiated
  buffer and stores nothing: plain statements over private variables.

From these, the forward program is assembled (load the slots, run the local function, store). Reverse mode
differentiates the local function alone (no load, no store, no race), and assembles either

* *two launches*: launch A, of the shape of the forward program, stores the cotangent of every slot into a slot
  buffer at `i * s + k` (each work item writes its own locations); launch B, one work item per source `j`, adds
  the entries of the slot buffer that the transposed relation lists, in a fixed order; or
* *one launch*: the work item of the source `j` recomputes the local function of every destination that reads
  `j`.

Both are to be built and compared. In both, every accumulation is a gather with a fixed order of additions.

## N1. A launch of a work-group program that updates a buffer in place

**Why.** Every pullback accumulates: `dx[j] := dx₀[j] + (sum)`. Today a work item cannot read an output, so
`dx₀` is passed as an input buffer and as the initial output (this works: `axpyIn` in
`NumLeanADKernel/Fwd/CommandExample.lean`). On a device `WKernel.run` then copies the buffer, because it is
shared between an input and the output. For reverse mode that is one copy of every cotangent buffer per launch.

**What exists.** For store kernels: `InPlace` and `StoreKernel.runInPlace` (`Scatter/Store.lean`).

**Needed.** The same for `WKernel`, for `run` and `runAll`: an input buffer is declared to be the same storage
as an output, under a proposition that makes the reference semantics (reads see the old contents) equal to what
the device does (reads see the current contents). The proposition that reverse mode can prove is the simple
one: *a work item reads the aliased buffer only at locations that no other work item stores to, and not after
its own store there*. Launch B and the map case satisfy it by construction (one read and one store, at the
work item's own index).

**Not requested:** an `Expr` that reads an output. It would be an IR change for the same effect.

## N2. Buffers of integers as inputs of work-group programs

**Why.** A table pattern reads its indices from buffers: the connectivity `conn` in the forward direction, the
pointer and the items of the transpose (`ptr`, `items`) in the backward one.

**What exists.** `Expr.load` is typed by the buffer, `AnyBuf.ints` carries a proved range, `Table.ptrBuf?`,
`itemsBuf?`, `connBuf?` build the buffers, and the per-element kernels take `back : rel[s]` in their header.
I found no work-group program with an integer buffer or a relation in its header, and `PLAN.md` lists "integer
buffers in work-group kernels" as not done.

**Needed.** Integer buffers as inputs of `WKernel`, through the whole path: the header of `workgroup%` (or
whatever replaces it), `Ins`, the integer analysis with the ranges of the buffers, the OpenCL launch (a buffer
kept on the device, not uploaded per launch), the C backend. With that, the 32-bit launch that the mesh gather
has today should hold for work-group programs too.

## N3. An interface on a relation: its index maps as IR

**Why.** `Rel I J` is mathematics: `fcount`, `fwd`, `bcount`, `bwd` as Lean functions, with the law
`Rel.Transposed` and `Rel.Lemmas.Transposed.sum_eq`. To assemble a program from a pattern, each of the four
must also exist **as IR that computes it**, with the lemma that says so. For the stencil this is there in one
direction as a kernel function (`shiftIdx` with the specification `Rel.shiftFlat`; the backward enumeration is
the same function with the offsets negated). For the table it is loads of `conn`, `ptr`, `items`.

**Needed.** For every relation instance of the library (`shiftN`, `shift2`, `table`, and the identity), in a
form that a user can provide for a relation of their own:

* expressions, in any signature that has the relation's parameters and buffers, for: the number of slots of an
  item, the flat index that slot `k` of the item `i` reads (`-1` for nothing), and the same two for the
  transposed direction (there the result is a destination and its slot, so a position `i * s + k` in the slot
  buffer, or `-1`);
* for each, the lemma `eval = (the field of Rel, encoded)`, in every model;
* the law `Rel.Transposed` (exists for the instances above).

A structure that bundles these (an `AccessPattern`, say) is the user-facing interface: "a family of access
patterns with their transposes". I can define the structure on the AD side if you prefer; what I cannot do from
there is prove the lemmas about `shiftIdx` and about the table buffers without duplicating your proofs. The
item `i` and the slot `k` must be **arguments** (expressions), not `Expr.gid` and a loop variable baked in: the
one-launch variant evaluates the forward index of *another* item.

Family members with a declared transpose (the tiled product: `dA = W Bᵀ` is the product with other layouts) need
nothing here beyond what they have: the entry theorems (`Gemm.entry`, `getElem_scatterOpt`, …) are the
specification that the adjoint identity is proved from.

## N4. The front end: a local function without a launch around it

**Why.** The local function is statements over private variables in a given signature (parameters and buffers
that are not differentiated), with the slot values and the index of the item as locals it is given. Today the
notation produces a whole `WKernel` (`workgroup%`), or a `KFun` with a specification and a proof (`kernel_fn`).

**Needed.** The body notation with a header that declares only: the signature (parameters, buffers), the locals
that are given (name and type), and the result (a local it assigns, or `return`). The output is a
`Stmt S Γ` (or a function from the variables of the given locals to it, as `KFun.impl`). No specification, no
proof. `kernel_fn` must have this inside already; it needs to be reachable on its own.

In such a body the index of the work item is a given local, not `gid`. If that is awkward for the notation, the
alternative is a function `Expr.substGid` / `Stmt.substGid` (replace `Expr.gid` and `Expr.gaxis` by
expressions) with its evaluation lemma. Either is fine.

## N5. What exists and must stay

* **A load outside its buffer is zero, a store outside its output is dropped.** The "nothing" of a relation is
  the index `-1`; both launch A and launch B rely on it.
* **Several outputs from one launch** (`WKernel.runAll`, `IndependentAll` as a conjunction over the outputs,
  `getElem_runAll`). An adjoint has one output per differentiated input.
* **Private small arrays** (`Ty.arr`, `setComp`, `comp`): the tape of a loop inside a work item.
* **Loops whose trip count is a Lean number** (`for%`, staged). A loop of a local function whose trip count is
  only known at the launch cannot be taped in a private array; reverse mode will refuse it (or recompute).
  Nothing to change, but a staged loop must stay an ordinary unrolled sequence that the transformation sees.
* **A buffer may be an input and the initial output of the same launch** (the reference reads the old
  contents). N1 makes it fast; until then it is what makes accumulation correct.

## Not needed

* A scatter-add statement, atomics, or colourings: every accumulation is a gather.
* A reduction construct in the IR: the sum over the slots of a work item is a loop, and the sum over all work
  items (the cotangent of a scalar parameter) is a second launch of `sumPartials`.
* Relation loops as IR in work-group programs: the loop over the slots is assembled from N3.

## Order of use on the AD side

1. Own index and scalar parameters: needs nothing above (N1 would remove a copy).
2. Stencil shifts: N3 for `shiftN`, N4.
3. Tables: N2, N3 for `table`.
4. Families with a declared transpose: nothing new.
