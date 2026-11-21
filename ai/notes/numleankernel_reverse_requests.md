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

## N6. After the first use of N1 to N4 (2026-11-21, NumLean `kernel-port` at `76eecb4c`)

What `NumLeanADKernel/Rev/Pattern*.lean` used: N1 as `StoreKernel.runInPlace` with
`StoreKernel.Lemmas.inPlace_of_own`; N2 for the tables; N3 as it is (`Computes`, `read_fwd`, `read_bwd`,
`slot_lt`, `Rel.Lemmas.Transposed.sum_eq`, `Lemmas.accSum_eq_sum`); N4 as `Body.toAssign` with the slot values a
parameter of the local function (`SubstAt` is not used yet: launch A runs the local function at its own item).
The requests below are what was written on the AD side for lack of them, or what blocks the next step. None
blocks what is done.

**N6.1 A pattern in a signature with more buffers.** `p : AccessPattern S` is used in three signatures (the
forward program, launch A, launch B: `S` with one or two buffers in front). Today every expression is moved
separately: `(p.fwd .gid (.litInt k)).subst σ`, with the argument expressions chosen before the move, because
a pattern cannot be moved as a whole (its fields take argument expressions of the target). Needed:

    def AccessPattern.lift (p : AccessPattern S) (σ : Subst S S' []) : AccessPattern S'
    theorem AccessPattern.Lemmas.Computes.lift (h : p.Computes r encI encJ c) (ha : σ.Agree c c' ()) :
        (p.lift σ).Computes r encI encJ c'
    theorem AccessPattern.Lemmas.ReadsOnly.lift (h : p.ReadsOnly bufs) :
        (p.lift σ).ReadsOnly (the positions of `σ.buf` of `bufs`)

It needs the instantiation of a local of an expression by an expression (the argument), which `Subst` does not
have.

**N6.2 Patterns on flat tensors.** Proved on the AD side (`Rev/PatternInstances.lean`), better placed in
`Scatter/AccessPatternLemmas.lean`:

    def Rel.relabel (r : Rel I' J') (eI : I ≃ I') (eJ : J ≃ J') : Rel I J
    theorem Rel.Lemmas.relabel_transposed (h : r.Transposed) : (r.relabel eI eJ).Transposed
    theorem AccessPattern.Lemmas.Computes.relabel (h : p.Computes r encI' encJ' c) (eI) (eJ) (encI) (encJ)
        (hI : ∀ i, encI i = encI' (eI i)) (hJ : ∀ j, encJ j = encJ' (eJ j)) :
        p.Computes (r.relabel eI eJ) encI encJ c
    -- the stencil on a line, between `Fin n` and `Fin m` numbered by themselves
    theorem AccessPattern.Lemmas.shift1D_computes … :
        (shiftN (d := 1) (fun _ => nE) (fun _ => mE) s (fun q _ => offE q)).Computes
          (Rel.shift1D n m s off) Fin.val Fin.val c
    -- two axes on row-major positions `Fin (ny * nx)`, `Fin (my * mx)`
    theorem AccessPattern.Lemmas.shift2Flat_computes … :
        (shift2 nyE nxE myE mxE s dyE dxE).Computes (Rel.shift2Flat ny nx my mx s off) Fin.val Fin.val c
    -- a checked table whose number of slots is a number of the program
    theorem AccessPattern.Lemmas.table_computes_of_slots (t : Table) (h : t.check = true) (s : Nat)
        (hs : t.s = s) … : (table s mE nE conn ptr items).Computes (Rel.table t.m s t.n …) Fin.val Fin.val c
    -- the block pattern: the item `i` reads `i * s + k`
    def AccessPattern.block (S : Sig) (s : Nat) : AccessPattern S
    theorem AccessPattern.Lemmas.block_computes (m s : Nat) (c : Ctx R S) :
        (block S s).Computes (Rel.block m s) Fin.val Fin.val c

And for tensors `R^[ny, nx]` (not done on the AD side): `Rel.encPt nx i = (IndexType.toFin i).val` for
`i : Fin ny × Fin nx`, and `ElemKernel.run … (Fin ny × Fin nx)` with `sh.toList = [ny, nx]`.

**N6.3 A tree placed at an item of another launch.** `Subst.atItem σ g` keeps `odim k` of the launch the tree is
placed in. The one-launch adjoint places the local function, written for the launch over the items, in the
launch over the sources, whose extents are other numbers. Needed:

    def Subst.atItemOf (σ : Subst S S' Δ) (g : Expr S' Δ .int) (od : Nat → Expr S' Δ .int) : SubstAt S S' Δ
    theorem SubstAt.Lemmas.agree_atItemOf … (hg : g.eval c' δ = (c.gid : Int))
        (ho : ∀ k, (od k).eval c' δ = ((c.odims.getD k 1 : Nat) : Int)) : (σ.atItemOf g od).Agree c c' δ

with `gaxis r k` computed from `g` and `od`.

**N6.4 A per-element kernel in place.** Launch B is one value per work item, stored at the position of the work
item: a per-element kernel. It is written as a `StoreKernel` (count `1`, destination `gid`) only because the
launch in place and its rule exist there. Needed:

    def ElemKernel.runInPlace (k : ElemKernel .real) (params) (ins) (j : Var k.sig.bufs .real) (h : …) :
        Tensor R (Fin (ins.get j).size)
    theorem ElemKernel.Lemmas.inPlace_of_own (k : ElemKernel .real) … (j : Nat)
        (h : ∀ c : Ctx R k.sig, k.body.Loads (fun {_} b p => b.idx = j → p = (c.gid : Int)) c ()) :
        k.toKernel.InPlace params bufs gdims j m
    theorem ElemKernel.Lemmas.getElem_runInPlace … :
        (k.runInPlace params ins j h)[i] = k.evalAt params (Ins.views _ ins) i.val gdims

**N6.5 The slot buffer as the storage of a launch of small arrays.** Used as it is
(`ElemKernel.runFlat`, `getElem_runFlat`: the scalar `w g + c`); the type of the result is
`Tensor R (Fin (axesSize gdims * out.outWidth))`, and `(Ty.vec s).outWidth`, `(h(s)).numel` and `s` are equal by
`rfl` only: `simp` and `rw` stop at them (a `Fin (h(s)).numel` where a `Fin s` is expected is "not type-correct
at the transparency of instances"). A `@[simp]` lemma `(h(n)).numel = n` and `Ty.outWidth (.vec n) = n` would
do; on the AD side every statement is written with `Fin (h(K.pat.slots)).numel`.

**N6.6 Local copies removed.** `Var.Lemmas.eq_of_idx`, `Env.Lemmas.get_set_self`, `Env.Lemmas.get_set_ne`
(`Run/Internal/SharedLemmas.lean`) and `AnyBuf.Lemmas.read_ofTensor` replace the copies of
`Fwd/StmtCorrect.lean` and `Rev/Map.lean`. The first three are in an `Internal/` module that the AD side
imports, as are `Expr.Lemmas.eval_subst`, `Body.Lemmas.eval_toAssign_nil`, `Expr.Lemmas.loads_subst`
(`IR/Internal/SubstLemmas.lean`, `SubstLoadsLemmas.lean`) and `Bufs.Lemmas.get_append_inr`: if they are meant
for users, a public lemma file should list them.

**Still open from above:** the OpenCL backend for `Kernel` (the device tests of the AD side do not build), and
with it the check that `runInPlace` makes no copy.

## N7. After the use of N6 (2026-11-22, NumLean `kernel-port` at `0b834e61`)

N6.1 to N6.6 are all used (`AccessPattern.lift` in every assembled program, the hosted flat instances with
`Computes.onIndex` and `shift2_computes_toFin`, `Subst.atItemOf` in the one-launch adjoint, `Expr.inst` to
inline lets, `ElemKernel.runInPlace` for launch B, the public lemma files). Nothing below blocks; each is
written on the AD side today and is better placed in NumLean.

**N7.1 Tuples of inputs, one after the other** (`Rev/PatternEval.lean`):

    def Ins.append : {Γ Δ : List Ty} → Ins R Γ → Ins R Δ → Ins R (Γ ++ Δ)
    theorem Ins.Lemmas.views_append (a : Ins R Γ) (b : Ins R Δ) :
        Ins.views (Γ ++ Δ) (Ins.append a b) = Bufs.append (Ins.views Γ a) (Ins.views Δ b)
    theorem Ins.Lemmas.get_append_inr (Γ) (v : Var Δ τ) (a : Ins R Γ) (b : Ins R Δ) :
        (Ins.append a b).get (Var.inr Γ v) = b.get v
    def Bufs.dropFront, theorem Bufs.Lemmas.get_dropFront      -- `Rev/PatternOne.lean`

**N7.2 The view of a tensor over any index type** (`Rev/PatternRev.lean`; `read_ofTensor` is for `Fin n`):

    theorem AnyBuf.Lemmas.read_ofTensor_toFin (x : Tensor R I) (i : I) :
        (AnyBuf.ofTensor x).view.read (((IndexType.toFin i).val : Nat) : Int) = x[i]
    theorem AnyBuf.Lemmas.read_ofTensor_cases (j : Int) :
        (∀ x : Tensor R I, (AnyBuf.ofTensor x).view.read j = 0) ∨
          ∃ i : I, ∀ x : Tensor R I, (AnyBuf.ofTensor x).view.read j = x[i]

**N7.3 The storage of a launch of small arrays over an index type** (`Rev/PatternRun.lean`): the launch with
`w` scalars per item as a tensor over `O` with `nI * w = nO` (`R^[n, w]` without a copy):

    theorem ElemKernel.Lemmas.getElem_runFlat_reindex (k : ElemKernel out) (params) (ins) (gdims : List Nat)
        (O : Type) [IndexType O nO] (h : axesSize gdims * out.outWidth = nO) (o : O) :
        ((k.runFlat params ins gdims).reindex (J := O) h)[o]
          = out.scalar (k.evalAt params (Ins.views k.sig.bufs ins) ((IndexType.toFin o).val / out.outWidth) gdims)
              ((IndexType.toFin o).val % out.outWidth)

A per-element kernel with **several output buffers** (a `runAll` of `ElemKernel`s that share a body) would give
the outputs of a pattern kernel as a tuple of tensors; today they are interleaved.

**N7.4 Bodies** (`Rev/Pattern.lean`, `Rev/PatternSweep.lean`): `Body.mapRet` with `Body.Lemmas.eval_mapRet`;
`Body.inline? : Body S Γ τ → Option (Expr S Γ τ)` (the lets replaced by their expressions, `none` at a
`Body.seq`) with `Body.Lemmas.eval_inline`.

**N7.5 The broadcast pattern** (`Rev/PatternBroadcast.lean`): `Rel.broadcast m : Rel (Fin m) (Fin 1)`,
`AccessPattern.broadcast S m`, `broadcast_computes`: a scalar that every item reads.

**N7.6 Loads that do not depend on the stores issued** (`Rev/PatternOne.lean`):
`Stmt.Lemmas.loads_ws_irrel` and `Write.Lemmas.list_eq_of_outs_nil` (a statement of a signature without outputs
issues no store), used to prove `InPlace` of a per-element kernel whose body has loops.

**N7.7 `(h(n)).numel` and `n`** are still two forms of one number in the types of slot arrays
(`Fin (h(K.slots)).numel`): `rw` with a hypothesis `k < K.slots` does not find `k < (h(K.slots)).numel`. The
`@[simp]` lemmas of N6.5 are used; an `abbrev`-level identification (or `Ty.vec n` with `Fin n` components in
`Expr.vofFn`) would remove the casts-by-`show`.

**Still open:** the OpenCL backend for `Kernel` (no device run of any launch of the AD side; `runInPlace`
without a copy is unchecked).
