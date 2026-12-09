/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.Transform
public import NumLean.Kernel.Relation.AccessPatternLemmas
public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.Run.ElemKernel

/-!
# A kernel given as access patterns and a local function

The kernels that reverse mode covers beyond the own-index case are not raw programs. A `PatternKernel` is

* **a list of access patterns** `pats` (`AccessPattern`, NumLean's `Relation/AccessPattern.lean`), one per
  differentiated input: which entries of the input the item `i` reads, slot by slot, given in both directions;
* **a local function** `fn`: what one item computes from the values in its slots. It is the body of a per-element
  kernel whose first parameters are the small arrays of the slot values, one array per differentiated input
  (`real[slots]` each); it does not see the inputs, and it may read the other buffers and parameters of the
  kernel anywhere. Its value is a small array of `outs` reals: the outputs of the item.

The programs that are assembled from the two keep the slot values of all the inputs in one small array of
`K.slots` reals (the slots of the first input, then those of the second, …; the input number `a` starts at
`K.off a`), and the local function reads its arrays as slices of it (`sliceE`).

* `PatternKernel.forward`: the item `i` loads its slots (`x[fwd(i, k)]`, zero for nothing), runs the local
  function, and returns its value. A per-element kernel over the buffers `xs ++ bufs`;
* `PatternKernel.tanK` (**forward mode**): the item loads its slots and the slots of the tangents of the inputs,
  runs the derivative of the local function once (`Stmt.fwd`), and returns the tangent of its value. A
  per-element kernel over `xs ++ dxs ++ bufs`;
* `PatternKernel.slotCot` (**launch A**): the item `i` loads its slots, and for every slot `k` runs the
  derivative of the local function in the direction of the slot `k`; the cotangent of the slot is the dot product
  of the tangent of the outputs with the cotangents `w[i, ·]` of the outputs. The flat storage of the launch is
  the slot buffer: the cotangent of the slot `k` of the item `i` is at `i * K.slots + k`. A per-element kernel
  over `w :: xs ++ bufs`: one writer per location;
* `PatternKernel.gatherT p off` (**launch B**, one per differentiated input: `p` is its pattern and `off` the
  position of its slots): the item `j` (a source) returns `dx[j] + ∑ a[bwd(j, k')]` over its backward slots, in
  the order of the slots: the transposed gather of the slot buffer `a`, accumulated into the cotangent `dx`. A
  per-element kernel over `a :: dx :: bufs`, whose launch stores into `dx` itself (`ElemKernel.runInPlace`).

This file has the definitions only. What the programs compute, in every model, is in `Rev/PatternEval.lean`;
that `tanK` and `slotCot` compute the derivative of the local function is in `Rev/PatternDeriv.lean`; the launches
are in `Rev/PatternRun.lean` and the theorems of forward and reverse mode in `Rev/PatternRev.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- **The body with its returned expression mapped.** -/
def Body.mapRet {S : Sig} {τ τ' : Ty} (f : {Γ : List Ty} → Expr S Γ τ → Expr S Γ τ') :
    {Γ : List Ty} → Body S Γ τ → Body S Γ τ'
  | _, .ret e => .ret (f e)
  | _, .letMut e rest => .letMut e (rest.mapRet f)
  | _, .seq s rest => .seq s (rest.mapRet f)

/-- **A body of reals as a body of small arrays with one component**: the form of the local function of a
`PatternKernel` with one output. -/
def Body.vec1 {S : Sig} {Γ : List Ty} (b : Body S Γ .real) : Body S Γ (.vec 1) :=
  b.mapRet fun e => .vofFn fun _ => e

/-- One buffer of reals per entry of a list: the variables of the buffers, in the order of the list. -/
def xVarsOf {α : Type 2} : (ps : List α) → List (Var (ps.map fun _ => Ty.real) .real)
  | [] => []
  | _ :: ps => .here :: (xVarsOf ps).map .there

/-- **The slices of a small array as expressions**: for a list of lengths `sl p`, the variable number `a` of the
list of the arrays is the array of the components `off + (lengths before a) + k` of `v`. -/
def sliceE {S : Sig} {Δ : List Ty} {n : Nat} {α : Type 2} (sl : α → Nat) (v : Expr S Δ (.vec n)) :
    (ps : List α) → (off : Nat) → {τ : Ty} → Var (ps.map fun p => Ty.vec (sl p)) τ → Expr S Δ τ
  | _ :: _, off, _, .here => .vofFn fun k => .comp v (.litInt ((off + k.val : Nat) : Int))
  | p :: ps, off, _, .there u => sliceE sl v ps (off + sl p) u

/-- **A kernel as access patterns and a local function.** `params` and `bufs` are the parameters and the buffers
that are not differentiated (the tables of the patterns are among `bufs`); the differentiated inputs are not in
the signature: the programs that are assembled put them in front of `bufs`, one buffer per pattern. -/
structure PatternKernel : Type 2 where
  /-- The parameters. -/
  params : List Ty
  /-- The buffers that are not differentiated. -/
  bufs : List Ty
  /-- For every differentiated input: which of its entries an item reads. -/
  pats : List (AccessPattern { params := params, bufs := bufs })
  /-- The number of outputs of an item. -/
  outs : Nat
  /-- What an item computes from the values in its slots: the first parameters are the small arrays of the slot
  values, one per differentiated input. -/
  fn : Body { params := (pats.map fun p => Ty.vec p.slots) ++ params, bufs := bufs } [] (.vec outs)

namespace PatternKernel

/-- **A pattern kernel with one output**, from a local function of reals. -/
def ofReal (params bufs : List Ty) (pats : List (AccessPattern { params := params, bufs := bufs }))
    (fn : Body { params := (pats.map fun p => Ty.vec p.slots) ++ params, bufs := bufs } [] .real) :
    PatternKernel where
  params := params
  bufs := bufs
  pats := pats
  outs := 1
  fn := fn.vec1

variable (K : PatternKernel)

/-- The signature of the patterns: the parameters and the buffers that are not differentiated. -/
@[reducible] def base : Sig := { params := K.params, bufs := K.bufs }

/-- The types of the slot arrays of the local function, one per differentiated input. -/
@[reducible] def slotTys : List Ty := K.pats.map fun p => Ty.vec p.slots

/-- The buffers of the differentiated inputs. -/
@[reducible] def xTys : List Ty := K.pats.map fun _ => Ty.real

/-- **The differentiated inputs**: the pattern and the buffer of each. -/
def inputs : List (AccessPattern K.base × Var K.xTys .real) := K.pats.zip (xVarsOf K.pats)

/-- The pattern of the input number `a` (the identity pattern beyond the inputs). -/
def patAt (a : Nat) : AccessPattern K.base := (K.pats[a]?).getD (AccessPattern.identity K.base)

/-- The number of slots of an item, over all the inputs. -/
def slots : Nat := (K.inputs.map fun px => px.1.slots).sum

/-- **The position of the slots of the input number `a`** among the slots of an item. -/
def off (a : Nat) : Nat := ((K.inputs.take a).map fun px => px.1.slots).sum

/-- The signature of the local function: the slot arrays, then the parameters. -/
@[reducible] def lsig : Sig := { params := K.slotTys ++ K.params, bufs := K.bufs }

/-- The signature of an assembled program: the buffers `pre` in front of the buffers of the kernel. -/
@[reducible] def sigP (pre : List Ty) : Sig := { params := K.params, bufs := pre ++ K.bufs }

/-- The patterns in the signature of an assembled program: the parameters as they are, the buffers behind the
buffers `pre`. -/
def wk (pre : List Ty) : Subst K.base (K.sigP pre) [] where
  param v := .param v
  buf b := Var.inr pre b
  out o := nomatch o

/-- The local function in the signature of an assembled program: its slot arrays are slices of the local
`slot`. -/
def fnSubst (pre : List Ty) {Δ : List Ty} (slot : Var Δ (.vec K.slots)) : Subst K.lsig (K.sigP pre) Δ where
  param v :=
    match Var.split K.slotTys v with
    | .inl u => sliceE AccessPattern.slots (.var slot) K.pats 0 u
    | .inr u => .param u
  buf b := Var.inr pre b
  out o := nomatch o

end PatternKernel

/-- **The value of the slot `k` of the work item, as an expression**: `x[fwd(gid, k)]` below the number of slots
of the item, zero beyond (and zero where the slot reads nothing: a load at `-1`). The pattern is moved into the
signature of the program along `σ` (`AccessPattern.lift`). -/
def AccessPattern.slotE {S S' : Sig} (p : AccessPattern S) (σ : Subst S S' []) {Δ : List Ty}
    (x : Var S'.bufs .real) (k : Nat) : Expr S' Δ .real :=
  .select (.icmp .lt (.litInt (k : Int)) ((p.lift σ).fcount .gid))
    (.load x ((p.lift σ).fwd .gid (.litInt (k : Int)))) (.litNat 0)

/-- **The position in the slot buffer of a launch with `S` slots per item, `off` slots before those of the
pattern**, of the position `e = i * s + k` that a pattern with `s` slots names; `-1` stays `-1`. -/
def slotPosE {S' : Sig} {Γ : List Ty} (s S off : Nat) (e : Expr S' Γ .int) : Expr S' Γ .int :=
  .select (.icmp .lt e (.litInt 0)) (.litInt (-1))
    (.ibin .add (.ibin .add (.ibin .mul (.ibin .div e (.litInt (s : Int))) (.litInt (S : Int))) (.litInt (off : Int)))
      (.ibin .mod e (.litInt (s : Int))))

namespace PatternKernel

variable (K : PatternKernel)

/-- The slot values of the work item over all the inputs, one expression per slot: `emb` says where the buffer
of an input is among the buffers `pre`. -/
def slotList (pre : List Ty) (emb : Var K.xTys .real → Var pre .real) {Δ : List Ty} :
    List (Expr (K.sigP pre) Δ .real) :=
  K.inputs.flatMap fun px => (List.range px.1.slots).map fun k => px.1.slotE (K.wk pre) (Var.inl (emb px.2)) k

/-- **The slot values of the work item**, as an expression: a small array of `K.slots` reals. -/
def slotE (pre : List Ty) (emb : Var K.xTys .real → Var pre .real) {Δ : List Ty} :
    Expr (K.sigP pre) Δ (.vec K.slots) :=
  .vofFn fun k => (K.slotList pre emb).getD k.val (.litNat 0)

/-- **The forward program**: the work item loads its slots, runs the local function and returns its value. Its
buffers are the differentiated inputs, then the buffers of the kernel. -/
def forward : ElemKernel (.vec K.outs) where
  sig := K.sigP K.xTys
  body :=
    .letMut (K.slotE K.xTys id) <|
    .letMut (.vconst (.litNat 0)) <|
    .seq (K.fn.toAssign (K.fnSubst K.xTys (.there .here)) (.here : Var [.vec K.outs, .vec K.slots] (.vec K.outs))) <|
    .ret (.var .here)

/-! ### The derivative of the local function -/

/-- The locals of the statement of the local function: a counter, the result, the slot values and the
cotangents of the slots (which the statement does not touch). -/
@[reducible] def srcCtx : List Ty := [.int, .vec K.outs, .vec K.slots, .vec K.slots]

/-- The local function among these locals: its slot arrays are slices of the local number `2`. -/
def localSubst : Subst K.lsig K.base K.srcCtx where
  param v :=
    match Var.split K.slotTys v with
    | .inl u => sliceE AccessPattern.slots (.var (.there (.there .here))) K.pats 0 u
    | .inr u => .param u
  buf b := b
  out o := nomatch o

/-- **The statement of the local function**: it assigns the value of the local function at the slot values in
the local number `2` to the local number `1`. -/
def localStmt : Stmt K.base K.srcCtx :=
  K.fn.toAssign K.localSubst (.there .here)

/-- The locals of the derivative of the statement: the counter, the result and its tangent, the slot values and
their tangent, the cotangents of the slots. -/
@[reducible] def tanCtx : List Ty :=
  [.int, .vec K.outs, .vec K.outs, .vec K.slots, .vec K.slots, .vec K.slots]

/-- Where the locals of the statement and their tangents are in the derivative: the result and the slot values
have a tangent. -/
def tanMap : VMap K.srcCtx K.tanCtx :=
  ((((VMap.id : VMap [] []).keep (.vec K.slots)).dual (.vec K.slots)).dual (.vec K.outs)).keep .int

/-- The maps of the signature of the patterns for the derivative of the local function: nothing of the
signature is differentiated (the slot values are locals). -/
def tanSMap (rules : List PrimRule) : SMap K.base K.base where
  params := VMap.id
  bufs := VMap.id
  outs := VMap.id
  rules := rules

/-- **The derivative of the statement of the local function**, by forward mode (`Stmt.fwd`): from the slot
values and their tangent it assigns the value and its tangent. `acts` says which locals that the local function
declares have a tangent (all of them by default). It is a statement in the signature of the patterns. -/
def tanStmt (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : Stmt K.base K.tanCtx :=
  K.localStmt.fwd (K.tanSMap rules) acts K.tanMap

/-- The derivative statement in the signature of an assembled program. -/
def tanStmtIn (pre : List Ty) (rules : List PrimRule := []) (acts : Nat → Bool := allActive) :
    Stmt (K.sigP pre) K.tanCtx :=
  (K.tanStmt rules acts).subst (K.wk pre)

/-- **The tangent program** (forward mode): the work item loads its slots from the inputs and the tangents of
its slots from the tangents of the inputs, runs the derivative of the local function once, and returns the
tangent of its value. Its buffers are the inputs, their tangents, then the buffers of the kernel. -/
def tanK (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : ElemKernel (.vec K.outs) where
  sig := K.sigP (K.xTys ++ K.xTys)
  body :=
    .letMut (.vconst (.litNat 0)) <|                                   -- (the cotangents of the slots: not used)
    .letMut (K.slotE (K.xTys ++ K.xTys) (Var.inr K.xTys)) <|           -- the tangent of the slot values
    .letMut (K.slotE (K.xTys ++ K.xTys) Var.inl) <|                    -- the slot values
    .letMut (.vconst (.litNat 0)) <|                                   -- the tangent of the result
    .letMut (.vconst (.litNat 0)) <|                                   -- the result
    .letMut (.litInt 0) <|                                             -- (the counter: not used)
    .seq (K.tanStmtIn (K.xTys ++ K.xTys) rules acts) <|
    .ret (.var (.there (.there .here)))

/-! ### Launch A: the cotangents of the slots -/

/-- The direction of the slot `k` (the loop counter): one at the slot `k`, zero at the others. -/
def seedE {S : Sig} : Expr S K.tanCtx (.vec K.slots) :=
  .vofFn fun q => .select (.icmp .eq (.var .here) (.litInt (q.val : Int))) (.litNat 1) (.litNat 0)

/-- **The body of the loop over the slots** of launch A, for the slot `k` (the loop counter): the tangent of
the slot values is the direction of the slot, the tangent of the result is zero, the derivative statement runs,
and the cotangent of the slot `k` is the dot product of the tangent of the result with the cotangents
`w[gid * outs + ·]` of the outputs of the item. -/
def slotLoop (rules : List PrimRule := []) (acts : Nat → Bool := allActive) :
    Stmt (K.sigP (.real :: K.xTys)) K.tanCtx :=
  .seq (.assign (.there (.there (.there (.there .here)))) K.seedE) <|
  .seq (.assign (.there (.there .here)) (.vconst (.litNat 0))) <|
  .seq (K.tanStmtIn (.real :: K.xTys) rules acts) <|
  .setComp (.there (.there (.there (.there (.there .here))))) (.var .here)
    (.dot (.var (.there (.there .here))) (.loadv .here K.outs .gid))

/-- **Launch A**: the work item of the item `i` returns the cotangents of its slots, a small array. Its buffers
are the cotangent `w` of the outputs, the inputs, then the buffers of the kernel. The scalar `i * K.slots + k` of
the flat storage of its launch is the cotangent of the slot `k` of the item `i`. -/
def slotCot (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : ElemKernel (.vec K.slots) where
  sig := K.sigP (.real :: K.xTys)
  body :=
    .letMut (.vconst (.litNat 0)) <|                       -- the cotangents of the slots
    .letMut (.vconst (.litNat 0)) <|                       -- the tangent of the slot values
    .letMut (K.slotE (.real :: K.xTys) .there) <|          -- the slot values
    .letMut (.vconst (.litNat 0)) <|                       -- the tangent of the result
    .letMut (.vconst (.litNat 0)) <|                       -- the result
    .seq (.forRange (.litInt 0) (.litInt (K.slots : Int)) (K.slotLoop rules acts)) <|
    .ret (.var (.there (.there (.there (.there .here)))))

/-! ### Launch B: the transposed gather, into the cotangent of an input -/

/-- **Launch B** for the input with the pattern `p`, whose slots start at `off`: the work item of the source `j`
returns the entry `dx[j]` plus the entries of the slot buffer `a` at the positions of the pairs that the backward
slots of `j` name, in the order of the slots. Its buffers are the slot buffer `a`, the cotangent `dx`, then the
buffers of the kernel. It reads `dx` at its own position only, so its launch may store into `dx`
(`PatternKernel.Lemmas.gatherT_inPlace`). -/
def gatherT (p : AccessPattern K.base) (off : Nat) : ElemKernel .real where
  sig := K.sigP [.real, .real]
  body :=
    .letMut (.load (.there .here) .gid) <|
    .seq
      (.forRange (.litInt 0) ((p.lift (K.wk [.real, .real])).bcount .gid)
        (.letMut ((p.lift (K.wk [.real, .real])).bwd .gid (.var .here))
          (.assign (.there (.there .here))
            (.rbin .add (.var (.there (.there .here)))
              (.load .here (slotPosE p.slots K.slots off (.var .here))))))) <|
    .ret (.var .here)

end PatternKernel

end NumLean.KernelLang
