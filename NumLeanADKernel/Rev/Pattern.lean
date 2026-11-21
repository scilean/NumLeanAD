import NumLeanADKernel.Fwd.Transform
import NumLean.Kernel.Scatter.AccessPatternLemmas
import NumLean.Kernel.IR.Internal.SubstLemmas
import NumLean.Kernel.Run.StoreKernel

/-!
# A kernel given as an access pattern and a local function

The kernels that reverse mode covers beyond the own-index case are not raw programs. A `PatternKernel` is

* **an access pattern** `pat` (`AccessPattern`, NumLean's `Scatter/AccessPattern.lean`): which entries of the
  differentiated input `x` the item `i` reads, slot by slot, given in both directions;
* **a local function** `fn`: what one item computes from the values in its slots. It is the body of a per-element
  kernel whose first parameter is the small array of the slot values (`real[slots]`); it does not see `x`, and
  it may read the other buffers and parameters of the kernel anywhere.

Three programs are assembled from the two:

* `PatternKernel.forward`: the item `i` loads its slots (`x[fwd(i, k)]`, zero for nothing), runs the local
  function, and returns its value. A per-element kernel over the buffers `x :: bufs`;
* `PatternKernel.slotCot` (**launch A**): the item `i` loads its slots, and for every slot `k` runs the
  derivative of the local function (`Stmt.fwd`, forward mode of the statements of `fn`) in the direction that is
  the cotangent `w[i]` at the slot `k` and zero at the others; it returns the small array of the results, the
  cotangents of its slots. The flat storage of the launch is the slot buffer: the cotangent of the slot `k` of
  the item `i` is at `i * slots + k`. A per-element kernel over `w :: x :: bufs`: one writer per location;
* `PatternKernel.gatherT` (**launch B**): the item `j` (a source) stores `dx[j] + ∑ a[bwd(j, k')]` over its
  backward slots, in the order of the slots, at `j`: the transposed gather of the slot buffer `a`, accumulated
  into the cotangent `dx`. A store kernel over `a :: dx :: bufs`, whose launch stores into `dx` itself
  (`StoreKernel.runInPlace`).

This file has the definitions only. What the three compute, in every model, is in `Rev/PatternEval.lean`; that
`slotCot` computes the derivative of the local function is in `Rev/PatternDeriv.lean`; the launches and the
theorem of reverse mode are in `Rev/PatternRev.lean`.
-/

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- **A kernel as an access pattern and a local function.** `params` and `bufs` are the parameters and the
buffers that are not differentiated (the tables of the pattern are among `bufs`); the differentiated input `x`
is not in the signature: the programs that are assembled put it in front of `bufs`. -/
structure PatternKernel : Type 2 where
  /-- The parameters. -/
  params : List Ty
  /-- The buffers that are not differentiated. -/
  bufs : List Ty
  /-- Which entries of the differentiated input an item reads. -/
  pat : AccessPattern { params := params, bufs := bufs }
  /-- What an item computes from the values in its slots: the first parameter is the small array of the slot
  values. -/
  fn : Body { params := .vec pat.slots :: params, bufs := bufs } [] .real

namespace PatternKernel

variable (K : PatternKernel)

/-- The signature of the pattern: the parameters and the buffers that are not differentiated. -/
@[reducible] def base : Sig := { params := K.params, bufs := K.bufs }

/-- The signature of the local function: the slot values, then the parameters. -/
@[reducible] def lsig : Sig := { params := .vec K.pat.slots :: K.params, bufs := K.bufs }

/-- The signature of an assembled program: the buffers `pre` in front of the buffers of the kernel. -/
@[reducible] def sigWith (pre : List Ty) : Sig := { params := K.params, bufs := pre ++ K.bufs }

/-- The pattern in the signature of an assembled program: the parameters as they are, the buffers behind the
buffers `pre`. -/
def wk (pre : List Ty) (Δ : List Ty) : Subst K.base (K.sigWith pre) Δ where
  param v := .param v
  buf b := Var.inr pre b
  out o := nomatch o

/-- The local function in the signature of an assembled program: the slot values are the local `slot`. -/
def fnSubst (pre : List Ty) {Δ : List Ty} (slot : Var Δ (.vec K.pat.slots)) : Subst K.lsig (K.sigWith pre) Δ where
  param := Var.cons (motive := fun τ => Expr (K.sigWith pre) Δ τ) (.var slot) fun v => .param v
  buf b := Var.inr pre b
  out o := nomatch o

/-- **The slot values of the work item**, as an expression: `x[fwd(gid, k)]` for the slots `k` below the number
of slots of the item, zero for the others (and zero where a slot reads nothing: a load at `-1`). -/
def slotE (pre : List Ty) {Δ : List Ty} (x : Var (K.sigWith pre).bufs .real) :
    Expr (K.sigWith pre) Δ (.vec K.pat.slots) :=
  .vofFn fun k =>
    .select (.icmp .lt (.litInt (k.val : Int)) ((K.pat.fcount (Γ := []) .gid).subst (K.wk pre Δ)))
      (.load x ((K.pat.fwd (Γ := []) .gid (.litInt (k.val : Int))).subst (K.wk pre Δ)))
      (.litNat 0)

/-- **The forward program**: the work item loads its slots, runs the local function and returns its value. Its
buffers are the differentiated input `x`, then the buffers of the kernel. -/
def forward : ElemKernel .real where
  sig := K.sigWith [.real]
  body :=
    .letMut (K.slotE [.real] .here) <|
    .letMut (.litNat 0) <|
    .seq (K.fn.toAssign (K.fnSubst [.real] (.there .here)) (.here : Var [.real, .vec K.pat.slots] .real)) <|
    .ret (.var .here)

/-! ### Launch A: the cotangents of the slots -/

/-- The locals of the statement of the local function in launch A: the counter of the loop over the slots, the
result, the slot values and the cotangents of the slots (which the statement does not touch). -/
@[reducible] def srcCtx : List Ty := [.int, .real, .vec K.pat.slots, .vec K.pat.slots]

/-- The local function among the locals of launch A: the slot values are the local number `2`. -/
def localSubst : Subst K.lsig K.base K.srcCtx where
  param := Var.cons (motive := fun τ => Expr K.base K.srcCtx τ) (.var (.there (.there .here))) fun v => .param v
  buf b := b
  out o := nomatch o

/-- **The statement of the local function**: it assigns the value of the local function at the slot values in
the local number `2` to the local number `1`. -/
def localStmt : Stmt K.base K.srcCtx :=
  K.fn.toAssign K.localSubst (.there .here)

/-- The locals of the derivative of the statement: the counter, the result and its tangent, the slot values and
their tangent, the cotangents of the slots. -/
@[reducible] def tanCtx : List Ty :=
  [.int, .real, .real, .vec K.pat.slots, .vec K.pat.slots, .vec K.pat.slots]

/-- Where the locals of the statement and their tangents are in the derivative: the result and the slot values
have a tangent. -/
def tanMap : VMap K.srcCtx K.tanCtx :=
  ((((VMap.id : VMap [] []).keep (.vec K.pat.slots)).dual (.vec K.pat.slots)).dual .real).keep .int

/-- The maps of the signature of the pattern to the signature of launch A: nothing of the signature is
differentiated (the slot values are locals), and the buffers are behind `w` and `x`. -/
def tanSMap (rules : List PrimRule) : SMap K.base (K.sigWith [.real, .real]) where
  params := VMap.id
  bufs := ⟨fun b => .there (.there b), fun _ => none⟩
  outs := VMap.id
  rules := rules

/-- **The derivative of the statement of the local function**, by forward mode (`Stmt.fwd`): from the slot
values and their tangent it assigns the value and its tangent. `acts` says which locals that the local function
declares have a tangent (all of them by default). -/
def tanStmt (rules : List PrimRule := []) (acts : Nat → Bool := allActive) :
    Stmt (K.sigWith [.real, .real]) K.tanCtx :=
  K.localStmt.fwd (K.tanSMap rules) acts K.tanMap

/-- The direction of the slot `k` (the loop counter): the cotangent `w[gid]` of the item at the slot `k`, zero
at the others. -/
def seedE : Expr (K.sigWith [.real, .real]) K.tanCtx (.vec K.pat.slots) :=
  .vofFn fun q => .select (.icmp .eq (.var .here) (.litInt (q.val : Int))) (.load .here .gid) (.litNat 0)

/-- **The body of the loop over the slots** of launch A, for the slot `k` (the loop counter): the tangent of
the slot values is the direction of the slot, the tangent of the result is zero, the derivative statement runs,
and the tangent of the result is the cotangent of the slot `k`. -/
def slotLoop (rules : List PrimRule := []) (acts : Nat → Bool := allActive) :
    Stmt (K.sigWith [.real, .real]) K.tanCtx :=
  .seq (.assign (.there (.there (.there (.there .here)))) K.seedE) <|
  .seq (.assign (.there (.there .here)) (.litNat 0)) <|
  .seq (K.tanStmt rules acts) <|
  .setComp (.there (.there (.there (.there (.there .here))))) (.var .here) (.var (.there (.there .here)))

/-- **Launch A**: the work item of the item `i` returns the cotangents of its slots, a small array: for every
slot `k`, the tangent of the local function in the direction `w[i]` at the slot `k`. Its buffers are the
cotangent `w` of the output, the input `x`, then the buffers of the kernel. The scalar `i * slots + k` of the
flat storage of its launch is the cotangent of the slot `k` of the item `i`. -/
def slotCot (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : ElemKernel (.vec K.pat.slots) where
  sig := K.sigWith [.real, .real]
  body :=
    .letMut (.vconst (.litNat 0)) <|                       -- the cotangents of the slots
    .letMut (.vconst (.litNat 0)) <|                       -- the tangent of the slot values
    .letMut (K.slotE [.real, .real] (.there .here)) <|     -- the slot values
    .letMut (.litNat 0) <|                                 -- the tangent of the result
    .letMut (.litNat 0) <|                                 -- the result
    .seq (.forRange (.litInt 0) (.litInt (K.pat.slots : Int)) (K.slotLoop rules acts)) <|
    .ret (.var (.there (.there (.there (.there .here)))))

/-! ### Launch B: the transposed gather, into the cotangent -/

/-- The pattern in the signature of the bodies of launch B, among the locals `Δ`. -/
def wkB (Δ : List Ty) : Subst K.base (ssig (K.sigWith [.real, .real])) Δ where
  param v := .param (.there (.there v))
  buf b := .there (.there b)
  out o := nomatch o

/-- **Launch B**: the work item of the source `j` stores, at `j`, the entry `dx[j]` plus the entries
`a[bwd(j, k')]` of the slot buffer over its backward slots, in the order of the slots. Its buffers are the slot
buffer `a`, the cotangent `dx`, then the buffers of the kernel. It reads `dx` at its own destination only, so
its launch may store into `dx` (`PatternKernel.Lemmas.gatherT_inPlace`). -/
def gatherT : StoreKernel where
  sig := K.sigWith [.real, .real]
  count := .ret (.litInt 1)
  dest := .ret .gid
  val :=
    .letMut (.load (.there .here) (.param (.there .here))) <|
    .seq
      (.forRange (.litInt 0) ((K.pat.bcount (Γ := []) .gid).subst (K.wkB [.real]))
        (.assign (.there .here)
          (.rbin .add (.var (.there .here))
            (.load .here ((K.pat.bwd (Γ := [.int]) .gid (.var .here)).subst (K.wkB [.real])))))) <|
    .ret (.var .here)

end PatternKernel

end NumLean.KernelLang
