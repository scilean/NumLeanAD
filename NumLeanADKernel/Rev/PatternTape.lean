import NumLeanADKernel.Rev.Sweep
import NumLeanADKernel.Rev.PatternRev

/-!
# Launch A by one reverse sweep with a tape

Launch A of a `PatternKernel` `K` (`K.slotCot`, `Rev/Pattern.lean`) computes the cotangents of the slots of an
item by `K.slots` runs of the forward derivative of the local function, one per slot. Here they are computed by
**one reverse sweep** of the local function (`Body.revB`, `Rev/Sweep.lean`):

```
o := 0; dV := 0; V := the slot values; dd := w[gid * outs + ·]; d := 0; k := 0
let x₁ := e₁ (x̄₁ := 0)          -- each `let` of the local function once: the tape
  …
    the cotangents of the operands of the outputs
  the cotangents of the operands of e₂, from x̄₂
the cotangents of the operands of e₁, from x̄₁
return dV                          -- the cotangents of the slots
```

The program lives in the locals of the forward derivative of the local function (`K.tanCtx`): the place of the
tangent of the result holds the cotangents `w[i, ·]` of the outputs, the place of the tangent of the slot values
holds their cotangents.

* `PatternKernel.tapeStmt`: the transpose (`none` outside the grammar of `Body.revB`: a body with a statement,
  a returned expression that is not `vec(…)`, a `let` with a call of a primitive, a vector operation or `dot` at
  an active position); `PatternKernel.tapeK`: the per-element kernel of launch A; `PatternKernel.slotBufTape`:
  its launch (the slot buffer, as `PatternKernel.slotBuf`).
* `Lemmas.tapeK_evalAt`: **the item returns, at the slot `k`, the derivatives of the outputs in the direction of
  the slot `k` times the cotangents of the outputs, summed**: the statement of `slotCot_evalAt`, **under the
  hypotheses of `slotCot_evalAt`** (`K.closed`, `K.SmoothAt` of the kernel itself). The proof is the identity
  of the transpose (`Body.Lemmas.revB_spec`, algebra) against the forward derivative, whose value is the
  derivative (`Lemmas.tanStmt_correct`).
* `Lemmas.hasAdjoint_tanRun_tape`: reverse mode with launch A by the tape, the statement of `hasAdjoint_tanRun`
  with the same hypotheses.

The cost of an item: every `let` once, its cotangent once; inside one `let` the primal subexpressions are printed
again in the cotangents of their operands (no sharing below the `let`s).
-/

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

attribute [local instance] nnfOfOps

namespace PatternKernel

variable (K : PatternKernel)

/-- The cotangents of the transpose of the local function: the place of the tangent of the slot values
(the local number `4` of `K.tanCtx`). -/
def tapeMask : Mask K.tanCtx := fun v => v.idx == 4

/-- **The transpose of the local function** in the locals of its forward derivative `K.tanStmt rules acts`
(`Body.revB`): the place of the tangent of the result (`dd`, the local number `2`) holds the cotangents of the
outputs, the place of the tangent of the slot values (`dV`, number `4`) receives the cotangents of the slots.
`none` outside the grammar of the sweep. -/
def tapeStmt (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : Option (Stmt K.base K.tanCtx) :=
  K.fn.revB K.localSubst (.there .here) (K.tanSMap rules) acts K.tanMap K.tapeMask (.there (.there .here))

/-- **Launch A by the tape**: the work item of the item `i` sets the locals of the transpose (the slot values,
the cotangents `w[i * outs + ·]` of the outputs, zero cotangents of the slots), runs the transpose `st` and
returns the cotangents of its slots. Its buffers are those of `K.slotCot`: the cotangent `w`, the inputs, the
buffers of the kernel. -/
def tapeK (st : Stmt K.base K.tanCtx) : ElemKernel (.vec K.slots) where
  sig := K.sigP (.real :: K.xTys)
  body :=
    .letMut (.vconst (.litNat 0)) <|                       -- (the cotangents of the slots of `slotCot`: not used)
    .letMut (.vconst (.litNat 0)) <|                       -- the cotangents of the slots
    .letMut (K.slotE (.real :: K.xTys) .there) <|          -- the slot values
    .letMut (.loadv .here K.outs .gid) <|                  -- the cotangents of the outputs
    .letMut (.vconst (.litNat 0)) <|                       -- (the result: not used)
    .letMut (.litInt 0) <|                                 -- (the counter: not used)
    .seq (st.subst (K.wk (.real :: K.xTys))) <|
    .ret (.var (.there (.there (.there (.there .here)))))

namespace Lemmas

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The pairing of the transpose of a local function is the pairing of the tangent and the cotangent of the
slot values. -/
theorem pairM_tapeMask (Φ ρ : Env R K.tanCtx) :
    Env.pairM K.tapeMask Φ ρ = Ty.dotVal (.vec K.slots) Φ.2.2.2.2.1 ρ.2.2.2.2.1 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, ⟨⟩⟩ := Φ
  obtain ⟨b0, b1, b2, b3, b4, b5, ⟨⟩⟩ := ρ
  show (bif (0 == 4) then _ else 0) + ((bif (1 == 4) then _ else 0) + ((bif (2 == 4) then _ else 0)
    + ((bif (3 == 4) then _ else 0) + ((bif (4 == 4) then Ty.dotVal (.vec K.slots) a4 b4 else 0)
      + ((bif (5 == 4) then _ else 0) + 0))))) = _
  simp only [Nat.reduceBEq, Bool.cond_false, Bool.cond_true, zero_add, add_zero]

/-- **What an item of launch A by the tape returns**: at the slot `k`, the sum over the outputs of the derivative
of the output at the slot values of the item, in the direction of the slot `k`, times the cotangent of the
output. The statement and the hypotheses of `slotCot_evalAt`. -/
theorem tapeK_evalAt (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) {st : Stmt K.base K.tanCtx} (hst : K.tapeStmt rules acts = some st)
    (params : Env R K.params) (w : BufView R .real) (X : Bufs R K.xTys) (B : Bufs R K.bufs) (i : Nat)
    (od : List Nat) (hs : K.SmoothAt rules acts (K.bctx params B i od) (K.slotVals (K.bctx params B i od) X))
    (φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ q, HasFDerivAt (fun p => K.localFn (K.bctx params B i od) p q) (φ' q)
      (fun s => (K.slotVals (K.bctx params B i od) X).getFlat s))
    (k : Fin (h(K.slots)).numel) :
    ((K.tapeK st).evalAt params (w, Bufs.append X B) i od).getFlat k
      = ∑ q : Fin (h(K.outs)).numel,
          φ' q (fun s => if s = k then 1 else 0) * w.read ((K.outs * i + q.val : Nat) : Int) := by
  let c := K.bctx params B i od
  let V := K.slotVals c X
  let W : SmallTensor R h(K.outs) := SmallTensor.ofFlat fun q : Fin (h(K.outs)).numel =>
    w.read ((K.outs : Int) * (i : Int) + (q.val : Int))
  let E : SmallTensor R h(K.slots) := SmallTensor.ofFlat fun s => if s = k then 1 else 0
  let Z : SmallTensor R h(K.slots) := SmallTensor.const (litNatVal 0)
  let Zo : SmallTensor R h(K.outs) := SmallTensor.const (litNatVal 0)
  let ρ₀ : Env R K.tanCtx := (0, Zo, W, V, Z, Z, ())
  let Φ : Env R K.tanCtx := (0, Zo, Zo, V, E, Z, ())
  -- the item runs the transpose from `ρ₀`
  have hV := eval_slotE K (.real :: K.xTys) .there c ((w, X) : Bufs R (.real :: K.xTys)) X (fun _ => rfl)
    (Δ := [.vec K.slots, .vec K.slots]) (Z, Z, ())
  have hev : (K.tapeK st).evalAt params (w, Bufs.append X B) i od = (st.eval c ρ₀).2.2.2.2.1 := by
    show ((st.subst (K.wk (.real :: K.xTys))).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
      ((0, Zo, W, (K.slotE (.real :: K.xTys) .there (Δ := [.vec K.slots, .vec K.slots])).eval
        (K.pctx c ((w, X) : Bufs R (.real :: K.xTys))) ((Z, Z, ()) : Env R [.vec K.slots, .vec K.slots]), Z, Z, ())
        : Env R K.tanCtx)).2.2.2.2.1 = _
    rw [hV]
    exact congrArg (fun ρ : Env R K.tanCtx => ρ.2.2.2.2.1)
      (Stmt.Lemmas.eval_subst (wk_agree K (.real :: K.xTys) c ((w, X) : Bufs R (.real :: K.xTys))) st ρ₀)
  -- the identity of the transpose against the forward derivative from `Φ`
  obtain ⟨-, hid⟩ := Body.Lemmas.revB_spec K.localSubst (.there .here) (K.tanSMap rules) acts c K.fn K.tanMap
    K.tapeMask (.there (.there .here)) st hst
    (fun v => by
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      · exact nomatch v)
    rfl rfl (by show (1 : Nat) ≠ 2; decide) Φ ρ₀
    (fun v => by
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      · exact nomatch v)
  -- the forward derivative leaves the derivative in the direction of the slot `k`
  obtain ⟨hT, -⟩ := tanStmt_correct K rules acts hr hcl c 0 Zo Zo
    (fun q => NumLean.KernelLang.Lemmas.getFlat_const _ q) V E Z hs
  have hres : ∀ q, (((K.tanStmt rules acts).eval c Φ).2.2.1).getFlat q
      = φ' q (fun s => if s = k then 1 else 0) := by
    intro q
    obtain ⟨f', hf', hd⟩ := hT q
    have hE : (fun s => E.getFlat s) = fun s => if s = k then (1 : R) else 0 :=
      funext fun s => SmallTensor.Lemmas.getFlat_ofFlat _ s
    rw [hE] at hd
    rw [← hf'.unique (hφ q)]
    exact hd.symm
  rw [hev]
  rw [pairM_tapeMask, pairM_tapeMask] at hid
  have hl : Ty.dotVal (.vec K.slots) E (st.eval c ρ₀).2.2.2.2.1 = ((st.eval c ρ₀).2.2.2.2.1).getFlat k := by
    show ∑ j, E.getFlat j * _ = _
    simp only [E, SmallTensor.Lemmas.getFlat_ofFlat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hz : Ty.dotVal (.vec K.slots) E Z = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [NumLean.KernelLang.Lemmas.getFlat_const, show (litNatVal 0 : R) = 0 from rfl, mul_zero]
  rw [hl, hz, zero_add] at hid
  rw [hid]
  show ∑ q, W.getFlat q * (((K.tanStmt rules acts).eval c Φ).2.2.1).getFlat q = _
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hres q, SmallTensor.Lemmas.getFlat_ofFlat, mul_comm]
  push_cast
  rfl

end Lemmas

/-! ### The launch and reverse mode -/

section Launch

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **Launch A by the tape**: the slot buffer of the cotangent `w` of the outputs, at the inputs `xs`, by one
launch of the transpose `st` (`K.tapeStmt`). As for `PatternKernel.slotBuf`, the cotangent of the slot `k` of the
item at the row-major position `i` is its entry `i * K.slots + k`. -/
def slotBufTape (st : Stmt K.base K.tanCtx) (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys)
    {O : Type} {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO]
    (w : Tensor R O) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] :
    R^[axesSize sh.toList * (Ty.vec K.slots).outWidth] :=
  (K.tapeK st).runFlat params (AnyBuf.ofTensor w, Ins.append xs bufs) sh.toList

/-- **The slot buffer of the tape at the position of the slot `k` of the item `i`**: the component `k` of what
the item `i` of the kernel returns. -/
theorem Lemmas.read_slotBufTape (st : Stmt K.base K.tanCtx) (params : Env R K.params) (bufs : Ins R K.bufs)
    (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO]
    [TensorIndexType O nO qO shO] (w : Tensor R O) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank}
    {sh : Shape q} [TensorIndexType I nI q sh] (i : Nat) (hi : i < nI) (k : Fin (h(K.slots)).numel) :
    (AnyBuf.ofTensor (K.slotBufTape st params bufs xs w I)).view.read ((i * K.slots + k.val : Nat) : Int)
      = ((K.tapeK st).evalAt params
          ((AnyBuf.ofTensor w).view, Bufs.append (Ins.views K.xTys xs) (Ins.views K.bufs bufs)) i
            sh.toList).getFlat k := by
  have hg : i < axesSize sh.toList := by rw [NumLean.KernelLang.Lemmas.axesSize_shape I]; exact hi
  have hc : k.val < (Ty.vec K.slots).outWidth := k.isLt
  have h := ElemKernel.Lemmas.getElem_runFlat (K.tapeK st) params
    (AnyBuf.ofTensor w, Ins.append xs bufs) sh.toList i k.val hg hc
  have e : i * K.slots + k.val = (Ty.vec K.slots).outWidth * i + k.val := by
    show i * K.slots + k.val = K.slots * i + k.val
    rw [Nat.mul_comm]
  rw [e]
  refine (AnyBuf.Lemmas.read_ofTensor (K.slotBufTape st params bufs xs w I)
    ⟨_, ElemKernel.Lemmas.scalar_lt hg hc⟩).trans (h.trans ?_)
  show (if hh : k.val < (h(K.slots)).numel then SmallTensor.getFlat _ ⟨k.val, hh⟩ else 0) = _
  rw [dite_eq_left k.isLt]
  show SmallTensor.getFlat ((K.tapeK st).evalAt params
    ((AnyBuf.ofTensor w).view, Ins.views (K.xTys ++ K.bufs) (Ins.append xs bufs)) i sh.toList) k = _
  rw [Ins.Lemmas.views_append]

end Launch

namespace Lemmas

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] [KernelOps R]

/-- **Reverse mode with launch A by one reverse sweep with a tape.** The statement of `hasAdjoint_tanRun` with
the slot buffer of the tape (`K.slotBufTape st`, `st` the transpose `K.tapeStmt`) in the place of `K.slotBuf`,
**under the same hypotheses**: the tangent launch of `K` has the adjoint whose value at a cotangent `w` of the
outputs is the launch of the tape followed by launch B of the input (the transposed gather), from zero. -/
theorem hasAdjoint_tanRun_tape (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) {st : Stmt K.base K.tanCtx} (hst : K.tapeStmt rules acts = some st)
    (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys)
    (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (O : Type)
    {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO] (h : nI * K.outs = nO)
    (hS : K.SmoothRun rules acts params bufs xs I)
    {a : Nat} {p : AccessPattern K.base} {x : Var K.xTys .real} (ha : K.inputs[a]? = some (p, x))
    {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ]
    (r : KernelLang.Rel I J)
    (hC : ∀ (i : Nat) (od : List Nat), p.Computes r (fun i : I => (IndexType.toFin i).val)
      (fun j : J => (IndexType.toFin j).val) (K.bctx params (Ins.views K.bufs bufs) i od))
    (D : Tensor R J → Ins R K.xTys) (hD : ∀ dx, InsOnly x (D dx) (AnyBuf.ofTensor dx).view) :
    letI := rclikeOfOps R
    _root_.HasAdjoint R (fun dx : Tensor R J => K.tanRun rules acts params bufs xs (D dx) I O h)
      (fun w : Tensor R O => K.gather p (K.off a) params bufs (K.slotBufTape st params bufs xs w I) 0) := by
  refine hasAdjoint_tanRun_of_cot K rules acts hr hcl params bufs xs I O h hS ha r hC D hD _ fun w φ' hφ j => ?_
  rw [getElem_gather_sum K p _ params bufs _ 0 r _ hC j, Tensor.Lemmas.getElem_zero, zero_add]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  unfold Rel.bterm
  cases hbw : r.bwd j k' with
  | none => rfl
  | some ik =>
    obtain ⟨i, k⟩ := ik
    have hk : k < p.slots :=
      AccessPattern.Lemmas.Computes.slot_lt (hC 0 []) (Finset.mem_range.mp hk') hbw
    have hlt : K.off a + k < (h(K.slots)).numel := off_add_lt K ha hk
    show (AnyBuf.ofTensor (K.slotBufTape st params bufs xs w I)).view.read
      (((IndexType.toFin i).val * K.slots + K.off a + k : Nat) : Int) = K.cotOf φ' _ i (K.off a + k)
    rw [cotOf, dite_eq_left hlt, Nat.add_assoc,
      read_slotBufTape K st params bufs xs w I _ (IndexType.toFin i).isLt ⟨K.off a + k, hlt⟩,
      tapeK_evalAt K rules acts hr hcl hst params _ _ _ _ _ (hS i) (φ' i) (hφ i)]

end Lemmas

/-! ### The cost model of the choice of the adjoint -/

/-- The number of nodes of an expression. -/
def _root_.NumLean.KernelLang.Expr.nodeCount {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Nat
  | _, .loadv _ _ i => i.nodeCount + 1
  | _, .load _ i => i.nodeCount + 1
  | _, .runa _ a => a.nodeCount + 1
  | _, .rbin _ a b => a.nodeCount + b.nodeCount + 1
  | _, .ineg a => a.nodeCount + 1
  | _, .ibin _ a b => a.nodeCount + b.nodeCount + 1
  | _, .rcmp _ a b => a.nodeCount + b.nodeCount + 1
  | _, .icmp _ a b => a.nodeCount + b.nodeCount + 1
  | _, .not a => a.nodeCount + 1
  | _, .and a b => a.nodeCount + b.nodeCount + 1
  | _, .or a b => a.nodeCount + b.nodeCount + 1
  | _, .select c a b => c.nodeCount + a.nodeCount + b.nodeCount + 1
  | _, .toReal a => a.nodeCount + 1
  | _, .vofFn f => ((List.finRange _).map fun j => (f j).nodeCount).sum + 1
  | _, .vconst a => a.nodeCount + 1
  | _, .vuna _ a => a.nodeCount + 1
  | _, .vbin _ a b => a.nodeCount + b.nodeCount + 1
  | _, .comp a k => a.nodeCount + k.nodeCount + 1
  | _, .call _ xs => ((List.finRange _).map fun i => (xs i).nodeCount).sum + 1
  | _, .dot a b => a.nodeCount + b.nodeCount + 1
  | _, _ => 1

/-- The number of nodes of a statement; a loop with literal bounds counts its body once per iteration, another
loop once. -/
def _root_.NumLean.KernelLang.Stmt.nodeCount {S : Sig} : {Γ : List Ty} → Stmt S Γ → Nat
  | _, .skip => 1
  | _, .seq a b => a.nodeCount + b.nodeCount
  | _, .assign _ e => e.nodeCount + 1
  | _, .setComp _ k e => k.nodeCount + e.nodeCount + 1
  | _, .letMut e rest => e.nodeCount + rest.nodeCount + 1
  | _, .ite c t e => c.nodeCount + max t.nodeCount e.nodeCount + 1
  | _, .forRange lo hi body =>
    lo.nodeCount + hi.nodeCount + (match lo.asLit?, hi.asLit? with
      | some a, some b => (b - a).toNat
      | _, _ => 1) * body.nodeCount + 1
  | _, .store _ i e => i.nodeCount + e.nodeCount + 1

/-- **The cost model of the adjoint of a pattern kernel**, in nodes of the generated statements evaluated per
item of the forward launch, for the named inputs whose patterns have `sa` slots each:

* launch A by forward runs (`slots`): `K.slots` runs of the forward derivative of the local function (`T` nodes
  each), the loads and stores of the slots, then launch B (one read per slot of a named input);
* launch A by the tape (`tape`): one run of the transpose (`P` nodes), the loads and stores, launch B;
* one launch per named input (`one`): for every slot of the input, the loads of the slots of the item, one run
  of the forward derivative and the loads of the cotangents of the outputs.

`T = (K.tanStmt rules allActive).nodeCount`, `P = st.nodeCount` for the transpose `st`. The command
`kernel_rev` takes the cheapest available (on a tie: the tape, then forward runs, then one launch), unless
`(adjoint := …)` names one. -/
def adjointCosts (K : PatternKernel) (rules : List PrimRule) (sa : List Nat) : List Nat :=
  let T := (K.tanStmt rules allActive).nodeCount
  let P := ((K.tapeStmt rules allActive).map Stmt.nodeCount).getD 0
  let B := sa.sum
  [K.slots * T + 2 * K.slots + K.outs + B,
   P + 2 * K.slots + K.outs + B,
   (sa.map fun s => s * (K.slots + T + K.outs)).sum]

/-- The first extents of the outputs are those of the items (the hypothesis `hO` of the one launch,
`Lemmas.hasAdjoint_tanRun_one`): `kernel_rev` tries it by `rfl`. -/
theorem oneShapeOk (I O : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh]
    {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO]
    (_hO : ∀ k, k < sh.toList.length → shO.toList.getD k 1 = sh.toList.getD k 1) : True :=
  trivial

end PatternKernel

end NumLean.KernelLang
