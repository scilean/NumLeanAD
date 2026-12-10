/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternEval
public import NumLeanADKernel.Fwd.StmtCorrect
public import NumLeanADKernel.Fwd.KernelCorrect
public import NumLeanADKernel.Fwd.SmoothFree

/-!
# The tangent program and launch A compute the derivative of the local function

For a `PatternKernel` `K` and a scalar `R` with the lawful classes. `K.localFn c` is the local function of an
item as a function of its slot values, `(Fin slots → R) → (Fin outs → R)`.

* `PatternKernel.smoothCheck`, `Lemmas.smoothAt_of_check`: the check of the program that gives `SmoothAt` at
  every input;
* `PatternKernel.SmoothAt`, `PatternKernel.closed`: the two conditions of forward mode, for the statement of
  the local function: its run at the slot values of the item meets no point without a derivative
  (`Stmt.Smooth`), and the choice of the active locals is closed (`Stmt.Closed`, a check of the program);
* `Lemmas.tanStmt_correct`: the derivative statement (`K.tanStmt`) leaves, in the tangent of the result, the
  derivative of the local function in the direction that the tangent of the slot values holds; it leaves the
  other locals as they were. It is `Stmt.fwd_correct` for the family of runs over the slot values;
* `Lemmas.localFn_hasFDerivAt`: the outputs of the local function have a derivative at slot values at which its
  run is smooth;
* `Lemmas.tanK_evalAt`: **the item of the tangent program returns the derivative of the local function at the
  slot values of the item, in the direction of the slot values of the tangents of the inputs**;
* `Lemmas.slotCot_evalAt`: **the item of launch A returns, at the slot `k`, the derivatives of the outputs in the
  direction of the slot `k`, times the cotangents of the outputs of the item, summed**.
-/

@[expose] public section

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

attribute [local instance] nnfOfOps

namespace PatternKernel

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  (K : PatternKernel)

/-- **The local function of an item as a function of its slot values**: its outputs. -/
def localFn (c : Ctx R K.base) (p : Fin (h(K.slots)).numel → R) (o : Fin (h(K.outs)).numel) : R :=
  (K.localVal c (SmallTensor.ofFlat p)).getFlat o

/-- **The run of the local function at the slot values `V` meets no point without a derivative** (`Stmt.Smooth`
of its statement, whatever the other locals hold). -/
def SmoothAt (rules : List PrimRule) (acts : Nat → Bool) (c : Ctx R K.base) (V : SmallTensor R h(K.slots)) :
    Prop :=
  ∀ (k : Int) (d : SmallTensor R h(K.outs)) (o : SmallTensor R h(K.slots)),
    K.localStmt.Smooth (K.tanSMap rules) acts c K.tanMap (k, d, V, o, ())

/-- **The choice of the active locals of the local function is closed** (`Stmt.Closed`): a check of the
program, by evaluation. With every local active (the default) it holds for a local function that does not assign
to its parameters, which no local function can. -/
def closed (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : Bool :=
  K.localStmt.Closed (K.tanSMap rules) acts K.tanMap

/-- **The check that the local function is smooth at every input**: its statement has no operation without a
derivative at an active operand (`Stmt.smoothCheck`). A check of the program, by evaluation. -/
def smoothCheck (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : Bool :=
  K.localStmt.smoothCheck (K.tanSMap rules) acts K.tanMap

/-- **The local function is smooth at the slot values of every item of a launch** over the index type `I`, at
the inputs `xs`: the hypothesis of forward and reverse mode of the launch. -/
def SmoothRun {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (rules : List PrimRule) (acts : Nat → Bool)
    (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys) (I : Type) {nI : Nat} [IndexType I nI]
    {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] : Prop :=
  ∀ i : I, K.SmoothAt rules acts (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList)
    (K.slotVals (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList) (Ins.views K.xTys xs))

namespace Lemmas

omit [ToReal R] [LawfulROps R] in
/-- A local function that passes the check is smooth at all slot values. -/
theorem smoothAt_of_check (rules : List PrimRule) (acts : Nat → Bool) (h : K.smoothCheck rules acts = true)
    (c : Ctx R K.base) (V : SmallTensor R h(K.slots)) : K.SmoothAt rules acts c V :=
  fun _ _ _ => Stmt.Lemmas.smooth_of_smoothCheck (K.tanSMap rules) acts c K.localStmt K.tanMap h _

omit [ToReal R] [LawfulROps R] in
/-- A local function that passes the check is smooth at the slot values of every item of every launch. -/
theorem smoothRun_of_check {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (rules : List PrimRule)
    (acts : Nat → Bool) (h : K.smoothCheck rules acts = true) (params : Env R K.params) (bufs : Ins R K.bufs)
    (xs : Ins R K.xTys) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q}
    [TensorIndexType I nI q sh] : K.SmoothRun rules acts params bufs xs I :=
  fun _ => smoothAt_of_check K rules acts h _ _

omit [ToReal R] [LawfulROps R] in
/-- A local function that is smooth at all slot values, in the context of every item of a launch with the
parameters `params` and the buffers `bufs`, is smooth at the slot values of every item of the launch. The
hypothesis is what `smoothConditions` reads off the program as conditions on scalars
(`Rev/PatternConditions.lean`). -/
theorem smoothRun_of_smoothAt {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (rules : List PrimRule)
    (acts : Nat → Bool) (params : Env R K.params) (bufs : Ins R K.bufs)
    (h : ∀ (i : Nat) (od : List Nat) (V : SmallTensor R h(K.slots)),
      K.SmoothAt rules acts (K.bctx params (Ins.views K.bufs bufs) i od) V)
    (xs : Ins R K.xTys) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q}
    [TensorIndexType I nI q sh] : K.SmoothRun rules acts params bufs xs I :=
  fun _ => h _ _ _

omit [ToReal R] [LawfulROps R] in
/-- The local function among the locals of its statement agrees with the local function at the slot values
that the local number `2` holds. -/
theorem localSubst_agree (c : Ctx R K.base) (k : Int) (d : SmallTensor R h(K.outs))
    (V o : SmallTensor R h(K.slots)) :
    K.localSubst.Agree (K.lctx c V) c ((k, d, V, o, ()) : Env R K.srcCtx) where
  param v := by
    rcases Var.Lemmas.split_spec K.slotTys v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp only [localSubst, Var.Lemmas.split_inl_eq]
      exact (NumLean.KernelLang.Lemmas.eval_sliceE AccessPattern.slots c ((k, d, V, o, ()) : Env R K.srcCtx)
        (.var (.there (.there .here))) K.pats 0 u).trans (Env.Lemmas.get_append_inl u _ _).symm
    · simp only [localSubst, Var.Lemmas.split_inr_eq]
      exact (Env.Lemmas.get_append_inr K.slotTys u _ _).symm
  buf _ := rfl
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

omit [ToReal R] [LawfulROps R] in
/-- The statement of the local function assigns its value at the slot values to the result. -/
theorem eval_localStmt (c : Ctx R K.base) (k : Int) (d : SmallTensor R h(K.outs)) (V o : SmallTensor R h(K.slots)) :
    K.localStmt.eval c (k, d, V, o, ()) = (k, K.localVal c V, V, o, ()) :=
  (Body.Lemmas.eval_toAssign_nil (localSubst_agree K c k d V o) (.there .here) K.fn).trans rfl

/-- The map of the locals of the derivative statement is well formed. -/
theorem tanMap_wf : K.tanMap.Wf :=
  (((VMap.Wf.id_nil.keep _).dual _).dual _).keep _

/-- **The derivative statement of the local function**, run from locals that hold the slot values `V` and their
tangent `dv`, with the tangent of the result zero: the outputs of the local function have a derivative at `V`,
whose value in the direction `dv` is what the statement leaves in the tangent of the result; the counter, the
slot values and the cotangents of the slots are left as they were. -/
theorem tanStmt_correct (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (c : Ctx R K.base) (k : Int) (d dd : SmallTensor R h(K.outs))
    (hdd : ∀ q, dd.getFlat q = 0) (V dv o : SmallTensor R h(K.slots)) (hs : K.SmoothAt rules acts c V) :
    let ρ' := (K.tanStmt rules acts).eval c (k, d, dd, V, dv, o, ())
    (∀ q : Fin (h(K.outs)).numel,
        HasTan (fun s => V.getFlat s) (fun s => dv.getFlat s) (fun p => K.localFn c p q) (ρ'.2.2.1.getFlat q)) ∧
      ρ'.1 = k ∧ ρ'.2.2.2.1 = V ∧ ρ'.2.2.2.2.2.1 = o := by
  intro ρ'
  have hc : CtxRel (fun s => V.getFlat s) (fun s => dv.getFlat s) (K.tanSMap rules) (fun _ => c) c :=
    { params := ⟨fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl⟩
      bufs :=
        { size := fun _ => Eventually.of_forall fun _ => rfl
          dims := fun _ => Eventually.of_forall fun _ => rfl
          prim := fun _ _ _ => rfl
          tsize := fun _ _ h => nomatch h
          tan := fun _ _ _ => Eventually.of_forall fun _ => rfl }
      gid := fun _ => rfl
      odims := fun _ => rfl }
  have hV : SmallTensor.ofFlat (fun s => V.getFlat s) = V := SmallTensor.Lemmas.ofFlat_getFlat V
  have hrel : K.tanMap.Rel (fun s => V.getFlat s) (fun s => dv.getFlat s)
      (fun p : Fin (h(K.slots)).numel → R => ((k, d, SmallTensor.ofFlat p, o, ()) : Env R K.srcCtx))
      (k, d, dd, V, dv, o, ()) := by
    constructor
    · intro τ v
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · exact hV.symm
      rcases v with _ | v
      · rfl
      · exact nomatch v
    · intro τ v
      rcases v with _ | v
      · exact Eventually.of_forall fun _ => rfl
      rcases v with _ | v
      · intro q
        show HasTan _ _ (fun _ => d.getFlat q) (dd.getFlat q)
        rw [hdd q]
        exact HasTan.const _
      rcases v with _ | v
      · intro q
        refine ⟨ContinuousLinearMap.proj q, ?_, rfl⟩
        have e : (fun p : Fin (h(K.slots)).numel → R => (SmallTensor.ofFlat (s := h(K.slots)) p).getFlat q)
            = ⇑(ContinuousLinearMap.proj (R := R) (φ := fun _ : Fin (h(K.slots)).numel => R) q) :=
          funext fun p => SmallTensor.Lemmas.getFlat_ofFlat p q
        show HasFDerivAt (fun p : Fin (h(K.slots)).numel → R => (SmallTensor.ofFlat (s := h(K.slots)) p).getFlat q) _ _
        rw [e]
        exact (ContinuousLinearMap.proj (R := R) (φ := fun _ : Fin (h(K.slots)).numel => R) q).hasFDerivAt
      rcases v with _ | v
      · exact Eventually.of_forall fun _ => rfl
      · exact nomatch v
  have hsm : K.localStmt.Smooth (K.tanSMap rules) acts c K.tanMap
      (k, d, SmallTensor.ofFlat (fun s => V.getFlat s), o, ()) := by
    rw [hV]
    exact hs k d o
  obtain ⟨h1, -⟩ := Stmt.fwd_correct (σ := K.tanSMap rules) hr hc acts K.localStmt K.tanMap (tanMap_wf K) hcl _ _
    hrel hsm
  have hev : ∀ p : Fin (h(K.slots)).numel → R,
      K.localStmt.eval c (k, d, SmallTensor.ofFlat p, o, ())
        = (k, K.localVal c (SmallTensor.ofFlat p), SmallTensor.ofFlat p, o, ()) :=
    fun p => eval_localStmt K c k d _ o
  have h2 : K.tanMap.Rel (fun s => V.getFlat s) (fun s => dv.getFlat s)
      (fun p : Fin (h(K.slots)).numel → R => K.localStmt.eval c (k, d, SmallTensor.ofFlat p, o, ())) ρ' := h1
  rw [funext hev] at h2
  exact ⟨fun q => h2.tan (.there .here) q, h2.prim .here, (h2.prim (.there (.there .here))).trans hV,
    h2.prim (.there (.there (.there .here)))⟩

omit [ToReal R] [LawfulROps R] in
/-- The derivative statement in an assembled program computes what it computes in the signature of the
patterns. -/
theorem eval_tanStmtIn (pre : List Ty) (rules : List PrimRule) (acts : Nat → Bool) (c : Ctx R K.base)
    (P : Bufs R pre) (ρ : Env R K.tanCtx) :
    (K.tanStmtIn pre rules acts).eval (K.pctx c P) ρ = (K.tanStmt rules acts).eval c ρ :=
  Stmt.Lemmas.eval_subst (wk_agree K pre c P) (K.tanStmt rules acts) ρ

/-- **The outputs of the local function have a derivative** at slot values at which its run is smooth. -/
theorem localFn_hasFDerivAt (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (c : Ctx R K.base) (V : SmallTensor R h(K.slots))
    (hs : K.SmoothAt rules acts c V) :
    ∃ φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R,
      ∀ q, HasFDerivAt (fun p => K.localFn c p q) (φ' q) (fun s => V.getFlat s) := by
  obtain ⟨h, -⟩ := tanStmt_correct K rules acts hr hcl c 0 0 0 (fun q => NumLean.KernelLang.Lemmas.getFlat_zero q)
    V V V hs
  choose φ' hφ _ using h
  exact ⟨φ', hφ⟩

/-- **What an item of the tangent program returns**: the derivative of the outputs of the local function at the
slot values of the item, in the direction of the slot values of the tangents of the inputs. `φ'` is the
derivative of the local function there (it has one: `localFn_hasFDerivAt`). -/
theorem tanK_evalAt (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (params : Env R K.params) (X DX : Bufs R K.xTys) (B : Bufs R K.bufs)
    (i : Nat) (od : List Nat)
    (hs : K.SmoothAt rules acts (K.bctx params B i od) (K.slotVals (K.bctx params B i od) X))
    (φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ q, HasFDerivAt (fun p => K.localFn (K.bctx params B i od) p q) (φ' q)
      (fun s => (K.slotVals (K.bctx params B i od) X).getFlat s))
    (q : Fin (h(K.outs)).numel) :
    ((K.tanK rules acts).evalAt params (Bufs.append (Bufs.append X DX) B) i od).getFlat q
      = φ' q (fun s => (K.slotVals (K.bctx params B i od) DX).getFlat s) := by
  have hV := eval_slotE K (K.xTys ++ K.xTys) Var.inl (K.bctx params B i od) (Bufs.append X DX) X
    (fun x => Bufs.Lemmas.get_append_inl x X DX) (Δ := [.vec K.slots, .vec K.slots])
  have hD := eval_slotE K (K.xTys ++ K.xTys) (Var.inr K.xTys) (K.bctx params B i od) (Bufs.append X DX) DX
    (fun x => Bufs.Lemmas.get_append_inr K.xTys x X DX) (Δ := [.vec K.slots])
  have T := tanStmt_correct K rules acts hr hcl (K.bctx params B i od) 0 (SmallTensor.const (litNatVal 0))
    (SmallTensor.const (litNatVal 0)) (fun q => NumLean.KernelLang.Lemmas.getFlat_const _ q)
    (K.slotVals (K.bctx params B i od) X) (K.slotVals (K.bctx params B i od) DX)
    (SmallTensor.const (litNatVal 0)) hs
  obtain ⟨f', hf', hd⟩ := T.1 q
  have hf : f' = φ' q := hf'.unique (hφ q)
  rw [hf] at hd
  rw [hd]
  unfold ElemKernel.evalAt tanK
  simp only [Body.eval, Expr.eval]
  rw [show (K.slotE (K.xTys ++ K.xTys) (Δ := [.vec K.slots]) (Var.inr K.xTys)).eval
      ({ params := params, bufs := Bufs.append (Bufs.append X DX) B, gid := i, odims := od } :
        Ctx R (K.sigP (K.xTys ++ K.xTys))) _ = K.slotVals (K.bctx params B i od) DX from hD _,
    show (K.slotE (K.xTys ++ K.xTys) (Δ := [.vec K.slots, .vec K.slots]) Var.inl).eval
      ({ params := params, bufs := Bufs.append (Bufs.append X DX) B, gid := i, odims := od } :
        Ctx R (K.sigP (K.xTys ++ K.xTys))) _ = K.slotVals (K.bctx params B i od) X from hV _]
  rw [show (K.tanStmtIn (K.xTys ++ K.xTys) rules acts).eval
      ({ params := params, bufs := Bufs.append (Bufs.append X DX) B, gid := i, odims := od } :
        Ctx R (K.sigP (K.xTys ++ K.xTys))) _ = _ from
    eval_tanStmtIn K (K.xTys ++ K.xTys) rules acts (K.bctx params B i od) (Bufs.append X DX) _]
  rfl

/-- One round of the loop over the slots of launch A, for the slot `j`: the slot values stay, and the
cotangent of the slot `j` is the sum over the outputs of the derivative of the output in the direction of the
slot `j` times the cotangent of the output. -/
theorem slotLoop_eval (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (c : Ctx R K.base) (w : BufView R .real) (X : Bufs R K.xTys)
    (V : SmallTensor R h(K.slots)) (hs : K.SmoothAt rules acts c V)
    (φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ q, HasFDerivAt (fun p => K.localFn c p q) (φ' q) (fun s => V.getFlat s))
    (j : Fin (h(K.slots)).numel)
    (ρ : Env R [.vec K.outs, .vec K.outs, .vec K.slots, .vec K.slots, .vec K.slots]) (hV : ρ.2.2.1 = V) :
    ((K.slotLoop rules acts).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
        (((j.val : Nat) : Int), ρ)).2.2.2.1 = V ∧
      ((K.slotLoop rules acts).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
        (((j.val : Nat) : Int), ρ)).2.2.2.2.2.1 = vset ρ.2.2.2.2.1 ((j.val : Nat) : Int)
        (∑ q : Fin (h(K.outs)).numel,
          φ' q (fun s => if s = j then 1 else 0) * w.read ((K.outs * c.gid + q.val : Nat) : Int)) := by
  obtain ⟨d, dd, V', dv, o, ⟨⟩⟩ := ρ
  subst hV
  have T := tanStmt_correct K rules acts hr hcl c ((j.val : Nat) : Int) d (SmallTensor.const (litNatVal 0))
    (fun q => NumLean.KernelLang.Lemmas.getFlat_const _ q) V'
    ((K.seedE (S := K.sigP (.real :: K.xTys))).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
      (((j.val : Nat) : Int), d, dd, V', dv, o, ())) o hs
  obtain ⟨hT, hk, hv, ho⟩ := T
  have hdir : (fun s : Fin (h(K.slots)).numel =>
      ((K.seedE (S := K.sigP (.real :: K.xTys))).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
        (((j.val : Nat) : Int), d, dd, V', dv, o, ())).getFlat s)
      = fun s => if s = j then 1 else 0 := by
    funext s
    unfold seedE
    simp only [Expr.eval, SmallTensor.Lemmas.getFlat_ofFlat, Cmp.evalInt, Env.get]
    by_cases hq : s = j
    · subst hq
      rw [ite_eq_left rfl, beq_self_eq_true]
      rfl
    · have hne : ((j.val : Nat) : Int) ≠ ((s.val : Nat) : Int) := fun e => hq (Fin.ext (by exact_mod_cast e.symm))
      rw [ite_eq_right hq, beq_eq_false_iff_ne.mpr hne]
      rfl
  have hres : ∀ q, ((K.tanStmt rules acts).eval c (((j.val : Nat) : Int), d, SmallTensor.const (litNatVal 0), V',
      (K.seedE (S := K.sigP (.real :: K.xTys))).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
        (((j.val : Nat) : Int), d, dd, V', dv, o, ()), o, ())).2.2.1.getFlat q
        = φ' q (fun s => if s = j then 1 else 0) := by
    intro q
    obtain ⟨f', hf', hd⟩ := hT q
    rw [hdir] at hd
    rw [← hd, hf'.unique (hφ q)]
  have hstep : (K.slotLoop rules acts).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
      (((j.val : Nat) : Int), d, dd, V', dv, o, ())
      = let ρ' := (K.tanStmt rules acts).eval c (((j.val : Nat) : Int), d, SmallTensor.const (litNatVal 0), V',
          (K.seedE (S := K.sigP (.real :: K.xTys))).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
            (((j.val : Nat) : Int), d, dd, V', dv, o, ()), o, ())
        (ρ'.1, ρ'.2.1, ρ'.2.2.1, ρ'.2.2.2.1, ρ'.2.2.2.2.1,
          vset ρ'.2.2.2.2.2.1 ρ'.1
            (vdot ρ'.2.2.1 (SmallTensor.ofFlat fun q : Fin (h(K.outs)).numel =>
              w.read ((K.outs : Int) * (c.gid : Int) + (q.val : Int)))), ()) := by
    unfold slotLoop
    simp only [Stmt.eval, Expr.eval, Env.set, Env.get]
    rw [show (K.tanStmtIn (.real :: K.xTys) rules acts).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys))) _ = _
      from eval_tanStmtIn K (.real :: K.xTys) rules acts c ((w, X) : Bufs R (.real :: K.xTys)) _]
    rfl
  have hsum : vdot ((K.tanStmt rules acts).eval c (((j.val : Nat) : Int), d, SmallTensor.const (litNatVal 0), V',
      (K.seedE (S := K.sigP (.real :: K.xTys))).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
        (((j.val : Nat) : Int), d, dd, V', dv, o, ()), o, ())).2.2.1
      (SmallTensor.ofFlat fun q : Fin (h(K.outs)).numel => w.read ((K.outs : Int) * (c.gid : Int) + (q.val : Int)))
      = ∑ q : Fin (h(K.outs)).numel,
          φ' q (fun s => if s = j then 1 else 0) * w.read ((K.outs * c.gid + q.val : Nat) : Int) := by
    unfold vdot
    rw [NumLean.KernelLang.Lemmas.sumFn_eq_unrolledSum, SmallTensor.Lemmas.unrolledSum_eq_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hres q, SmallTensor.Lemmas.getFlat_ofFlat]
    push_cast
    rfl
  generalize hE : (K.tanStmt rules acts).eval c (((j.val : Nat) : Int), d, SmallTensor.const (litNatVal 0), V',
      (K.seedE (S := K.sigP (.real :: K.xTys))).eval (K.pctx c ((w, X) : Bufs R (.real :: K.xTys)))
        (((j.val : Nat) : Int), d, dd, V', dv, o, ()), o, ()) = E at hk hv ho hstep hsum
  dsimp only at hstep
  rw [hstep]
  refine ⟨hv, ?_⟩
  show vset E.2.2.2.2.2.1 E.1 _ = _
  rw [hsum, ho, hk]

/-- **What an item of launch A returns**: at the slot `k`, the sum over the outputs of the derivative of the
output at the slot values of the item, in the direction of the slot `k`, times the cotangent of the output.
`φ'` is the derivative of the local function there (it has one: `localFn_hasFDerivAt`). -/
theorem slotCot_evalAt (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (params : Env R K.params) (w : BufView R .real) (X : Bufs R K.xTys)
    (B : Bufs R K.bufs) (i : Nat) (od : List Nat)
    (hs : K.SmoothAt rules acts (K.bctx params B i od) (K.slotVals (K.bctx params B i od) X))
    (φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ q, HasFDerivAt (fun p => K.localFn (K.bctx params B i od) p q) (φ' q)
      (fun s => (K.slotVals (K.bctx params B i od) X).getFlat s))
    (k : Fin (h(K.slots)).numel) :
    ((K.slotCot rules acts).evalAt params (w, Bufs.append X B) i od).getFlat k
      = ∑ q : Fin (h(K.outs)).numel,
          φ' q (fun s => if s = k then 1 else 0) * w.read ((K.outs * i + q.val : Nat) : Int) := by
  have key : ∀ n : Nat, n ≤ (h(K.slots)).numel →
      ∀ ρ₀ : Env R [.vec K.outs, .vec K.outs, .vec K.slots, .vec K.slots, .vec K.slots],
        ρ₀.2.2.1 = K.slotVals (K.bctx params B i od) X →
        (forLoop (0 : Int) n (fun j ρ => ((K.slotLoop rules acts).eval
          (K.pctx (K.bctx params B i od) ((w, X) : Bufs R (.real :: K.xTys))) (j, ρ)).2) ρ₀).2.2.1
            = K.slotVals (K.bctx params B i od) X ∧
        ∀ s : Fin (h(K.slots)).numel, s.val < n →
          (forLoop (0 : Int) n (fun j ρ => ((K.slotLoop rules acts).eval
            (K.pctx (K.bctx params B i od) ((w, X) : Bufs R (.real :: K.xTys))) (j, ρ)).2) ρ₀).2.2.2.2.1.getFlat s
            = ∑ q : Fin (h(K.outs)).numel,
                φ' q (fun s' => if s' = s then 1 else 0) * w.read ((K.outs * i + q.val : Nat) : Int) := by
    intro n
    induction n with
    | zero => exact fun _ ρ₀ h => ⟨h, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn ρ₀ h
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hn) ρ₀ h
      have st := slotLoop_eval K rules acts hr hcl (K.bctx params B i od) w X _ hs φ' hφ ⟨n, hn⟩ _ h1
      rw [NumLean.KernelLang.Lemmas.forLoop_succ, Int.zero_add]
      refine ⟨st.1, fun s hs' => ?_⟩
      refine (congrArg (fun v => SmallTensor.getFlat v s) st.2).trans ?_
      rw [NumLean.KernelLang.Lemmas.vset_getFlat _ n _ s hn]
      by_cases e : s.val = n
      · rw [ite_eq_left e]
        have eq : s = ⟨n, hn⟩ := Fin.ext e
        rw [eq]
      · rw [ite_eq_right e]
        exact h2 s (by omega)
  have h0 := eval_slotE K (.real :: K.xTys) .there (K.bctx params B i od) ((w, X) : Bufs R (.real :: K.xTys)) X
    (fun _ => rfl) (Δ := [.vec K.slots, .vec K.slots])
    (SmallTensor.const (litNatVal 0), SmallTensor.const (litNatVal 0), ())
  exact (key _ (Nat.le_refl _) (SmallTensor.const (litNatVal 0), SmallTensor.const (litNatVal 0), _,
    SmallTensor.const (litNatVal 0), SmallTensor.const (litNatVal 0), ()) h0).2 k k.isLt

end Lemmas

end PatternKernel

end NumLean.KernelLang
