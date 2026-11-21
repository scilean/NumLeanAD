import NumLeanADKernel.Rev.PatternEval
import NumLeanADKernel.Fwd.StmtCorrect
import NumLeanADKernel.Fwd.KernelCorrect
import NumLeanADKernel.Fwd.SmoothFree

/-!
# Launch A computes the derivative of the local function

For a `PatternKernel` `K` and a scalar `R` with the lawful classes. `K.localFn c` is the local function of an
item as a function of its slot values, `(Fin slots → R) → R`.

* `PatternKernel.smoothCheck`, `Lemmas.smoothAt_of_check`: the check of the program that gives `SmoothAt` at
  every input;
* `PatternKernel.SmoothAt`, `PatternKernel.closed`: the two conditions of forward mode, for the statement of
  the local function: its run at the slot values of the item meets no point without a derivative
  (`Stmt.Smooth`), and the choice of the active locals is closed (`Stmt.Closed`, a check of the program);
* `Lemmas.tanStmt_correct`: the derivative statement (`K.tanStmt`) leaves, in the tangent of the result, the
  derivative of the local function in the direction that the tangent of the slot values holds; it leaves the
  other locals of launch A as they were. It is `Stmt.fwd_correct` for the family of runs over the slot values;
* `Lemmas.slotCot_evalAt`: **the item of launch A returns, at the slot `k`, the derivative of the local
  function at the slot values of the item, in the direction `w[i]` at the slot `k` and zero at the others**.
-/

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

attribute [local instance] nnfOfOps

namespace PatternKernel

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  (K : PatternKernel)

/-- **The local function of an item as a function of its slot values.** -/
def localFn (c : Ctx R K.base) (p : Fin (h(K.pat.slots)).numel → R) : R := K.localVal c (SmallTensor.ofFlat p)

/-- **The run of the local function at the slot values `V` meets no point without a derivative** (`Stmt.Smooth`
of its statement, whatever the other locals of launch A hold). -/
def SmoothAt (rules : List PrimRule) (acts : Nat → Bool) (c : Ctx R K.base) (V : SmallTensor R h(K.pat.slots)) :
    Prop :=
  ∀ (k : Int) (d : R) (o : SmallTensor R h(K.pat.slots)),
    K.localStmt.Smooth (K.tanSMap rules) acts c K.tanMap (k, d, V, o, ())

/-- **The choice of the active locals of the local function is closed** (`Stmt.Closed`): a check of the
program, by evaluation. With every local active (the default of `K.slotCot`) it holds for a local function
that does not assign to its parameters, which no local function can. -/
def closed (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : Bool :=
  K.localStmt.Closed (K.tanSMap rules) acts K.tanMap

/-- **The check that the local function is smooth at every input**: its statement has no operation without a
derivative at an active operand (`Stmt.smoothCheck`). A check of the program, by evaluation. -/
def smoothCheck (rules : List PrimRule := []) (acts : Nat → Bool := allActive) : Bool :=
  K.localStmt.smoothCheck (K.tanSMap rules) acts K.tanMap

namespace Lemmas

omit [ToReal R] [LawfulROps R] in
/-- A local function that passes the check is smooth at all slot values. -/
theorem smoothAt_of_check (rules : List PrimRule) (acts : Nat → Bool) (h : K.smoothCheck rules acts = true)
    (c : Ctx R K.base) (V : SmallTensor R h(K.pat.slots)) : K.SmoothAt rules acts c V :=
  fun _ _ _ => Stmt.Lemmas.smooth_of_smoothCheck (K.tanSMap rules) acts c K.localStmt K.tanMap h _

omit [ToReal R] [LawfulROps R] in
/-- The statement of the local function assigns its value at the slot values to the result. -/
theorem eval_localStmt (c : Ctx R K.base) (k : Int) (d : R) (V o : SmallTensor R h(K.pat.slots)) :
    K.localStmt.eval c (k, d, V, o, ()) = (k, K.localVal c V, V, o, ()) := by
  unfold localStmt
  refine (Body.Lemmas.eval_toAssign_nil (σ := K.localSubst)
    (c := ({ params := (V, c.params), bufs := c.bufs, gid := c.gid, odims := c.odims } : Ctx R K.lsig))
    (c' := c) (δ := ((k, d, V, o, ()) : Env R K.srcCtx))
    ⟨fun v => ?_, fun _ => rfl, rfl, rfl⟩ _ K.fn).trans rfl
  cases v <;> rfl

/-- The map of the locals of launch A is well formed. -/
theorem tanMap_wf : K.tanMap.Wf :=
  (((VMap.Wf.id_nil.keep _).dual _).dual _).keep _

/-- **The derivative statement of the local function**, run from locals that hold the slot values `V` and their
tangent `dv`, with the tangent of the result zero: the local function has a derivative at `V`, whose value in
the direction `dv` is what the statement leaves in the tangent of the result; the counter, the slot values and
the cotangents of the slots are left as they were. -/
theorem tanStmt_correct (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (c : Ctx R K.base) (w x : BufView R .real) (k : Int) (d : R)
    (V dv o : SmallTensor R h(K.pat.slots)) (hs : K.SmoothAt rules acts c V) :
    let ρ' := (K.tanStmt rules acts).eval
      ({ params := c.params, bufs := (w, x, c.bufs), gid := c.gid, odims := c.odims } :
        Ctx R (K.sigWith [.real, .real])) (k, d, (0 : R), V, dv, o, ())
    HasTan (fun q => V.getFlat q) (fun q => dv.getFlat q) (K.localFn c) ρ'.2.2.1 ∧
      ρ'.1 = k ∧ ρ'.2.2.2.1 = V ∧ ρ'.2.2.2.2.2.1 = o := by
  intro ρ'
  have hc : CtxRel (fun q => V.getFlat q) (fun q => dv.getFlat q) (K.tanSMap rules) (fun _ => c)
      ({ params := c.params, bufs := (w, x, c.bufs), gid := c.gid, odims := c.odims } :
        Ctx R (K.sigWith [.real, .real])) :=
    { params := ⟨fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl⟩
      bufs :=
        { size := fun _ => Eventually.of_forall fun _ => rfl
          dims := fun _ => Eventually.of_forall fun _ => rfl
          prim := fun _ _ _ => rfl
          tsize := fun _ _ h => nomatch h
          tan := fun _ _ _ => Eventually.of_forall fun _ => rfl }
      gid := fun _ => rfl
      odims := fun _ => rfl }
  have hV : SmallTensor.ofFlat (fun q => V.getFlat q) = V := SmallTensor.Lemmas.ofFlat_getFlat V
  have hrel : K.tanMap.Rel (fun q => V.getFlat q) (fun q => dv.getFlat q)
      (fun p : Fin (h(K.pat.slots)).numel → R => ((k, d, SmallTensor.ofFlat p, o, ()) : Env R K.srcCtx))
      (k, d, (0 : R), V, dv, o, ()) := by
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
      · exact HasTan.const d
      rcases v with _ | v
      · intro q
        refine ⟨ContinuousLinearMap.proj q, ?_, rfl⟩
        have e : (fun p : Fin (h(K.pat.slots)).numel → R => (SmallTensor.ofFlat (s := h(K.pat.slots)) p).getFlat q)
            = ⇑(ContinuousLinearMap.proj (R := R) (φ := fun _ : Fin (h(K.pat.slots)).numel => R) q) :=
          funext fun p => SmallTensor.Lemmas.getFlat_ofFlat p q
        show HasFDerivAt (fun p : Fin (h(K.pat.slots)).numel → R => (SmallTensor.ofFlat (s := h(K.pat.slots)) p).getFlat q) _ _
        rw [e]
        exact (ContinuousLinearMap.proj (R := R) (φ := fun _ : Fin (h(K.pat.slots)).numel => R) q).hasFDerivAt
      rcases v with _ | v
      · exact Eventually.of_forall fun _ => rfl
      · exact nomatch v
  have hsm : K.localStmt.Smooth (K.tanSMap rules) acts c K.tanMap
      (k, d, SmallTensor.ofFlat (fun q => V.getFlat q), o, ()) := by
    rw [hV]
    exact hs k d o
  obtain ⟨h1, -⟩ := Stmt.fwd_correct (σ := K.tanSMap rules) hr hc acts K.localStmt K.tanMap (tanMap_wf K) hcl _ _
    hrel hsm
  have hev : ∀ p : Fin (h(K.pat.slots)).numel → R,
      K.localStmt.eval c (k, d, SmallTensor.ofFlat p, o, ()) = (k, K.localFn c p, SmallTensor.ofFlat p, o, ()) :=
    fun p => eval_localStmt K c k d _ o
  have h2 : K.tanMap.Rel (fun q => V.getFlat q) (fun q => dv.getFlat q)
      (fun p : Fin (h(K.pat.slots)).numel → R => K.localStmt.eval c (k, d, SmallTensor.ofFlat p, o, ())) ρ' := h1
  rw [funext hev] at h2
  exact ⟨h2.tan (.there .here), h2.prim .here, (h2.prim (.there (.there .here))).trans hV,
    h2.prim (.there (.there (.there .here)))⟩

/-- The local function has a derivative at slot values at which its run is smooth. -/
theorem localFn_hasFDerivAt (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (c : Ctx R K.base) (V : SmallTensor R h(K.pat.slots))
    (hs : K.SmoothAt rules acts c V) :
    ∃ φ' : (Fin (h(K.pat.slots)).numel → R) →L[R] R, HasFDerivAt (K.localFn c) φ' (fun q => V.getFlat q) := by
  obtain ⟨⟨φ', h, -⟩, -⟩ := tanStmt_correct K rules acts hr hcl c
    ⟨0, fun _ => 0, [0]⟩ ⟨0, fun _ => 0, [0]⟩ 0 0 V V V hs
  exact ⟨φ', h⟩

/-- One round of the loop over the slots of launch A, for the slot `j`: the slot values stay, and the
cotangent of the slot `j` is the derivative of the local function in the direction `w[i]` at the slot `j`. -/
theorem slotLoop_eval (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (c : Ctx R K.base) (w x : BufView R .real)
    (V : SmallTensor R h(K.pat.slots)) (hs : K.SmoothAt rules acts c V)
    (φ' : (Fin (h(K.pat.slots)).numel → R) →L[R] R) (hφ : HasFDerivAt (K.localFn c) φ' (fun q => V.getFlat q))
    (j : Fin (h(K.pat.slots)).numel) (ρ : Env R [.real, .real, .vec K.pat.slots, .vec K.pat.slots, .vec K.pat.slots])
    (hV : ρ.2.2.1 = V) :
    let ρ₂ := ((K.slotLoop rules acts).eval
      ({ params := c.params, bufs := (w, x, c.bufs), gid := c.gid, odims := c.odims } :
        Ctx R (K.sigWith [.real, .real])) (((j.val : Nat) : Int), ρ)).2
    ρ₂.2.2.1 = V ∧
      ρ₂.2.2.2.2.1 = vset ρ.2.2.2.2.1 ((j.val : Nat) : Int)
        (φ' fun q => if q = j then w.read (c.gid : Int) else 0) := by
  obtain ⟨d, dd, V', dv, o, ⟨⟩⟩ := ρ
  subst hV
  intro ρ₂
  have T := tanStmt_correct K rules acts hr hcl c w x ((j.val : Nat) : Int) d V'
    (K.seedE.eval ({ params := c.params, bufs := (w, x, c.bufs), gid := c.gid, odims := c.odims } :
      Ctx R (K.sigWith [.real, .real])) (((j.val : Nat) : Int), d, dd, V', dv, o, ())) o hs
  obtain ⟨⟨f', hf', hdd⟩, hk, hv, ho⟩ := T
  have hf : f' = φ' := hf'.unique hφ
  have hdir : (fun q : Fin (h(K.pat.slots)).numel =>
      (K.seedE.eval ({ params := c.params, bufs := (w, x, c.bufs), gid := c.gid, odims := c.odims } :
        Ctx R (K.sigWith [.real, .real])) (((j.val : Nat) : Int), d, dd, V', dv, o, ())).getFlat q)
      = fun q => if q = j then w.read (c.gid : Int) else 0 := by
    funext q
    unfold seedE
    simp only [Expr.eval, SmallTensor.Lemmas.getFlat_ofFlat, Cmp.evalInt, Env.get]
    by_cases hq : q = j
    · subst hq
      rw [ite_eq_left rfl, beq_self_eq_true]
      rfl
    · have hne : ((j.val : Nat) : Int) ≠ ((q.val : Nat) : Int) := fun e => hq (Fin.ext (by exact_mod_cast e.symm))
      rw [ite_eq_right hq, beq_eq_false_iff_ne.mpr hne]
      rfl
  rw [hdir, hf] at hdd
  refine ⟨hv, ?_⟩
  exact congr (congr (congrArg vset ho) hk) hdd.symm

/-- **What an item of launch A returns**: at the slot `k`, the derivative of the local function at the slot
values of the item, in the direction that is the cotangent `w[i]` of the item at the slot `k` and zero at the
other slots. `φ'` is the derivative of the local function there (it has one: `localFn_hasFDerivAt`). -/
theorem slotCot_evalAt (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (params : Env R K.params) (w x : BufView R .real) (B : Bufs R K.bufs)
    (i : Nat) (od : List Nat)
    (hs : K.SmoothAt rules acts (K.bctx params B i od) (K.slotVals (K.bctx params B i od) x))
    (φ' : (Fin (h(K.pat.slots)).numel → R) →L[R] R)
    (hφ : HasFDerivAt (K.localFn (K.bctx params B i od)) φ'
      (fun q => (K.slotVals (K.bctx params B i od) x).getFlat q))
    (k : Fin (h(K.pat.slots)).numel) :
    ((K.slotCot rules acts).evalAt params (w, x, B) i od).getFlat k
      = φ' fun q => if q = k then w.read (i : Int) else 0 := by
  have key : ∀ n : Nat, n ≤ (h(K.pat.slots)).numel →
      ∀ ρ₀ : Env R [.real, .real, .vec K.pat.slots, .vec K.pat.slots, .vec K.pat.slots],
        ρ₀.2.2.1 = K.slotVals (K.bctx params B i od) x →
        (forLoop (0 : Int) n (fun j ρ => ((K.slotLoop rules acts).eval
          ({ params := params, bufs := (w, x, B), gid := i, odims := od } : Ctx R (K.sigWith [.real, .real]))
          (j, ρ)).2) ρ₀).2.2.1 = K.slotVals (K.bctx params B i od) x ∧
        ∀ q : Fin (h(K.pat.slots)).numel, q.val < n →
          (forLoop (0 : Int) n (fun j ρ => ((K.slotLoop rules acts).eval
            ({ params := params, bufs := (w, x, B), gid := i, odims := od } : Ctx R (K.sigWith [.real, .real]))
            (j, ρ)).2) ρ₀).2.2.2.2.1.getFlat q = φ' fun q' => if q' = q then w.read (i : Int) else 0 := by
    intro n
    induction n with
    | zero => exact fun _ ρ₀ h => ⟨h, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn ρ₀ h
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hn) ρ₀ h
      have st := slotLoop_eval K rules acts hr hcl (K.bctx params B i od) w x _ hs φ' hφ ⟨n, hn⟩ _ h1
      rw [NumLean.KernelLang.Lemmas.forLoop_succ, Int.zero_add]
      refine ⟨st.1, fun q hq => ?_⟩
      refine (congrArg (fun v => SmallTensor.getFlat v q) st.2).trans ?_
      rw [NumLean.KernelLang.Lemmas.vset_getFlat _ n _ q hn]
      by_cases e : q.val = n
      · rw [ite_eq_left e]
        have eq : q = ⟨n, hn⟩ := Fin.ext e
        rw [eq]
      · rw [ite_eq_right e]
        exact h2 q (by omega)
  have h0 := eval_slotE K [.real, .real] (.there .here) (K.bctx params B i od) (w, x, ())
    (Δ := [.vec K.pat.slots, .vec K.pat.slots]) (SmallTensor.const (0 : R), SmallTensor.const (0 : R), ())
  exact (key _ (Nat.le_refl _) ((0 : R), (0 : R), _, SmallTensor.const (0 : R), SmallTensor.const (0 : R), ()) h0).2
    k k.isLt

end Lemmas

end PatternKernel

end NumLean.KernelLang
