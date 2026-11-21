import NumLeanADKernel.Rev.Pattern
import NumLean.Kernel.Run.StoreKernelLemmas
import NumLean.Kernel.Run.Internal.SharedLemmas
import NumLean.Kernel.IR.Internal.SubstLoadsLemmas

/-!
# What the programs of a pattern kernel compute, in every model

For a `PatternKernel` `K` (`Rev/Pattern.lean`), with `c` the context of the pattern at an item (its parameters,
its buffers, the position of the item):

* `PatternKernel.slotVals K c x`: the slot values of the item, `x[fwd(i, k)]` below the number of slots of the
  item and zero beyond; `PatternKernel.localVal K c V`: the value of the local function at the slot values `V`;
* `Lemmas.forward_evalAt`: the item of `K.forward` computes `localVal (slotVals x)`;
* `Lemmas.gatherT_countAt`, `gatherT_destAt`, `gatherT_valAt`: the item `j` of `K.gatherT` has one store, at
  `j`, of `dx[j]` plus the entries of the slot buffer at the positions of its backward slots, added in the order
  of the slots (`accSum`);
* `Lemmas.gatherT_independent`, `Lemmas.gatherT_inPlace`: its launch is independent, and may store into `dx`:
  the two propositions that `StoreKernel.runInPlace` asks for, for every pattern.

Nothing here is about derivatives: `[ROps R]` only, floats included.
-/

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

namespace PatternKernel

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (K : PatternKernel)

/-- The context of the pattern at the item at the position `i` of a launch with the extents `od`. -/
@[reducible] def bctx (params : Env R K.params) (B : Bufs R K.bufs) (i : Nat) (od : List Nat) : Ctx R K.base :=
  { params := params, bufs := B, gid := i, odims := od }

/-- **The slot values of an item**: the entry of `x` at the index of the slot for the slots below the number of
slots of the item (zero where the slot reads nothing), zero for the others. -/
def slotVals (c : Ctx R K.base) (x : BufView R .real) : SmallTensor R h(K.pat.slots) :=
  SmallTensor.ofFlat fun k =>
    bif Cmp.evalInt .lt (k.val : Int) ((K.pat.fcount (Γ := []) .gid).eval c ()) then
      x.read ((K.pat.fwd (Γ := []) .gid (.litInt (k.val : Int))).eval c ())
    else 0

/-- **The value of the local function** of an item at the slot values `V`. -/
def localVal (c : Ctx R K.base) (V : SmallTensor R h(K.pat.slots)) : R :=
  K.fn.eval (S := K.lsig) { params := (V, c.params), bufs := c.bufs, gid := c.gid, odims := c.odims } ()

namespace Lemmas

/-- The context of an assembled program agrees with the context of the pattern: the same parameters and
position, and the buffers of the kernel behind the buffers `P`. -/
theorem wk_agree (pre : List Ty) {Δ : List Ty} (c : Ctx R K.base) (P : Bufs R pre) (δ : Env R Δ) :
    (K.wk pre Δ).Agree c
      ({ params := c.params, bufs := Bufs.append P c.bufs, gid := c.gid, odims := c.odims } :
        Ctx R (K.sigWith pre)) δ where
  param _ := rfl
  buf b := Bufs.Lemmas.get_append_inr pre b P c.bufs
  gid := rfl
  odims := rfl

/-- **The expression of the slot values computes them**, in the context of an assembled program. -/
theorem eval_slotE (pre : List Ty) {Δ : List Ty} (x : Var (K.sigWith pre).bufs .real) (c : Ctx R K.base)
    (P : Bufs R pre) (δ : Env R Δ) :
    (K.slotE pre x).eval
        ({ params := c.params, bufs := Bufs.append P c.bufs, gid := c.gid, odims := c.odims } :
          Ctx R (K.sigWith pre)) δ
      = K.slotVals c ((Bufs.append P c.bufs).get x) := by
  have h := wk_agree K pre c P δ
  have e1 : ((K.pat.fcount (Γ := []) .gid).subst (K.wk pre Δ)).eval
      ({ params := c.params, bufs := Bufs.append P c.bufs, gid := c.gid, odims := c.odims } :
        Ctx R (K.sigWith pre)) δ = (K.pat.fcount (Γ := []) .gid).eval c () :=
    Expr.Lemmas.eval_subst h (Γ := []) () (K.pat.fcount (Γ := []) .gid)
  have e2 : ∀ k : Int, ((K.pat.fwd (Γ := []) .gid (.litInt k)).subst (K.wk pre Δ)).eval
      ({ params := c.params, bufs := Bufs.append P c.bufs, gid := c.gid, odims := c.odims } :
        Ctx R (K.sigWith pre)) δ = (K.pat.fwd (Γ := []) .gid (.litInt k)).eval c () :=
    fun k => Expr.Lemmas.eval_subst h (Γ := []) () (K.pat.fwd (Γ := []) .gid (.litInt k))
  unfold slotE slotVals
  simp only [Expr.eval, e1, e2]
  rfl

/-- **What an item of the forward program computes**: the local function at the slot values of the item. -/
theorem forward_evalAt (params : Env R K.params) (x : BufView R .real) (B : Bufs R K.bufs) (i : Nat)
    (od : List Nat) :
    K.forward.evalAt params (x, B) i od = K.localVal (K.bctx params B i od) (K.slotVals (K.bctx params B i od) x) := by
  have hs := eval_slotE K [.real] .here (K.bctx params B i od) (x, ()) (Δ := []) ()
  have ha : (K.fnSubst [.real] (Δ := [.real, .vec K.pat.slots]) (.there .here)).Agree
      ({ params := (K.slotVals (K.bctx params B i od) x, params), bufs := B, gid := i, odims := od } : Ctx R K.lsig)
      ({ params := params, bufs := (x, B), gid := i, odims := od } : Ctx R (K.sigWith [.real]))
      ((0 : R), K.slotVals (K.bctx params B i od) x, ()) :=
    ⟨fun v => by cases v <;> rfl, fun _ => rfl, rfl, rfl⟩
  have e := Body.Lemmas.eval_toAssign_nil ha (.here : Var [.real, .vec K.pat.slots] .real) K.fn
  unfold ElemKernel.evalAt forward
  simp only [Body.eval, Expr.eval]
  rw [show (K.slotE [.real] (Δ := []) .here).eval
      ({ params := params, bufs := (x, B), gid := i, odims := od } : Ctx R (K.sigWith [.real])) ()
        = K.slotVals (K.bctx params B i od) x from hs]
  rw [show (litNatVal 0 : R) = 0 from rfl, e]
  rfl

/-! ### Launch B -/

/-- The context of a body of launch B agrees with the context of the pattern. -/
theorem wkB_agree {Δ : List Ty} (params : Env R K.params) (a dx : BufView R .real) (B : Bufs R K.bufs) (n : Grid)
    (i s : Nat) (d : Int) (δ : Env R Δ) :
    (K.wkB Δ).Agree (K.bctx params B i n.dims)
      (sctx (S := K.sigWith [.real, .real]) params (a, dx, B) n i s d) δ :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- An item of launch B has one store. -/
theorem gatherT_countAt (params : Env R K.params) (bufs : Bufs R (K.sigWith [.real, .real]).bufs) (n : Grid)
    (i : Nat) : K.gatherT.countAt params bufs n i = 1 := rfl

/-- The store of the item `i` of launch B is at `i`. -/
theorem gatherT_destAt (params : Env R K.params) (bufs : Bufs R (K.sigWith [.real, .real]).bufs) (n : Grid)
    (i s : Nat) : K.gatherT.destAt params bufs n i s = (i : Int) := rfl

/-- **What the item `j` of launch B stores**: `dx[j]` plus the entries of the slot buffer `a` at the positions
of the backward slots of `j`, added in the order of the slots. -/
theorem gatherT_valAt (params : Env R K.params) (a dx : BufView R .real) (B : Bufs R K.bufs) (n : Grid)
    (j s : Nat) :
    K.gatherT.valAt params (a, dx, B) n j s
      = accSum (dx.read (j : Int))
          (fun k' => a.read ((K.pat.bwd (Γ := [.int]) .gid (.var .here)).eval (K.bctx params B j n.dims)
            ((k' : Int), ())))
          ((K.pat.bcount (Γ := []) .gid).eval (K.bctx params B j n.dims) ()).toNat := by
  have e1 : ∀ acc : R, ((K.pat.bcount (Γ := []) .gid).subst (K.wkB [.real])).eval
      (sctx (S := K.sigWith [.real, .real]) params (a, dx, B) n j s (j : Int)) (acc, ())
        = (K.pat.bcount (Γ := []) .gid).eval (K.bctx params B j n.dims) () :=
    fun acc => Expr.Lemmas.eval_subst (wkB_agree K (Δ := [.real]) params a dx B n j s (j : Int) (acc, ())) (Γ := []) ()
      (K.pat.bcount (Γ := []) .gid)
  have e2 : ∀ (k : Int) (ρ : Env R [.real]), ((K.pat.bwd (Γ := [.int]) .gid (.var .here)).subst (K.wkB [.real])).eval
      (sctx (S := K.sigWith [.real, .real]) params (a, dx, B) n j s (j : Int)) (k, ρ)
        = (K.pat.bwd (Γ := [.int]) .gid (.var .here)).eval (K.bctx params B j n.dims) (k, ()) :=
    fun k ρ => Expr.Lemmas.eval_subst (wkB_agree K (Δ := [.real]) params a dx B n j s (j : Int) ρ) (Γ := [.int])
      (k, ()) (K.pat.bwd (Γ := [.int]) .gid (.var .here))
  have key := NumLean.KernelLang.Lemmas.forLoop_acc_fst (β := Unit) 0
    ((K.pat.bcount (Γ := []) .gid).eval (K.bctx params B j n.dims) ()).toNat
    (fun k : Int => a.read ((K.pat.bwd (Γ := [.int]) .gid (.var .here)).eval (K.bctx params B j n.dims) (k, ())))
    (dx.read (j : Int), ())
  simp only [Int.zero_add] at key
  show (forLoop 0
      (((K.pat.bcount (Γ := []) .gid).subst (K.wkB [.real])).eval
        (sctx (S := K.sigWith [.real, .real]) params (a, dx, B) n j s (j : Int)) (dx.read (j : Int), ()) - 0).toNat
      (fun i (ρ : R × Unit) =>
        (ρ.1 + a.read (((K.pat.bwd (Γ := [.int]) .gid (.var .here)).subst (K.wkB [.real])).eval
          (sctx (S := K.sigWith [.real, .real]) params (a, dx, B) n j s (j : Int)) (i, ρ)), ρ.2))
      (dx.read (j : Int), ())).1 = _
  rw [e1]
  simp only [e2, Int.sub_zero]
  exact congrArg Prod.fst key

/-- **The launch of `K.gatherT` is independent**: every item stores once, at its own position. -/
theorem gatherT_independent (params : Env R K.params) (bufs : Bufs R (K.sigWith [.real, .real]).bufs) (n : Grid)
    (m : Nat) : K.gatherT.Independent params bufs n m :=
  StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ h => by
    rw [gatherT_destAt, gatherT_destAt] at h
    rw [gatherT_countAt] at hs hs'
    exact ⟨by exact_mod_cast h, by omega⟩

/-- **The launch of `K.gatherT` may store into `dx`**, its input buffer number `1`: an item loads `dx` at its
own destination only, and the pattern loads the buffers of the kernel. -/
theorem gatherT_inPlace (params : Env R K.params) (bufs : Bufs R (K.sigWith [.real, .real]).bufs) (n : Grid)
    (m : Nat) : K.gatherT.InPlace params bufs n m 1 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun _ => trivial) (fun _ => trivial) fun c => ?_
  -- the loads of the pattern are from the buffers of the kernel, which are behind `a` and `dx`
  have hp : ∀ {Γ : List Ty} (ρ : Env R Γ) (acc : R) (e : Expr K.base Γ .int),
      (e.subst (K.wkB [.real])).Loads
        (fun {_} (b : Var (ssig (K.sigWith [.real, .real])).bufs _) p => b.idx = 1 → p = c.params.2.1) c
        (Env.append ρ (acc, ())) := by
    intro Γ ρ acc e
    refine Expr.Lemmas.loads_subst (σ := K.wkB [.real]) (P := fun {_} _ _ => True)
      (P' := fun {_} b p => b.idx = 1 → p = c.params.2.1)
      (c := ({ params := c.params.2.2, bufs := c.bufs.2.2, gid := c.gid, odims := c.odims } : Ctx R K.base))
      ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩ (fun b i _ hb => ?_) (fun _ => trivial) ρ e
      (Expr.Lemmas.loads_of_mem ρ e fun _ _ _ => trivial)
    simp [wkB, Var.idx] at hb
  unfold gatherT
  simp only [Body.Loads, Stmt.Loads, Expr.Loads, true_and, and_true]
  refine ⟨fun _ => rfl, ⟨hp (Γ := []) () _ _, fun k _ => ⟨hp (Γ := [.int]) (_, ()) _ _, ?_⟩⟩⟩
  intro hb
  simp [Var.idx] at hb

end Lemmas

end PatternKernel

end NumLean.KernelLang
