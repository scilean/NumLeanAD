/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.Sweep
public import NumLeanADKernel.Fwd.StmtCorrect

/-!
# Reverse mode of a statement with assignments, branches and loops with literal bounds

`Rev/Sweep.lean` transposes a straight-line body (a chain of `let`s). Here the transpose covers a **statement**
(the form `Body.toAssign` gives a local function): `let`s, assignments to locals (`x := e`), `if` on a primal
condition, loops with literal bounds (unrolled) and sequences. It is written in **continuation-passing style**:
`s.revC σ acts k` is the program that

1. runs `s` forward (the values only), keeping the old value of every local that an assignment overwrites in a
   new local (the tape of an assignment);
2. runs the continuation `k` (the transpose of everything after `s`), generated in the locals that exist there;
3. restores the old values and transposes `s` backwards: an assignment `x := e` with a cotangent `x̄` becomes
   `c := x̄; x̄ := 0; (the sweep of e with c)`, a `let` adds the sweep of its value after the transpose of its
   scope, an `if` transposes the branch that was taken (the condition is read again on the restored values), a
   loop with literal bounds is a sequence of its iterations.

The continuation is a generator (`Cont`): it is asked for its program in the locals of the transpose at the
point where it runs (the tape locals of the assignments before it are there), so no statement is ever renamed.
An `if` copies the continuation into its two branches: the program grows by a factor two per `if` in sequence
(every path through the branches is linear in the size of the local function).

**The identity** (`Stmt.Lemmas.revC_spec`): the program of the transpose is the adjoint of the forward
derivative `s.fwd σ acts mF` (`Fwd/Transform.lean`), for a pairing of the tangents of the forward derivative with
the cotangents of the transpose summed over the locals of the source (`pairS`): `ContSpec` says it of a
continuation, and `revC` keeps it. The forward derivative and the transpose live in different locals (the
transpose has its tape locals), related by two maps `mF` and `mR` of the locals of the source. Pure algebra over
a lawful scalar, under the well-formedness of the two maps; no smoothness.
-/

@[expose] public section

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

attribute [local instance] nnfOfOps

/-! ### Maps -/

section Maps

variable {Γ Γ' : List Ty}

/-- The map of the locals after the innermost one. -/
def VMap.tail {τ : Ty} (m : VMap (τ :: Γ) Γ') : VMap Γ Γ' :=
  ⟨fun v => m.prim (.there v), fun v => m.tan (.there v)⟩

/-- **The two maps give a tangent to the same locals.** -/
def VMap.SameAct {ΓF ΓR : List Ty} (mF : VMap Γ ΓF) (mR : VMap Γ ΓR) : Prop :=
  ∀ {τ : Ty} (v : Var Γ τ), (mF.tan v).isSome = (mR.tan v).isSome

theorem VMap.Wf.weaken {m : VMap Γ Γ'} (h : m.Wf) (σ : Ty) : (m.weaken σ).Wf where
  prim_inj v w e := h.prim_inj v w (by simpa [VMap.weaken, Var.idx] using e)
  tan_ne_prim v dv w e := by
    simp only [VMap.weaken, Option.map_eq_some_iff] at e
    obtain ⟨u, hu, rfl⟩ := e
    have := h.tan_ne_prim v u w hu
    simp only [VMap.weaken, Var.idx]
    omega
  tan_inj v dv w dw ev ew e := by
    simp only [VMap.weaken, Option.map_eq_some_iff] at ev ew
    obtain ⟨u, hu, rfl⟩ := ev
    obtain ⟨u', hu', rfl⟩ := ew
    exact h.tan_inj v u w u' hu hu' (by simpa [Var.idx] using e)

theorem VMap.Wf.skip2 {m : VMap Γ Γ'} (h : m.Wf) (σ : Ty) : (m.skip2 σ).Wf where
  prim_inj v w e := h.prim_inj v w (by simpa [VMap.skip2, Var.idx] using e)
  tan_ne_prim v dv w e := by
    simp only [VMap.skip2, Option.map_eq_some_iff] at e
    obtain ⟨u, hu, rfl⟩ := e
    have := h.tan_ne_prim v u w hu
    simp only [VMap.skip2, Var.idx]
    omega
  tan_inj v dv w dw ev ew e := by
    simp only [VMap.skip2, Option.map_eq_some_iff] at ev ew
    obtain ⟨u, hu, rfl⟩ := ev
    obtain ⟨u', hu', rfl⟩ := ew
    exact h.tan_inj v u w u' hu hu' (by simpa [Var.idx] using e)

theorem VMap.Wf.tail {τ : Ty} {m : VMap (τ :: Γ) Γ'} (h : m.Wf) : m.tail.Wf where
  prim_inj v w e := Nat.succ.inj (h.prim_inj (.there v) (.there w) e)
  tan_ne_prim v dv w e := h.tan_ne_prim (.there v) dv (.there w) e
  tan_inj v dv w dw ev ew e := Nat.succ.inj (h.tan_inj (.there v) dv (.there w) dw ev ew e)

namespace VMap.SameAct

variable {ΓF ΓR : List Ty} {mF : VMap Γ ΓF} {mR : VMap Γ ΓR}

theorem dual (h : mF.SameAct mR) (σ : Ty) : (mF.dual σ).SameAct (mR.dual σ) := fun v => by
  cases v with
  | here => rfl
  | there v => simpa [VMap.dual] using h v

theorem keep (h : mF.SameAct mR) (σ : Ty) : (mF.keep σ).SameAct (mR.keep σ) := fun v => by
  cases v with
  | here => rfl
  | there v => simpa [VMap.keep] using h v

theorem weakenR (h : mF.SameAct mR) (σ : Ty) : mF.SameAct (mR.weaken σ) := fun v => by
  simpa [VMap.weaken] using h v

theorem skip2R (h : mF.SameAct mR) (σ : Ty) : mF.SameAct (mR.skip2 σ) := fun v => by
  simpa [VMap.skip2] using h v

theorem tail {τ : Ty} {mF : VMap (τ :: Γ) ΓF} {mR : VMap (τ :: Γ) ΓR} (h : mF.SameAct mR) :
    mF.tail.SameAct mR.tail := fun v => h (.there v)

end VMap.SameAct

end Maps

/-! ### Continuations -/

section Cont

variable {S S' : Sig} {Γ : List Ty}

/-- **A continuation**: the program of the transpose of what follows, asked for in the locals `ΓR` of the
transpose, where the locals `Γ` of the source are at the places `mR`. -/
abbrev Cont (S' : Sig) (Γ : List Ty) : Type 2 := (ΓR : List Ty) → VMap Γ ΓR → Option (Stmt S' ΓR)

/-- The continuation inside the scope of a local of the source: it does not see the local. -/
def Cont.under (k : Cont S' Γ) (τ : Ty) : Cont S' (τ :: Γ) := fun ΓR mR => k ΓR mR.tail

/-- The continuation that does nothing. -/
def Cont.done : Cont S' Γ := fun _ _ => some .skip

/-- **The transpose of an assignment** `x := e`, in the locals of the transpose after the tape local of `x`
(`m`): `c := x̄; x̄ := 0; (the sweep of e with c)`; nothing for a local without a cotangent. -/
def Stmt.transAssign (σ : SMap S S') {ΓR : List Ty} (m : VMap Γ ΓR) {τ : Ty} (x : Var Γ τ) (e : Expr S Γ τ) :
    Option (Stmt S' ΓR) :=
  match m.tan x with
  | none => some .skip
  | some dx =>
    (e.sweepVal σ (m.weaken τ) (fun _ => true) τ .here).map fun sw =>
      .letMut (.var dx) (.seq (.assign (.there dx) (Expr.zeroOr τ (.var (.there dx)))) sw)

/-- The iterations `i, i + 1, …, i + n - 1` of a loop whose body has the transpose generator `g`, then `k`. -/
def Cont.unroll (g : Cont S' (.int :: Γ) → Cont S' (.int :: Γ)) : Int → Nat → Cont S' Γ → Cont S' Γ
  | _, 0, k => k
  | i, n + 1, k => fun ΓR mR =>
    ((g ((Cont.unroll g (i + 1) n k).under .int)) (.int :: ΓR) (mR.keep .int)).map fun r => .letMut (.litInt i) r

/-- **The transpose of a statement with the continuation `k`** (module docstring). `none` for a store, an
assignment to a component of a small array, a loop whose bounds are not literals, and anything the sweeps of
the expressions refuse. -/
def Stmt.revC (σ : SMap S S') (acts : Nat → Bool) : {Γ : List Ty} → Stmt S Γ → Cont S' Γ → Cont S' Γ
  | _, .skip, k => k
  | _, .seq a b, k => a.revC σ acts (b.revC σ acts k)
  | _, .assign (τ := τ) x e, k => fun ΓR mR =>
    match k (τ :: ΓR) (mR.weaken τ), Stmt.transAssign σ (mR.weaken τ) x e with
    | some kst, some tst =>
      some (.letMut (.var (mR.prim x))
        (.seq (.assign ((mR.weaken τ).prim x) (e.prim σ (mR.weaken τ)))
          (.seq kst (.seq (.assign ((mR.weaken τ).prim x) (.var .here)) tst))))
    | _, _ => none
  | Γ, .letMut (τ := τ) e body, k => fun ΓR mR =>
    match τ.isDiff && acts Γ.length with
    | true =>
      match body.revC σ acts (k.under τ) (τ :: τ :: ΓR) (mR.dual τ),
        e.sweepVal σ (mR.skip2 τ) (fun _ => true) τ (.there .here) with
      | some r, some sw =>
        some (.letMut (Expr.zeroOr τ (e.prim σ mR)) (.letMut (e.prim σ (mR.weaken τ)) (.seq r sw)))
      | _, _ => none
    | false => (body.revC σ acts (k.under τ) (τ :: ΓR) (mR.keep τ)).map fun r => .letMut (e.prim σ mR) r
  | _, .ite c t e, k => fun ΓR mR =>
    match t.revC σ acts k ΓR mR, e.revC σ acts k ΓR mR with
    | some a, some b => some (.ite (c.prim σ mR) a b)
    | _, _ => none
  | _, .forRange lo hi body, k =>
    match lo.asLit?, hi.asLit? with
    | some a, some b => Cont.unroll (fun kk => body.revC σ acts kk) a (b - a).toNat k
    | _, _ => fun _ _ => none
  | _, _, _ => fun _ _ => none

end Cont

/-! ### The pairing over the locals of the source -/

section Lawful

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {S S' : Sig}

/-- The pairing of two families of optional values over the locals `Γ`: the sum over the locals where both are
there. -/
noncomputable def pairV : (Γ : List Ty) → ({τ : Ty} → Var Γ τ → Option (τ.denote R)) →
    ({τ : Ty} → Var Γ τ → Option (τ.denote R)) → R
  | [], _, _ => 0
  | τ :: Γ, tF, tR =>
    (match tF (Var.here : Var (τ :: Γ) τ), tR (Var.here : Var (τ :: Γ) τ) with
      | some a, some b => Ty.dotVal τ a b
      | _, _ => 0) + pairV Γ (fun v => tF (.there v)) (fun v => tR (.there v))

/-- **The pairing of the tangents of the forward derivative (`Φ`, at the places `mF`) with the cotangents of
the transpose (`ρ`, at the places `mR`)**, over the locals of the source. -/
noncomputable def pairS {Γ ΓF ΓR : List Ty} (mF : VMap Γ ΓF) (mR : VMap Γ ΓR) (Φ : Env R ΓF) (ρ : Env R ΓR) : R :=
  pairV Γ (fun v => (mF.tan v).map fun a => Φ.get a) (fun v => (mR.tan v).map fun b => ρ.get b)

/-- The values of the two environments agree at the places of the locals of the source. -/
def PrimAgree {Γ ΓF ΓR : List Ty} (mF : VMap Γ ΓF) (mR : VMap Γ ΓR) (Φ : Env R ΓF) (ρ : Env R ΓR) : Prop :=
  ∀ (τ : Ty) (v : Var Γ τ), ρ.get (mR.prim v) = Φ.get (mF.prim v)

/-- **`ρ'` has the values of `ρ` at every place that is not a cotangent** (a place `mR.tan` of a local). -/
def AgreeT {Γ ΓR : List Ty} (mR : VMap Γ ΓR) (ρ ρ' : Env R ΓR) : Prop :=
  ∀ (τ : Ty) (p : Var ΓR τ), (∀ (σ : Ty) (v : Var Γ σ) (q : Var ΓR σ), mR.tan v = some q → q.idx ≠ p.idx) →
    ρ'.get p = ρ.get p

/-- **The continuation `k` is the transpose of the forward derivative `F` of what follows**: in any locals of the
transpose with a well-formed map `mR` that gives a cotangent to the locals that have a tangent, its program
changes only cotangents, and the pairing of `F Φ` with the cotangents before it is the pairing of `Φ` with the
cotangents after it. -/
def ContSpec (c : Ctx R S') {Γ ΓF : List Ty} (mF : VMap Γ ΓF) (k : Cont S' Γ) (F : Env R ΓF → Env R ΓF) : Prop :=
  ∀ (ΓR : List Ty) (mR : VMap Γ ΓR) (st : Stmt S' ΓR), mR.Wf → mF.SameAct mR → k ΓR mR = some st →
    ∀ (Φ : Env R ΓF) (ρ : Env R ΓR), PrimAgree mF mR Φ ρ →
      AgreeT mR ρ (st.eval c ρ) ∧ pairS mF mR (F Φ) ρ = pairS mF mR Φ (st.eval c ρ)

namespace Lemmas

/-- The pairing depends on the values of the families only. -/
theorem pairV_congr : ∀ (Γ : List Ty) (tF tF' tR tR' : {τ : Ty} → Var Γ τ → Option (τ.denote R)),
    (∀ {τ : Ty} (v : Var Γ τ), tF v = tF' v) → (∀ {τ : Ty} (v : Var Γ τ), tR v = tR' v) →
    pairV Γ tF tR = pairV Γ tF' tR'
  | [], _, _, _, _, _, _ => rfl
  | _ :: Γ, tF, tF', tR, tR', hF, hR => by
    simp only [pairV]
    rw [hF .here, hR .here, pairV_congr Γ _ _ _ _ (fun v => hF (.there v)) (fun v => hR (.there v))]

/-- The pairing is symmetric. -/
theorem pairV_comm : ∀ (Γ : List Ty) (tF tR : {τ : Ty} → Var Γ τ → Option (τ.denote R)),
    pairV Γ tF tR = pairV Γ tR tF
  | [], _, _ => rfl
  | _ :: Γ, tF, tR => by
    simp only [pairV]
    rw [pairV_comm Γ]
    congr 1
    cases tF .here <;> cases tR .here <;> first | rfl | exact Ty.Lemmas.dotVal_comm _ _

/-- **The pairing after one value of the second family changes**: it changes by the pairing of the new value
minus that of the old. -/
theorem pairV_update : ∀ (Γ : List Ty) (tF tR tR' : {τ : Ty} → Var Γ τ → Option (τ.denote R)) {τ : Ty}
    (x : Var Γ τ) (y₀ y : τ.denote R), tR x = some y₀ → tR' x = some y →
    (∀ {σ : Ty} (v : Var Γ σ), v.idx ≠ x.idx → tR' v = tR v) →
    pairV Γ tF tR' = pairV Γ tF tR
      + (match tF x with
        | some a => Ty.dotVal τ a y - Ty.dotVal τ a y₀
        | none => 0)
  | _ :: Γ, tF, tR, tR', _, .here, y₀, y, h₀, h₁, hne => by
    simp only [pairV]
    rw [h₀, h₁, pairV_congr Γ _ _ (fun v => tR' (.there v)) (fun v => tR (.there v)) (fun _ => rfl)
      (fun v => hne (.there v) (by simp [Var.idx]))]
    cases tF .here <;> simp only <;> ring
  | _ :: Γ, tF, tR, tR', _, .there x, y₀, y, h₀, h₁, hne => by
    simp only [pairV]
    rw [hne .here (by simp [Var.idx]),
      pairV_update Γ (fun v => tF (.there v)) (fun v => tR (.there v)) (fun v => tR' (.there v)) x y₀ y h₀ h₁
        (fun v hv => hne (.there v) (by simpa [Var.idx] using hv))]
    ring

variable {Γ ΓF ΓR : List Ty} {mF : VMap Γ ΓF} {mR : VMap Γ ΓR}

/-- The pairing depends on the cotangents only. -/
theorem pairS_congrR (Φ : Env R ΓF) {ρ ρ' : Env R ΓR}
    (h : ∀ {σ : Ty} (v : Var Γ σ) (q : Var ΓR σ), mR.tan v = some q → ρ'.get q = ρ.get q) :
    pairS mF mR Φ ρ' = pairS mF mR Φ ρ :=
  pairV_congr Γ _ _ _ _ (fun _ => rfl) fun v => by
    cases hq : mR.tan v with
    | none => rfl
    | some q => simp only [Option.map_some, h v q hq]

/-- The pairing depends on the tangents only. -/
theorem pairS_congrF {Φ Φ' : Env R ΓF} (ρ : Env R ΓR)
    (h : ∀ {σ : Ty} (v : Var Γ σ) (q : Var ΓF σ), mF.tan v = some q → Φ'.get q = Φ.get q) :
    pairS mF mR Φ' ρ = pairS mF mR Φ ρ :=
  pairV_congr Γ _ _ _ _ (fun v => by
    cases hq : mF.tan v with
    | none => rfl
    | some q => simp only [Option.map_some, h v q hq]) fun _ => rfl

/-- **The pairing after the cotangent of `x` is set to `y`.** -/
theorem pairS_setR (hR : mR.Wf) (Φ : Env R ΓF) (ρ : Env R ΓR) {τ : Ty} (x : Var Γ τ) (q : Var ΓR τ)
    (hq : mR.tan x = some q) (y : τ.denote R) :
    pairS mF mR Φ (ρ.set q y) = pairS mF mR Φ ρ
      + (match mF.tan x with
        | some a => Ty.dotVal τ (Φ.get a) y - Ty.dotVal τ (Φ.get a) (ρ.get q)
        | none => 0) := by
  have hne : ∀ {σ : Ty} (v : Var Γ σ), v.idx ≠ x.idx →
      (mR.tan v).map (fun b => (ρ.set q y).get b) = (mR.tan v).map (fun b => ρ.get b) := by
    intro σ v hv
    cases hq' : mR.tan v with
    | none => rfl
    | some q' =>
      exact congrArg some (Env.Lemmas.get_set_ne q q' y ρ fun e => hv (hR.tan_inj x q v q' hq hq' e).symm)
  have h := pairV_update Γ (fun v => (mF.tan v).map fun a => Φ.get a) (fun v => (mR.tan v).map fun b => ρ.get b)
    (fun v => (mR.tan v).map fun b => (ρ.set q y).get b) x (ρ.get q) y (by rw [hq]; rfl)
    (by rw [hq]; exact congrArg some (Env.Lemmas.get_set_self q y ρ)) hne
  unfold pairS
  rw [h]
  congr 1
  cases mF.tan x <;> rfl

/-- **The pairing after the tangent of `x` is set to `y`.** -/
theorem pairS_setF (hF : mF.Wf) (Φ : Env R ΓF) (ρ : Env R ΓR) {τ : Ty} (x : Var Γ τ) (q : Var ΓF τ)
    (hq : mF.tan x = some q) (y : τ.denote R) :
    pairS mF mR (Φ.set q y) ρ = pairS mF mR Φ ρ
      + (match mR.tan x with
        | some b => Ty.dotVal τ y (ρ.get b) - Ty.dotVal τ (Φ.get q) (ρ.get b)
        | none => 0) := by
  have hne : ∀ {σ : Ty} (v : Var Γ σ), v.idx ≠ x.idx →
      (mF.tan v).map (fun a => (Φ.set q y).get a) = (mF.tan v).map (fun a => Φ.get a) := by
    intro σ v hv
    cases hq' : mF.tan v with
    | none => rfl
    | some q' =>
      exact congrArg some (Env.Lemmas.get_set_ne q q' y Φ fun e => hv (hF.tan_inj x q v q' hq hq' e).symm)
  have h := pairV_update Γ (fun v => (mR.tan v).map fun b => ρ.get b) (fun v => (mF.tan v).map fun a => Φ.get a)
    (fun v => (mF.tan v).map fun a => (Φ.set q y).get a) x (Φ.get q) y (by rw [hq]; rfl)
    (by rw [hq]; exact congrArg some (Env.Lemmas.get_set_self q y Φ)) hne
  unfold pairS
  rw [pairV_comm Γ, h, pairV_comm Γ]
  congr 1
  cases mR.tan x with
  | none => rfl
  | some b => show Ty.dotVal τ (ρ.get b) y - Ty.dotVal τ (ρ.get b) (Φ.get q) = _; rw [Ty.Lemmas.dotVal_comm (ρ.get b), Ty.Lemmas.dotVal_comm (ρ.get b)]

end Lemmas

namespace Lemmas

variable {Γ ΓF ΓR : List Ty} {mF : VMap Γ ΓF} {mR : VMap Γ ΓR}

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem agreeT_refl (ρ : Env R ΓR) : AgreeT mR ρ ρ := fun _ _ _ => rfl

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem agreeT_trans {ρ₁ ρ₂ ρ₃ : Env R ΓR} (h₁ : AgreeT mR ρ₁ ρ₂) (h₂ : AgreeT mR ρ₂ ρ₃) : AgreeT mR ρ₁ ρ₃ :=
  fun τ p hp => (h₂ τ p hp).trans (h₁ τ p hp)

omit [ROps R] [ToReal R] [LawfulROps R] in
/-- Setting a cotangent keeps the other places. -/
theorem agreeT_set {τ : Ty} (x : Var Γ τ) (q : Var ΓR τ) (hq : mR.tan x = some q) (y : τ.denote R)
    (ρ : Env R ΓR) : AgreeT mR ρ (ρ.set q y) :=
  fun _ p hp => Env.Lemmas.get_set_ne q p y ρ (hp _ x q hq)

omit [ROps R] [ToReal R] [LawfulROps R] in
/-- The values stay where only cotangents change. -/
theorem primAgree_of_agreeT (hR : mR.Wf) {Φ : Env R ΓF} {ρ ρ' : Env R ΓR} (h : PrimAgree mF mR Φ ρ)
    (h' : AgreeT mR ρ ρ') : PrimAgree mF mR Φ ρ' := fun _ v =>
  (h' _ _ fun _ w q hq => hR.tan_ne_prim w q v hq).trans (h _ v)

omit [ToReal R] [LawfulROps R] in
/-- The values of an expression in the two programs. -/
theorem eval_prim_agree (σ : SMap S S') (c : Ctx R S') {Φ : Env R ΓF} {ρ : Env R ΓR}
    (h : PrimAgree mF mR Φ ρ) {τ : Ty} (e : Expr S Γ τ) : (e.prim σ mR).eval c ρ = (e.prim σ mF).eval c Φ := by
  induction e with
  | var v => exact h _ v
  | _ => simp only [Expr.prim, Expr.eval, *]

/-- The activity in the two programs. -/
theorem active_sameAct (σ : SMap S S') (h : mF.SameAct mR) {τ : Ty} (e : Expr S Γ τ) :
    e.active σ mR = e.active σ mF := by
  induction e with
  | var v => exact (h v).symm
  | _ => simp only [Expr.active, *]

/-- **The identity of the sweep of an expression, in the transpose with the map `mR`, against the forward
derivative with the map `mF`**: the statement changes only cotangents, and the pairing grows by the value `cv`
of the cotangent `ct` times the tangent of `e` (or of its component) that the forward derivative computes from
`Φ`. -/
theorem sweepG_spec2 (σ : SMap S S') (hR : mR.Wf) (hA : mF.SameAct mR) (c : Ctx R S') (Φ : Env R ΓF) :
    ∀ {τ : Ty} (e : Expr S Γ τ) (sel : Option Int) (ct : Expr S' ΓR .real) (st : Stmt S' ΓR),
      e.sweepG σ mR (fun _ => true) sel ct = some st →
      ∀ (ρ : Env R ΓR) (cv : R), PrimAgree mF mR Φ ρ → (∀ ρ₁ : Env R ΓR, AgreeT mR ρ ρ₁ → ct.eval c ρ₁ = cv) →
        AgreeT mR ρ (st.eval c ρ) ∧
          pairS mF mR Φ (st.eval c ρ) = pairS mF mR Φ ρ + cv * Ty.selPart τ ((e.tan σ mF).eval c Φ) sel := by
  have inact : ∀ {τ : Ty} (e : Expr S Γ τ) (sel : Option Int), e.active σ mR = false →
      ∀ (ρ : Env R ΓR) (cv : R),
        AgreeT mR ρ ((Stmt.skip : Stmt S' ΓR).eval c ρ) ∧
          pairS mF mR Φ ((Stmt.skip : Stmt S' ΓR).eval c ρ)
            = pairS mF mR Φ ρ + cv * Ty.selPart τ ((e.tan σ mF).eval c Φ) sel := by
    intro τ e sel h ρ cv
    rw [active_sameAct σ hA] at h
    refine ⟨agreeT_refl ρ, ?_⟩
    rw [Ty.Lemmas.selPart_of_isZero (Expr.Lemmas.tan_isZero_of_inactive σ mF c Φ e h), mul_zero, add_zero]
    rfl
  have other : ∀ {b : Bool} {st : Stmt S' ΓR},
      (bif b then none else some Stmt.skip) = some st → b = false ∧ st = .skip := by
    intro b st h
    cases b with
    | true => exact absurd h (by simp)
    | false => exact ⟨rfl, (Option.some.inj h).symm⟩
  intro τ e
  induction e with
  | @var τ' v =>
    intro sel ct st h ρ cv hρ hct
    simp only [Expr.sweepG] at h
    cases hv : mR.tan v with
    | none =>
      rw [hv] at h
      obtain rfl : Stmt.skip = st := Option.some.inj h
      exact inact _ sel (by simp only [Expr.active, hv, Option.isSome_none]) ρ cv
    | some dv =>
      simp only [hv, Bool.cond_true] at h
      obtain ⟨a, ha⟩ : ∃ a, mF.tan v = some a := by
        have := hA v
        rw [hv, Option.isSome_some] at this
        exact Option.isSome_iff_exists.mp this
      have htan : (Expr.var v : Expr S Γ τ').tan σ mF = .var a := by simp only [Expr.tan, ha]
      rw [htan]
      cases τ' with
      | real =>
        cases sel with
        | none =>
          obtain rfl : Stmt.assign dv (.rbin .add (.var dv) ct) = st := Option.some.inj h
          have hc : ct.eval c ρ = cv := hct ρ (agreeT_refl ρ)
          refine ⟨agreeT_set v dv hv _ ρ, ?_⟩
          show pairS mF mR Φ (ρ.set dv (ρ.get dv + ct.eval c ρ)) = _
          rw [pairS_setR hR Φ ρ v dv hv, ha, hc]
          show _ + (Φ.get a * (ρ.get dv + cv) - Φ.get a * ρ.get dv) = _ + cv * Φ.get a
          ring
        | some _ => exact absurd h (by simp [sweepLeaf])
      | arr s =>
        cases sel with
        | none => exact absurd h (by simp [sweepLeaf])
        | some n =>
          simp only [sweepLeaf, Option.some.injEq] at h
          subst h
          by_cases hn : 0 ≤ n ∧ n.toNat < s.numel
          · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = true := by simp [hn]
            rw [hd, Bool.cond_true]
            have hc : ct.eval c ρ = cv := hct ρ (agreeT_refl ρ)
            have hn' : n = ((n.toNat : Nat) : Int) := (Int.toNat_of_nonneg hn.1).symm
            refine ⟨agreeT_set v dv hv _ ρ, ?_⟩
            show pairS mF mR Φ (ρ.set dv (vset (ρ.get dv) n (vcomp (ρ.get dv) n + ct.eval c ρ))) = _
            rw [pairS_setR hR Φ ρ v dv hv, ha, hc]
            show _ + (∑ k, (Φ.get a).getFlat k * (vset (ρ.get dv) n (vcomp (ρ.get dv) n + cv)).getFlat k
              - ∑ k, (Φ.get a).getFlat k * (ρ.get dv).getFlat k) = _ + cv * vcomp (Φ.get a) n
            rw [hn', NumLean.KernelLang.Lemmas.sum_vset_add]
            ring
          · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              exact not_and_or.mp hn
            rw [hd, Bool.cond_false]
            refine ⟨agreeT_refl ρ, ?_⟩
            show _ = _ + cv * vcomp (Φ.get a) n
            unfold vcomp
            rw [dite_eq_right hn, mul_zero, add_zero]
            rfl
      | _ => cases sel <;> exact absurd h (by simp [sweepLeaf])
  | runa op a iha =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | some n =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | none =>
      simp only [Expr.sweepG] at h
      cases hact : a.active σ mR with
      | false =>
        rw [hact] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        exact inact _ none (by simp only [Expr.active, hact]) ρ cv
      | true =>
        rw [hact, Bool.cond_true] at h
        obtain ⟨hA', hid⟩ := iha none _ st h ρ (op.tanVal ((a.prim σ mF).eval c Φ) cv) hρ fun ρ₁ h₁ => by
          rw [RUn.eval_tan, eval_prim_agree σ c (primAgree_of_agreeT hR hρ h₁), hct ρ₁ h₁]
        refine ⟨hA', hid.trans ?_⟩
        rw [active_sameAct σ hA] at hact
        simp only [Expr.tan, hact, RUn.eval_tan]
        show _ + _ * (a.tan σ mF).eval c Φ = _ + cv * op.tanVal _ ((a.tan σ mF).eval c Φ)
        rw [RUn.Lemmas.tanVal_mul]
  | rbin op a b iha ihb =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | some n =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | none =>
      simp only [Expr.sweepG] at h
      cases hact : (a.active σ mR || b.active σ mR) with
      | false =>
        rw [hact] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        exact inact _ none (by simp only [Expr.active, hact]) ρ cv
      | true =>
        rw [hact, Bool.cond_true] at h
        cases ha : a.sweepG σ mR (fun _ => true) none (op.cotL (a.prim σ mR) (b.prim σ mR) ct) with
        | none => rw [ha] at h; exact absurd h (by simp)
        | some sa =>
          cases hb : b.sweepG σ mR (fun _ => true) none (op.cotR (a.prim σ mR) (b.prim σ mR) ct) with
          | none => rw [ha, hb] at h; exact absurd h (by simp)
          | some sb =>
            rw [ha, hb] at h
            obtain rfl : Stmt.seq sa sb = st := Option.some.inj h
            obtain ⟨hA1, hid1⟩ := iha none _ sa ha ρ
              (op.cotLVal ((a.prim σ mF).eval c Φ) ((b.prim σ mF).eval c Φ) cv) hρ fun ρ₁ h₁ => by
                have hp := primAgree_of_agreeT hR hρ h₁
                rw [RBin.Lemmas.eval_cotL, eval_prim_agree σ c hp, eval_prim_agree σ c hp, hct ρ₁ h₁]
            obtain ⟨hA2, hid2⟩ := ihb none _ sb hb (sa.eval c ρ)
              (op.cotRVal ((a.prim σ mF).eval c Φ) ((b.prim σ mF).eval c Φ) cv) (primAgree_of_agreeT hR hρ hA1)
              fun ρ₁ h₁ => by
                have h₁' := agreeT_trans hA1 h₁
                have hp := primAgree_of_agreeT hR hρ h₁'
                rw [RBin.Lemmas.eval_cotR, eval_prim_agree σ c hp, eval_prim_agree σ c hp, hct ρ₁ h₁']
            refine ⟨agreeT_trans hA1 hA2, ?_⟩
            show pairS mF mR Φ (sb.eval c (sa.eval c ρ)) = _
            rw [hid2, hid1]
            have hact' : (a.active σ mF || b.active σ mF) = true := by
              rw [← active_sameAct σ hA, ← active_sameAct σ hA]; exact hact
            simp only [Expr.tan, hact', RBin.eval_tan]
            show _ + _ * (a.tan σ mF).eval c Φ + _ * (b.tan σ mF).eval c Φ
              = _ + cv * op.tanVal _ _ ((a.tan σ mF).eval c Φ) ((b.tan σ mF).eval c Φ)
            rw [add_assoc, RBin.Lemmas.cotVal_mul]
  | select k a b _ iha ihb =>
    intro sel ct st h ρ cv hρ hct
    simp only [Expr.sweepG] at h
    cases hact : (a.active σ mR || b.active σ mR) with
    | false =>
      rw [hact] at h
      obtain rfl : Stmt.skip = st := Option.some.inj h
      exact inact _ sel (by simp only [Expr.active, hact]) ρ cv
    | true =>
      rw [hact, Bool.cond_true] at h
      cases ha : a.sweepG σ mR (fun _ => true) sel ct with
      | none => rw [ha] at h; exact absurd h (by simp)
      | some sa =>
        cases hb : b.sweepG σ mR (fun _ => true) sel ct with
        | none => rw [ha, hb] at h; exact absurd h (by simp)
        | some sb =>
          rw [ha, hb] at h
          obtain rfl : Stmt.ite (k.prim σ mR) sa sb = st := Option.some.inj h
          have hk : (k.prim σ mR).eval c ρ = (k.prim σ mF).eval c Φ := eval_prim_agree σ c hρ k
          show AgreeT mR ρ (bif (k.prim σ mR).eval c ρ then sa.eval c ρ else sb.eval c ρ) ∧
            pairS mF mR Φ (bif (k.prim σ mR).eval c ρ then sa.eval c ρ else sb.eval c ρ) = _
          simp only [Expr.tan, Expr.eval]
          rw [hk, Ty.Lemmas.selPart_cond]
          cases (k.prim σ mF).eval c Φ with
          | true => exact iha sel ct sa ha ρ cv hρ hct
          | false => exact ihb sel ct sb hb ρ cv hρ hct
  | @comp r s a k iha _ =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | some n =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | none =>
      simp only [Expr.sweepG] at h
      cases hact : a.active σ mR with
      | false =>
        rw [hact] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        exact inact _ none (by simp only [Expr.active, hact]) ρ cv
      | true =>
        rw [hact, Bool.cond_true] at h
        cases hl : k.asLit? with
        | none => rw [hl] at h; exact absurd h (by simp)
        | some n =>
          rw [hl] at h
          obtain rfl := Expr.Lemmas.eq_of_asLit? hl
          refine (iha (some n) ct st h ρ cv hρ hct).imp id fun hid => hid.trans ?_
          rfl
  | @vofFn r s g ih =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | none =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | some n =>
      simp only [Expr.sweepG] at h
      by_cases hn : 0 ≤ n ∧ n.toNat < s.numel
      · rw [dite_eq_left hn] at h
        refine (ih ⟨n.toNat, hn.2⟩ none ct st h ρ cv hρ hct).imp id fun hid => hid.trans ?_
        show _ = _ + cv * vcomp (SmallTensor.ofFlat fun j => ((g j).tan σ mF).eval c Φ) n
        unfold vcomp
        rw [dite_eq_left hn, SmallTensor.Lemmas.getFlat_ofFlat]
        rfl
      · rw [dite_eq_right hn] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        refine ⟨agreeT_refl ρ, ?_⟩
        show _ = _ + cv * vcomp _ n
        unfold vcomp
        rw [dite_eq_right hn, mul_zero, add_zero]
        rfl
  | @vconst r s a iha =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | none =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | some n =>
      simp only [Expr.sweepG] at h
      by_cases hn : 0 ≤ n ∧ n.toNat < s.numel
      · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = true := by simp [hn]
        rw [hd, Bool.cond_true] at h
        refine (iha none ct st h ρ cv hρ hct).imp id fun hid => hid.trans ?_
        show _ = _ + cv * vcomp (SmallTensor.const ((a.tan σ mF).eval c Φ)) n
        unfold vcomp
        rw [dite_eq_left hn, NumLean.KernelLang.Lemmas.getFlat_const]
        rfl
      · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          exact not_and_or.mp hn
        rw [hd, Bool.cond_false] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        refine ⟨agreeT_refl ρ, ?_⟩
        show _ = _ + cv * vcomp _ n
        unfold vcomp
        rw [dite_eq_right hn, mul_zero, add_zero]
        rfl
  | _ =>
    intro sel ct st h ρ cv hρ hct
    simp only [Expr.sweepG] at h
    obtain ⟨hact, rfl⟩ := other h
    exact inact _ _ hact ρ cv

/-- **The sweeps of the components of a small array**, with two maps. -/
theorem sweepComps_spec2 (σ : SMap S S') (hR : mR.Wf) (hA : mF.SameAct mR) (c : Ctx R S') (Φ : Env R ΓF)
    {r : Rank} {s : Shape r} (e : Expr S Γ (.arr s)) (ctv : Var ΓR (.arr s))
    (hct : ∀ (σ' : Ty) (v : Var Γ σ') (q : Var ΓR σ'), mR.tan v = some q → q.idx ≠ ctv.idx) :
    ∀ (n : Nat) (st : Stmt S' ΓR), e.sweepComps σ mR (fun _ => true) ctv n = some st →
      ∀ ρ : Env R ΓR, PrimAgree mF mR Φ ρ →
        AgreeT mR ρ (st.eval c ρ) ∧
          pairS mF mR Φ (st.eval c ρ) = pairS mF mR Φ ρ
            + ∑ q ∈ Finset.range n, vcomp (ρ.get ctv) (q : Int) * vcomp ((e.tan σ mF).eval c Φ) (q : Int) := by
  intro n
  induction n with
  | zero =>
    intro st h ρ _
    obtain rfl : Stmt.skip = st := Option.some.inj h
    exact ⟨agreeT_refl ρ, by rw [Finset.sum_range_zero, add_zero]; rfl⟩
  | succ n ih =>
    intro st h ρ hρ
    simp only [Expr.sweepComps] at h
    cases ha : e.sweepComps σ mR (fun _ => true) ctv n with
    | none => rw [ha] at h; exact absurd h (by simp)
    | some a =>
      cases hb : e.sweepG σ mR (fun _ => true) (some (n : Int)) (.comp (.var ctv) (.litInt (n : Int))) with
      | none => rw [ha, hb] at h; exact absurd h (by simp)
      | some b =>
        rw [ha, hb] at h
        obtain rfl : Stmt.seq a b = st := Option.some.inj h
        obtain ⟨hA1, hid1⟩ := ih a ha ρ hρ
        obtain ⟨hA2, hid2⟩ := sweepG_spec2 σ hR hA c Φ e (some (n : Int)) _ b hb (a.eval c ρ)
          (vcomp (ρ.get ctv) (n : Int)) (primAgree_of_agreeT hR hρ hA1) fun ρ₁ h₁ => by
            show vcomp (ρ₁.get ctv) _ = _
            rw [h₁ _ ctv hct, hA1 _ ctv hct]
            rfl
        refine ⟨agreeT_trans hA1 hA2, ?_⟩
        show pairS mF mR Φ (b.eval c (a.eval c ρ)) = _
        rw [hid2, hid1, Finset.sum_range_succ, add_assoc]
        rfl

/-- **The sweep of a value with the cotangent local `ctv`**, with two maps: the pairing grows by the pairing of
the cotangent with the tangent of the value. -/
theorem sweepVal_spec2 (σ : SMap S S') (hR : mR.Wf) (hA : mF.SameAct mR) (c : Ctx R S') (Φ : Env R ΓF)
    (τ : Ty) (e : Expr S Γ τ) (ctv : Var ΓR τ)
    (hct : ∀ (σ' : Ty) (v : Var Γ σ') (q : Var ΓR σ'), mR.tan v = some q → q.idx ≠ ctv.idx)
    (st : Stmt S' ΓR) (h : e.sweepVal σ mR (fun _ => true) τ ctv = some st) (ρ : Env R ΓR)
    (hρ : PrimAgree mF mR Φ ρ) :
    AgreeT mR ρ (st.eval c ρ) ∧
      pairS mF mR Φ (st.eval c ρ) = pairS mF mR Φ ρ + Ty.dotVal τ (ρ.get ctv) ((e.tan σ mF).eval c Φ) := by
  cases τ with
  | real =>
    refine (sweepG_spec2 σ hR hA c Φ e none (.var ctv) st h ρ (ρ.get ctv) hρ fun ρ₁ h₁ =>
      h₁ _ ctv hct).imp id fun hid => hid.trans ?_
    rfl
  | arr s =>
    refine (sweepComps_spec2 σ hR hA c Φ e ctv hct s.numel st h ρ hρ).imp id fun hid => hid.trans ?_
    rw [Ty.Lemmas.dotVal_arr_sum]
  | _ => exact absurd h (by simp [Expr.sweepVal])

end Lemmas

namespace Lemmas

variable {Γ ΓF ΓR : List Ty}

/-- The pairing under a binder of the forward derivative with a tangent, at the locals after it. -/
theorem pairS_tail_dualF {τ : Ty} (mF : VMap Γ ΓF) {ΓR : List Ty} (mR : VMap (τ :: Γ) ΓR) (p t : τ.denote R)
    (X : Env R ΓF) (ρ : Env R ΓR) :
    pairS (mF.dual τ).tail mR.tail ((p, t, X) : Env R (τ :: τ :: ΓF)) ρ = pairS mF mR.tail X ρ :=
  pairV_congr Γ _ _ _ _ (fun v => by
    show ((mF.tan v).map fun u => Var.there (Var.there u)).map _ = _
    rw [Option.map_map]; rfl) fun _ => rfl

/-- The pairing under a binder of the forward derivative without a tangent, at the locals after it. -/
theorem pairS_tail_keepF {τ : Ty} (mF : VMap Γ ΓF) {ΓR : List Ty} (mR : VMap (τ :: Γ) ΓR) (p : τ.denote R)
    (X : Env R ΓF) (ρ : Env R ΓR) :
    pairS (mF.keep τ).tail mR.tail ((p, X) : Env R (τ :: ΓF)) ρ = pairS mF mR.tail X ρ :=
  pairV_congr Γ _ _ _ _ (fun v => by
    show ((mF.tan v).map Var.there).map _ = _
    rw [Option.map_map]; rfl) fun _ => rfl

/-- The pairing with the transpose under two binders of a `let` with a cotangent, at the locals after it. -/
theorem pairS_tail_dualR {τ : Ty} {ΓF' : List Ty} (mF : VMap Γ ΓF') (mR : VMap Γ ΓR) (Φ : Env R ΓF')
    (a b : τ.denote R) (ρ : Env R ΓR) :
    pairS mF (mR.dual τ).tail Φ ((a, b, ρ) : Env R (τ :: τ :: ΓR)) = pairS mF mR Φ ρ :=
  pairV_congr Γ _ _ _ _ (fun _ => rfl) fun v => by
    show ((mR.tan v).map fun u => Var.there (Var.there u)).map _ = _
    rw [Option.map_map]; rfl

/-- The pairing with the transpose under a binder without a cotangent, at the locals after it. -/
theorem pairS_tail_keepR {τ : Ty} {ΓF' : List Ty} (mF : VMap Γ ΓF') (mR : VMap Γ ΓR) (Φ : Env R ΓF')
    (a : τ.denote R) (ρ : Env R ΓR) :
    pairS mF (mR.keep τ).tail Φ ((a, ρ) : Env R (τ :: ΓR)) = pairS mF mR Φ ρ :=
  pairV_congr Γ _ _ _ _ (fun _ => rfl) fun v => by
    show ((mR.tan v).map Var.there).map _ = _
    rw [Option.map_map]; rfl

/-- The pairing with the transpose under a tape local. -/
theorem pairS_weakenR (τ : Ty) (mF : VMap Γ ΓF) (mR : VMap Γ ΓR) (Φ : Env R ΓF) (a : τ.denote R)
    (ρ : Env R ΓR) : pairS mF (mR.weaken τ) Φ ((a, ρ) : Env R (τ :: ΓR)) = pairS mF mR Φ ρ :=
  pairV_congr Γ _ _ _ _ (fun _ => rfl) fun v => by
    show ((mR.tan v).map Var.there).map _ = _
    rw [Option.map_map]; rfl

/-- The pairing with the transpose under two locals of the transpose. -/
theorem pairS_skip2R (τ : Ty) (mF : VMap Γ ΓF) (mR : VMap Γ ΓR) (Φ : Env R ΓF) (a b : τ.denote R)
    (ρ : Env R ΓR) : pairS mF (mR.skip2 τ) Φ ((a, b, ρ) : Env R (τ :: τ :: ΓR)) = pairS mF mR Φ ρ :=
  pairV_congr Γ _ _ _ _ (fun _ => rfl) fun v => by
    show ((mR.tan v).map fun u => Var.there (Var.there u)).map _ = _
    rw [Option.map_map]; rfl

/-- The pairing at the first local and the others. -/
theorem pairS_cons {τ : Ty} (mF : VMap (τ :: Γ) ΓF) (mR : VMap (τ :: Γ) ΓR) (Φ : Env R ΓF) (ρ : Env R ΓR) :
    pairS mF mR Φ ρ = (match mF.tan .here, mR.tan .here with
        | some a, some b => Ty.dotVal τ (Φ.get a) (ρ.get b)
        | _, _ => 0) + pairS mF.tail mR.tail Φ ρ := by
  unfold pairS
  simp only [pairV]
  congr 1
  cases mF.tan .here <;> cases mR.tan .here <;> rfl

/-- The continuation that does nothing is the transpose of nothing. -/
theorem contSpec_done (c : Ctx R S') (mF : VMap Γ ΓF) : ContSpec c mF (Cont.done : Cont S' Γ) id := by
  intro ΓR mR st _ _ h Φ ρ _
  obtain rfl : Stmt.skip = st := Option.some.inj h
  exact ⟨agreeT_refl ρ, rfl⟩

/-- **A continuation inside the scope of a local with a tangent.** -/
theorem contSpec_under_dual (c : Ctx R S') {τ : Ty} {mF : VMap Γ ΓF} {k : Cont S' Γ}
    {F : Env R ΓF → Env R ΓF} (hk : ContSpec c mF k F) :
    ContSpec c (mF.dual τ) (k.under τ) (fun Φ₁ => (Φ₁.1, Φ₁.2.1, F Φ₁.2.2)) := by
  intro ΓR mR st hR hA h Φ₁ ρ hρ
  obtain ⟨p, t, X⟩ := Φ₁
  obtain ⟨hT, hid⟩ := hk ΓR mR.tail st hR.tail (fun v => by simpa [VMap.dual, VMap.tail] using hA (.there v)) h X ρ
    (fun _ v => hρ _ (.there v))
  have hAT : AgreeT mR ρ (st.eval c ρ) := fun _ q hq => hT _ q fun _ v q' hv => hq _ (.there v) q' hv
  refine ⟨hAT, ?_⟩
  rw [pairS_cons, pairS_cons, pairS_tail_dualF, pairS_tail_dualF, hid]
  congr 1
  cases hb : mR.tan .here with
  | none => cases (mF.dual τ).tan .here <;> rfl
  | some b =>
    have hb' : (st.eval c ρ).get b = ρ.get b := hT _ b fun _ v q hv e =>
      absurd (hR.tan_inj .here b (.there v) q hb hv e.symm) (by simp [Var.idx])
    show Ty.dotVal τ t (ρ.get b) = Ty.dotVal τ t ((st.eval c ρ).get b)
    rw [hb']

/-- **A continuation inside the scope of a local without a tangent.** -/
theorem contSpec_under_keep (c : Ctx R S') {τ : Ty} {mF : VMap Γ ΓF} {k : Cont S' Γ}
    {F : Env R ΓF → Env R ΓF} (hk : ContSpec c mF k F) :
    ContSpec c (mF.keep τ) (k.under τ) (fun Φ₁ => (Φ₁.1, F Φ₁.2)) := by
  intro ΓR mR st hR hA h Φ₁ ρ hρ
  obtain ⟨p, X⟩ := Φ₁
  obtain ⟨hT, hid⟩ := hk ΓR mR.tail st hR.tail (fun v => by simpa [VMap.keep, VMap.tail] using hA (.there v)) h X ρ
    (fun _ v => hρ _ (.there v))
  refine ⟨fun _ q hq => hT _ q fun _ v q' hv => hq _ (.there v) q' hv, ?_⟩
  rw [pairS_cons, pairS_cons, pairS_tail_keepF, pairS_tail_keepF, hid]
  rfl

/-- A loop of `n + 1` iterations is the first iteration, then a loop of `n`. -/
theorem forLoop_succ_left {α : Type} (lo : Int) (n : Nat) (step : Int → α → α) (a : α) :
    forLoop lo (n + 1) step a = forLoop (lo + 1) n step (step lo a) := by
  induction n with
  | zero =>
    rw [NumLean.KernelLang.Lemmas.forLoop_succ, NumLean.KernelLang.Lemmas.forLoop_zero,
      NumLean.KernelLang.Lemmas.forLoop_zero]
    simp
  | succ n ih =>
    rw [NumLean.KernelLang.Lemmas.forLoop_succ, ih, NumLean.KernelLang.Lemmas.forLoop_succ]
    congr 1
    push_cast
    ring

end Lemmas

namespace Lemmas

variable {Γ ΓF : List Ty}

/-- **The iterations of a loop with literal bounds**: if the transpose of the body keeps the identity for every
continuation, the unrolled transpose is the transpose of the forward derivative of the loop. -/
theorem unroll_spec (σ : SMap S S') (acts : Nat → Bool) (c : Ctx R S') (mF : VMap Γ ΓF)
    (body : Stmt S (.int :: Γ)) (g : Cont S' (.int :: Γ) → Cont S' (.int :: Γ))
    (hg : ∀ (kk : Cont S' (.int :: Γ)) (G : Env R (.int :: ΓF) → Env R (.int :: ΓF)),
      ContSpec c (mF.keep .int) kk G →
        ContSpec c (mF.keep .int) (g kk) (fun Φ₁ => G ((body.fwd σ acts (mF.keep .int)).eval c Φ₁))) :
    ∀ (n : Nat) (i : Int) (k : Cont S' Γ) (F : Env R ΓF → Env R ΓF), ContSpec c mF k F →
      ContSpec c mF (Cont.unroll g i n k)
        (fun Φ => F (forLoop i n (fun j Φ => ((body.fwd σ acts (mF.keep .int)).eval c (j, Φ)).2) Φ)) := by
  intro n
  induction n with
  | zero => intro i k F hk; exact hk
  | succ n ih =>
    intro i k F hk
    have hu := contSpec_under_keep c (τ := .int) (ih (i + 1) k F hk)
    have hgu := hg _ _ hu
    intro ΓR mR st hR hA h Φ ρ hρ
    simp only [Cont.unroll, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    obtain ⟨hT, hid⟩ := hgu (.int :: ΓR) (mR.keep .int) r (hR.keep _) (hA.keep _) hr
      ((i, Φ) : Env R (.int :: ΓF)) ((i, ρ) : Env R (.int :: ΓR)) (fun _ v => by
        cases v with
        | here => rfl
        | there v => exact hρ _ v)
    refine ⟨fun _ q hq => hT _ (.there q) (fun _ v q' hv => by
      cases v with
      | here => simp [VMap.keep] at hv
      | there v =>
        simp only [VMap.keep, Option.map_eq_some_iff] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        simpa [Var.idx] using hq _ v u hu), ?_⟩
    show pairS mF mR (F (forLoop i (n + 1) _ Φ)) ρ = pairS mF mR Φ (r.eval c ((i, ρ) : Env R (.int :: ΓR))).2
    rw [forLoop_succ_left]
    generalize hρ' : r.eval c ((i, ρ) : Env R (.int :: ΓR)) = ρ' at hid
    obtain ⟨a, ρ''⟩ := ρ'
    rw [pairS_cons, pairS_cons, pairS_tail_keepF, pairS_tail_keepF, pairS_tail_keepR, pairS_tail_keepR] at hid
    change (0 : R) + pairS mF mR (F _) ρ = (0 : R) + pairS mF mR Φ ρ'' at hid
    rw [zero_add, zero_add] at hid
    exact hid

end Lemmas

namespace Lemmas

variable {Γ ΓF ΓR : List Ty} {mF : VMap Γ ΓF} {mR : VMap Γ ΓR}

omit [ROps R] [ToReal R] [LawfulROps R] in
/-- The values agree after the same value is set to the same local in both. -/
theorem primAgree_set (hF : mF.Wf) (hR : mR.Wf) {Φ : Env R ΓF} {ρ : Env R ΓR} (h : PrimAgree mF mR Φ ρ)
    {τ : Ty} (x : Var Γ τ) (y : τ.denote R) :
    PrimAgree mF mR (Φ.set (mF.prim x) y) (ρ.set (mR.prim x) y) := by
  intro σ' v
  by_cases hv : x.idx = v.idx
  · obtain ⟨rfl, rfl⟩ := Var.Lemmas.eq_of_idx x v hv
    rw [Env.Lemmas.get_set_self, Env.Lemmas.get_set_self]
  · rw [Env.Lemmas.get_set_ne _ _ _ _ (fun e => hv (hR.prim_inj x v e)),
      Env.Lemmas.get_set_ne _ _ _ _ (fun e => hv (hF.prim_inj x v e))]
    exact h _ v

omit [ROps R] [ToReal R] [LawfulROps R] in
/-- The values agree after a tangent of the forward derivative is set. -/
theorem primAgree_setF_tan (hF : mF.Wf) {Φ : Env R ΓF} {ρ : Env R ΓR} (h : PrimAgree mF mR Φ ρ)
    {τ : Ty} (x : Var Γ τ) (q : Var ΓF τ) (hq : mF.tan x = some q) (y : τ.denote R) :
    PrimAgree mF mR (Φ.set q y) ρ := fun _ v =>
  (h _ v).trans (Env.Lemmas.get_set_ne _ _ _ _ (hF.tan_ne_prim x q v hq)).symm

omit [ROps R] [ToReal R] [LawfulROps R] in
/-- The values agree after a cotangent of the transpose is set. -/
theorem primAgree_setR_tan (hR : mR.Wf) {Φ : Env R ΓF} {ρ : Env R ΓR} (h : PrimAgree mF mR Φ ρ)
    {τ : Ty} (x : Var Γ τ) (q : Var ΓR τ) (hq : mR.tan x = some q) (y : τ.denote R) :
    PrimAgree mF mR Φ (ρ.set q y) := fun _ v =>
  (Env.Lemmas.get_set_ne _ _ _ _ (hR.tan_ne_prim x q v hq)).trans (h _ v)

/-- The pairing does not see the values. -/
theorem pairS_setF_prim (hF : mF.Wf) (Φ : Env R ΓF) (ρ : Env R ΓR) {τ : Ty} (x : Var Γ τ) (y : τ.denote R) :
    pairS mF mR (Φ.set (mF.prim x) y) ρ = pairS mF mR Φ ρ :=
  pairS_congrF ρ fun v q hq => Env.Lemmas.get_set_ne _ _ _ _ fun e => hF.tan_ne_prim v q x hq e.symm

/-- The pairing does not see the values. -/
theorem pairS_setR_prim (hR : mR.Wf) (Φ : Env R ΓF) (ρ : Env R ΓR) {τ : Ty} (x : Var Γ τ) (y : τ.denote R) :
    pairS mF mR Φ (ρ.set (mR.prim x) y) = pairS mF mR Φ ρ :=
  pairS_congrR Φ fun v q hq => Env.Lemmas.get_set_ne _ _ _ _ fun e => hR.tan_ne_prim v q x hq e.symm

/-- The pairing under a `let` with a tangent and a cotangent. -/
theorem pairS_dual2 (τ : Ty) (mF : VMap Γ ΓF) (mR : VMap Γ ΓR) (x y : τ.denote R) (Φ : Env R ΓF)
    (a b : τ.denote R) (ρ : Env R ΓR) :
    pairS (mF.dual τ) (mR.dual τ) ((x, y, Φ) : Env R (τ :: τ :: ΓF)) ((a, b, ρ) : Env R (τ :: τ :: ΓR))
      = Ty.dotVal τ y b + pairS mF mR Φ ρ := by
  rw [pairS_cons, pairS_tail_dualF, pairS_tail_dualR]
  rfl

/-- The pairing under a local without a tangent. -/
theorem pairS_keep2 (τ : Ty) (mF : VMap Γ ΓF) (mR : VMap Γ ΓR) (x : τ.denote R) (Φ : Env R ΓF)
    (a : τ.denote R) (ρ : Env R ΓR) :
    pairS (mF.keep τ) (mR.keep τ) ((x, Φ) : Env R (τ :: ΓF)) ((a, ρ) : Env R (τ :: ΓR)) = pairS mF mR Φ ρ := by
  rw [pairS_cons, pairS_tail_keepF, pairS_tail_keepR]
  exact zero_add _

end Lemmas

namespace Stmt.Lemmas

open NumLean.KernelLang.Lemmas

variable {Γ ΓF : List Ty}

/-- **The identity of the transpose of a statement.** If the continuation `k` is the transpose of the forward
derivative `F` of what follows, then `s.revC σ acts k` is the transpose of `F` after the forward derivative
`s.fwd σ acts mF` of `s`: for every well-formed map `mR` of the transpose that gives a cotangent to the locals
with a tangent, and environments `Φ` (forward) and `ρ` (transpose) with the same values, its program changes only
cotangents, and `pairS mF mR (F (s' Φ)) ρ = pairS mF mR Φ (program ρ)`. Pure algebra; no smoothness. -/
theorem revC_spec (σ : SMap S S') (acts : Nat → Bool) (c : Ctx R S') :
    ∀ {Γ : List Ty} (s : Stmt S Γ) {ΓF : List Ty} (mF : VMap Γ ΓF) (k : Cont S' Γ) (F : Env R ΓF → Env R ΓF),
      mF.Wf → ContSpec c mF k F →
        ContSpec c mF (s.revC σ acts k) (fun Φ => F ((s.fwd σ acts mF).eval c Φ)) := by
  intro Γ s
  induction s with
  | skip => intro ΓF mF k F _ hk; exact hk
  | seq a b iha ihb =>
    intro ΓF mF k F hF hk
    exact iha mF _ _ hF (ihb mF k F hF hk)
  | ite cnd t e iht ihe =>
    intro ΓF mF k F hF hk ΓR mR st hR hA h Φ ρ hρ
    simp only [Stmt.revC] at h
    cases ht : t.revC σ acts k ΓR mR with
    | none => simp only [ht, reduceCtorEq] at h
    | some a =>
      cases he : e.revC σ acts k ΓR mR with
      | none => simp only [ht, he, reduceCtorEq] at h
      | some b =>
        simp only [ht, he, Option.some.injEq] at h
        subst h
        have hc : (cnd.prim σ mR).eval c ρ = (cnd.prim σ mF).eval c Φ := eval_prim_agree σ c hρ cnd
        show AgreeT mR ρ (bif (cnd.prim σ mR).eval c ρ then a.eval c ρ else b.eval c ρ) ∧
          pairS mF mR (F (bif (cnd.prim σ mF).eval c Φ then (t.fwd σ acts mF).eval c Φ
            else (e.fwd σ acts mF).eval c Φ)) ρ
            = pairS mF mR Φ (bif (cnd.prim σ mR).eval c ρ then a.eval c ρ else b.eval c ρ)
        rw [hc]
        cases (cnd.prim σ mF).eval c Φ with
        | true => exact iht mF k F hF hk ΓR mR a hR hA ht Φ ρ hρ
        | false => exact ihe mF k F hF hk ΓR mR b hR hA he Φ ρ hρ
  | forRange lo hi body ih =>
    intro ΓF mF k F hF hk
    simp only [Stmt.revC]
    cases hl : lo.asLit? with
    | none => intro ΓR mR st _ _ h; simp only [reduceCtorEq] at h
    | some a =>
      cases hh : hi.asLit? with
      | none => intro ΓR mR st _ _ h; simp only [reduceCtorEq] at h
      | some b =>
        obtain rfl := Expr.Lemmas.eq_of_asLit? hl
        obtain rfl := Expr.Lemmas.eq_of_asLit? hh
        exact unroll_spec σ acts c mF body _ (fun kk G hG => ih (mF.keep .int) kk G (hF.keep _) hG)
          ((b - a).toNat) a k F hk
  | @letMut Γ τ e body ih =>
    intro ΓF mF k F hF hk ΓR mR st hR hA h Φ ρ hρ
    simp only [Stmt.revC] at h
    have hpv : ∀ (z : τ.denote R), (e.prim σ (mR.weaken τ)).eval c ((z, ρ) : Env R (τ :: ΓR))
        = (e.prim σ mF).eval c Φ := fun z =>
      (Expr.Lemmas.eval_prim_weaken σ mR τ c _ _).trans (eval_prim_agree σ c hρ e)
    have hpΦ : ∀ (z : τ.denote R), (e.prim σ (mF.weaken τ)).eval c ((z, Φ) : Env R (τ :: ΓF))
        = (e.prim σ mF).eval c Φ := fun z => Expr.Lemmas.eval_prim_weaken σ mF τ c _ _
    cases hb : (τ.isDiff && acts Γ.length) with
    | true =>
      simp only [hb] at h
      cases hr : body.revC σ acts (k.under τ) (τ :: τ :: ΓR) (mR.dual τ) with
      | none => simp only [hr, reduceCtorEq] at h
      | some r =>
        cases hs : e.sweepVal σ (mR.skip2 τ) (fun _ => true) τ (.there .here) with
        | none => simp only [hr, hs, reduceCtorEq] at h
        | some sw =>
          simp only [hr, hs, Option.some.injEq] at h
          subst h
          let tΦ := (e.tan σ mF).eval c Φ
          let pΦ := (e.prim σ (mF.weaken τ)).eval c ((tΦ, Φ) : Env R (τ :: ΓF))
          let zv := (Expr.zeroOr τ (e.prim σ mR)).eval c ρ
          let pv := (e.prim σ (mR.weaken τ)).eval c ((zv, ρ) : Env R (τ :: ΓR))
          have hfwd : (fun Φ => F (((Stmt.letMut e body).fwd σ acts mF).eval c Φ)) Φ
              = F (((body.fwd σ acts (mF.dual τ)).eval c ((pΦ, tΦ, Φ) : Env R (τ :: τ :: ΓF))).2.2) := by
            simp only [Stmt.fwd, hb, Stmt.eval]
            rfl
          rw [hfwd]
          obtain ⟨hT2, hid2⟩ := ih (mF.dual τ) (k.under τ) _ (hF.dual τ) (contSpec_under_dual c hk)
            (τ :: τ :: ΓR) (mR.dual τ) r (hR.dual τ) (hA.dual τ) hr
            ((pΦ, tΦ, Φ) : Env R (τ :: τ :: ΓF)) ((pv, zv, ρ) : Env R (τ :: τ :: ΓR)) (fun _ v => by
              cases v with
              | here => exact (hpv zv).trans (hpΦ tΦ).symm
              | there v => exact hρ _ v)
          beta_reduce at hid2
          generalize hE : (body.fwd σ acts (mF.dual τ)).eval c ((pΦ, tΦ, Φ) : Env R (τ :: τ :: ΓF)) = E at hid2 ⊢
          obtain ⟨p', t', X'⟩ := E
          generalize hρ2 : r.eval c ((pv, zv, ρ) : Env R (τ :: τ :: ΓR)) = ρ2 at hT2 hid2
          obtain ⟨a2, c2, ρ2'⟩ := ρ2
          change pairS (mF.dual τ) (mR.dual τ) ((p', t', F X') : Env R (τ :: τ :: ΓF))
            ((pv, zv, ρ) : Env R (τ :: τ :: ΓR)) = _ at hid2
          rw [pairS_dual2, pairS_dual2, Ty.Lemmas.dotVal_zero_right _ _ (Expr.Lemmas.isZero_zeroOr c ρ _),
            zero_add] at hid2
          -- the sweep of the value of the `let`
          have hT2' : ∀ (σ' : Ty) (p : Var ΓR σ'),
              (∀ (σ'' : Ty) (v : Var Γ σ'') (q : Var ΓR σ''), mR.tan v = some q → q.idx ≠ p.idx) →
              Env.get (.there (.there p)) ((a2, c2, ρ2') : Env R (τ :: τ :: ΓR)) = ρ.get p := fun σ' p hp =>
            hT2 _ (.there (.there p)) fun σ'' v q hv => by
              cases v with
              | here =>
                simp only [VMap.dual, Option.some.injEq] at hv
                subst hv
                simp [Var.idx]
              | there v =>
                simp only [VMap.dual, Option.map_eq_some_iff] at hv
                obtain ⟨u, hu, rfl⟩ := hv
                simpa [Var.idx] using hp _ v u hu
          obtain ⟨hT3, hid3⟩ := sweepVal_spec2 σ (hR.skip2 τ) (hA.skip2R τ) c Φ τ e (.there .here)
            (fun σ'' v q hv => by
              simp only [VMap.skip2, Option.map_eq_some_iff] at hv
              obtain ⟨u, -, rfl⟩ := hv
              simp [Var.idx]) sw hs ((a2, c2, ρ2') : Env R (τ :: τ :: ΓR))
            (fun _ v => (hT2' _ (mR.prim v) fun _ w q hq => hR.tan_ne_prim w q v hq).trans (hρ _ v))
          generalize hρ3 : sw.eval c ((a2, c2, ρ2') : Env R (τ :: τ :: ΓR)) = ρ3 at hT3 hid3
          obtain ⟨a3, c3, ρ3'⟩ := ρ3
          rw [pairS_skip2R, pairS_skip2R] at hid3
          have hst : (Stmt.letMut (Expr.zeroOr τ (e.prim σ mR)) (.letMut (e.prim σ (mR.weaken τ)) (.seq r sw))).eval
              c ρ = ρ3' := by
            show (sw.eval c (r.eval c ((pv, zv, ρ) : Env R (τ :: τ :: ΓR)))).2.2 = ρ3'
            rw [hρ2, hρ3]
          rw [hst]
          refine ⟨fun σ' p hp => ?_, ?_⟩
          · refine (hT3 _ (.there (.there p)) fun σ'' v q hv => ?_).trans (hT2' σ' p hp)
            simp only [VMap.skip2, Option.map_eq_some_iff] at hv
            obtain ⟨u, hu, rfl⟩ := hv
            simpa [Var.idx] using hp _ v u hu
          · rw [hid3]
            show pairS mF mR (F X') ρ = pairS mF mR Φ ρ2' + Ty.dotVal τ c2 tΦ
            rw [hid2, Ty.Lemmas.dotVal_comm c2 tΦ]
            ring
    | false =>
      simp only [hb, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      let pv := (e.prim σ mR).eval c ρ
      let pΦ := (e.prim σ mF).eval c Φ
      have hfwd : (fun Φ => F (((Stmt.letMut e body).fwd σ acts mF).eval c Φ)) Φ
          = F (((body.fwd σ acts (mF.keep τ)).eval c ((pΦ, Φ) : Env R (τ :: ΓF))).2) := by
        simp only [Stmt.fwd, hb, Stmt.eval]
        rfl
      rw [hfwd]
      obtain ⟨hT2, hid2⟩ := ih (mF.keep τ) (k.under τ) _ (hF.keep τ) (contSpec_under_keep c hk)
        (τ :: ΓR) (mR.keep τ) r (hR.keep τ) (hA.keep τ) hr
        ((pΦ, Φ) : Env R (τ :: ΓF)) ((pv, ρ) : Env R (τ :: ΓR)) (fun _ v => by
          cases v with
          | here => exact eval_prim_agree σ c hρ e
          | there v => exact hρ _ v)
      beta_reduce at hid2
      generalize hE : (body.fwd σ acts (mF.keep τ)).eval c ((pΦ, Φ) : Env R (τ :: ΓF)) = E at hid2 ⊢
      obtain ⟨p', X'⟩ := E
      generalize hρ2 : r.eval c ((pv, ρ) : Env R (τ :: ΓR)) = ρ2 at hT2 hid2
      obtain ⟨a2, ρ2'⟩ := ρ2
      change pairS (mF.keep τ) (mR.keep τ) ((p', F X') : Env R (τ :: ΓF)) ((pv, ρ) : Env R (τ :: ΓR)) = _ at hid2
      rw [pairS_keep2, pairS_keep2] at hid2
      have hst : (Stmt.letMut (e.prim σ mR) r).eval c ρ = ρ2' := by
        show (r.eval c ((pv, ρ) : Env R (τ :: ΓR))).2 = ρ2'
        rw [hρ2]
      rw [hst]
      refine ⟨fun σ' p hp => hT2 _ (.there p) fun σ'' v q hv => ?_, hid2⟩
      cases v with
      | here => simp [VMap.keep] at hv
      | there v =>
        simp only [VMap.keep, Option.map_eq_some_iff] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        simpa [Var.idx] using hp _ v u hu
  | @assign Γs τ x e =>
    intro ΓF mF k F hF hk ΓR mR st hR hA h Φ ρ hρ
    simp only [Stmt.revC] at h
    cases hks : k (τ :: ΓR) (mR.weaken τ) with
    | none => simp only [hks, reduceCtorEq] at h
    | some kst =>
      cases hts : Stmt.transAssign σ (mR.weaken τ) x e with
      | none => simp only [hks, hts, reduceCtorEq] at h
      | some tst =>
        simp only [hks, hts, Option.some.injEq] at h
        subst h
        -- the values
        let old := ρ.get (mR.prim x)
        let pE := (e.prim σ mF).eval c Φ
        let tE := (e.tan σ mF).eval c Φ
        have hpv : (e.prim σ (mR.weaken τ)).eval c ((old, ρ) : Env R (τ :: ΓR)) = pE :=
          (Expr.Lemmas.eval_prim_weaken σ mR τ c _ _).trans (eval_prim_agree σ c hρ e)
        -- the forward derivative of the assignment
        obtain ⟨Φa, hΦa, hpa, hpair⟩ : ∃ Φa : Env R ΓF, (((Stmt.assign x e).fwd σ acts mF).eval c Φ) = Φa ∧
            PrimAgree mF mR Φa (ρ.set (mR.prim x) pE) ∧
            ∀ ψ : Env R ΓR, pairS mF mR Φa ψ = pairS mF mR Φ ψ
              + (match mF.tan x, mR.tan x with
                | some a, some b => Ty.dotVal τ tE (ψ.get b) - Ty.dotVal τ (Φ.get a) (ψ.get b)
                | _, _ => 0) := by
          cases hxF : mF.tan x with
          | none =>
            refine ⟨Φ.set (mF.prim x) pE, by simp only [Stmt.fwd, hxF, Stmt.eval]; rfl,
              primAgree_set hF hR hρ x pE, fun ψ => ?_⟩
            rw [pairS_setF_prim hF]
            simp
          | some dxF =>
            have hp' : (e.prim σ mF).eval c (Φ.set dxF tE) = pE :=
              Expr.Lemmas.eval_prim_congr σ mF c (fun v =>
                Env.Lemmas.get_set_ne _ _ _ _ (hF.tan_ne_prim x dxF v hxF)) e
            refine ⟨(Φ.set dxF tE).set (mF.prim x) pE, by
                simp only [Stmt.fwd, hxF, Stmt.eval]
                exact congrArg (fun y => Env.set (mF.prim x) y (Env.set dxF tE Φ)) hp',
              primAgree_set hF hR (primAgree_setF_tan hF hρ x dxF hxF tE) x pE, fun ψ => ?_⟩
            rw [pairS_setF_prim hF, pairS_setF hF Φ ψ x dxF hxF tE]
            cases mR.tan x <;> rfl
        -- the program of the transpose
        have hassign : (Stmt.assign ((mR.weaken τ).prim x) (e.prim σ (mR.weaken τ))).eval c
            ((old, ρ) : Env R (τ :: ΓR)) = ((old, ρ.set (mR.prim x) pE) : Env R (τ :: ΓR)) := by
          show Env.set (Var.there (mR.prim x)) ((e.prim σ (mR.weaken τ)).eval c ((old, ρ) : Env R (τ :: ΓR)))
            ((old, ρ) : Env R (τ :: ΓR)) = _
          rw [hpv]
          rfl
        show AgreeT mR ρ ((tst.eval c ((Stmt.assign ((mR.weaken τ).prim x) (.var .here)).eval c
            (kst.eval c ((Stmt.assign ((mR.weaken τ).prim x) (e.prim σ (mR.weaken τ))).eval c
              ((old, ρ) : Env R (τ :: ΓR)))))).2) ∧
          pairS mF mR (F (((Stmt.assign x e).fwd σ acts mF).eval c Φ)) ρ
            = pairS mF mR Φ ((tst.eval c ((Stmt.assign ((mR.weaken τ).prim x) (.var .here)).eval c
              (kst.eval c ((Stmt.assign ((mR.weaken τ).prim x) (e.prim σ (mR.weaken τ))).eval c
                ((old, ρ) : Env R (τ :: ΓR)))))).2)
        rw [hassign, hΦa]
        -- the continuation, after the assignment
        obtain ⟨hT1, hid1⟩ := hk (τ :: ΓR) (mR.weaken τ) kst (hR.weaken τ) (hA.weakenR τ) hks Φa
          ((old, ρ.set (mR.prim x) pE) : Env R (τ :: ΓR)) (fun _ v => hpa _ v)
        generalize hρb : kst.eval c ((old, ρ.set (mR.prim x) pE) : Env R (τ :: ΓR)) = ρb at hT1 hid1 ⊢
        obtain ⟨b0, ρb2⟩ := ρb
        have hold : b0 = old := hT1 _ .here fun _ v q hv => by
          simp only [VMap.weaken, Option.map_eq_some_iff] at hv
          obtain ⟨u, -, rfl⟩ := hv
          simp [Var.idx]
        have hrestore : (Stmt.assign ((mR.weaken τ).prim x) (.var .here)).eval c ((b0, ρb2) : Env R (τ :: ΓR))
            = ((b0, ρb2.set (mR.prim x) old) : Env R (τ :: ΓR)) := by
          show ((b0, ρb2.set (mR.prim x) b0) : Env R (τ :: ΓR)) = _
          rw [hold]
        rw [hrestore]
        -- the values are restored
        have hrestT : ∀ (σ' : Ty) (p : Var ΓR σ'),
            (∀ (σ'' : Ty) (v : Var Γs σ'') (q : Var ΓR σ''), mR.tan v = some q → q.idx ≠ p.idx) →
            (ρb2.set (mR.prim x) old).get p = ρ.get p := by
          intro σ' p hp
          by_cases hpx : (mR.prim x).idx = p.idx
          · obtain ⟨rfl, rfl⟩ := Var.Lemmas.eq_of_idx (mR.prim x) p hpx
            exact Env.Lemmas.get_set_self _ _ _
          · rw [Env.Lemmas.get_set_ne _ _ _ _ hpx]
            have h1 := hT1 _ (.there p) fun σ'' v q hv => by
              simp only [VMap.weaken, Option.map_eq_some_iff] at hv
              obtain ⟨u, hu, rfl⟩ := hv
              simpa [Var.idx] using hp _ v u hu
            exact h1.trans (Env.Lemmas.get_set_ne _ _ _ _ hpx)
        have hrest : PrimAgree mF mR Φ (ρb2.set (mR.prim x) old) := fun _ v =>
          (hrestT _ (mR.prim v) fun _ w q hq => hR.tan_ne_prim w q v hq).trans (hρ _ v)
        have hk1 : pairS mF mR (F Φa) ρ = pairS mF mR Φa (ρb2.set (mR.prim x) old) := by
          rw [← pairS_setR_prim hR (F Φa) ρ x pE, ← pairS_weakenR τ mF mR (F Φa) old, hid1, pairS_weakenR,
            pairS_setR_prim hR]
        cases hxR : mR.tan x with
        | none =>
          have hxF : mF.tan x = none := by
            have := hA x
            rw [hxR] at this
            exact Option.not_isSome_iff_eq_none.mp (by simpa using this)
          simp only [Stmt.transAssign, VMap.weaken, hxR, Option.map_none, Option.some.injEq] at hts
          subst hts
          refine ⟨fun σ' p hp => hrestT σ' p hp, ?_⟩
          show _ = pairS mF mR Φ (ρb2.set (mR.prim x) old)
          rw [hk1, hpair, hxF]
          exact add_zero _
        | some dxR =>
          obtain ⟨dxF, hxF⟩ : ∃ dxF, mF.tan x = some dxF := by
            have := hA x
            rw [hxR, Option.isSome_some] at this
            exact Option.isSome_iff_exists.mp this
          simp only [Stmt.transAssign, VMap.weaken, hxR, Option.map_some, Option.map_eq_some_iff] at hts
          obtain ⟨sw, hsw, rfl⟩ := hts
          let ρc2 := ρb2.set (mR.prim x) old
          let cval := ρc2.get dxR
          let zv := (Expr.zeroOr τ (.var (.there (.there dxR)) : Expr S' (τ :: τ :: ΓR) τ)).eval c
            ((cval, b0, ρc2) : Env R (τ :: τ :: ΓR))
          have hzv : Ty.IsZero τ zv := Expr.Lemmas.isZero_zeroOr c _ _
          have hev : ((Stmt.letMut (.var (.there dxR)) (.seq (.assign (.there (.there dxR))
              (Expr.zeroOr τ (.var (.there (.there dxR))))) sw)).eval c ((b0, ρc2) : Env R (τ :: ΓR))).2
              = (sw.eval c ((cval, b0, ρc2.set dxR zv) : Env R (τ :: τ :: ΓR))).2.2 := rfl
          rw [hev]
          obtain ⟨hT3, hid3⟩ := sweepVal_spec2 σ ((hR.weaken τ).weaken τ) (VMap.SameAct.weakenR (hA.weakenR τ) τ) c Φ τ e .here
            (fun σ'' v q hv => by
              simp only [VMap.weaken, Option.map_eq_some_iff] at hv
              obtain ⟨u, ⟨u', -, rfl⟩, rfl⟩ := hv
              simp [Var.idx]) sw hsw ((cval, b0, ρc2.set dxR zv) : Env R (τ :: τ :: ΓR))
            (fun _ v => (Env.Lemmas.get_set_ne _ _ _ _ (hR.tan_ne_prim x dxR v hxR)).trans (hrest _ v))
          generalize hρf : sw.eval c ((cval, b0, ρc2.set dxR zv) : Env R (τ :: τ :: ΓR)) = ρf at hT3 hid3
          obtain ⟨f0, f1, ρfin⟩ := ρf
          refine ⟨fun σ' p hp => ?_, ?_⟩
          · have h3 := hT3 _ (.there (.there p)) fun σ'' v q hv => by
              simp only [VMap.weaken, Option.map_eq_some_iff] at hv
              obtain ⟨u, ⟨u', hu', rfl⟩, rfl⟩ := hv
              simpa [Var.idx] using hp _ v u' hu'
            refine h3.trans ?_
            show (ρc2.set dxR zv).get p = ρ.get p
            rw [Env.Lemmas.get_set_ne _ _ _ _ (hp _ x dxR hxR)]
            exact hrestT σ' p hp
          · rw [pairS_weakenR, pairS_weakenR, pairS_weakenR, pairS_weakenR, pairS_setR hR Φ ρc2 x dxR hxR, hxF]
              at hid3
            change _ = _ + (Ty.dotVal τ (Φ.get dxF) zv - Ty.dotVal τ (Φ.get dxF) cval) + Ty.dotVal τ cval tE
              at hid3
            rw [Ty.Lemmas.dotVal_zero_right _ _ hzv] at hid3
            show pairS mF mR (F Φa) ρ = pairS mF mR Φ ρfin
            rw [hk1, hpair, hxF, hxR, hid3]
            show _ + (Ty.dotVal τ tE cval - Ty.dotVal τ (Φ.get dxF) cval)
              = _ + (0 - Ty.dotVal τ (Φ.get dxF) cval) + Ty.dotVal τ cval tE
            rw [Ty.Lemmas.dotVal_comm cval tE]
            ring
  | setComp v k e => intro ΓF mF kk F _ _ ΓR mR st _ _ h; simp only [Stmt.revC, reduceCtorEq] at h
  | store b i e => intro ΓF mF kk F _ _ ΓR mR st _ _ h; simp only [Stmt.revC, reduceCtorEq] at h

end Stmt.Lemmas

end Lawful

end NumLean.KernelLang
