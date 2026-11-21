import NumLeanADKernel.Fwd.ExprCorrect

/-!
# The derivative of a statement

`Stmt.fwd_correct`: along a family of runs that the derivative program follows, and when the run at the point
meets no point without a derivative (`Stmt.Smooth`), the derivative statement

* leaves an environment that follows the family of environments the statement leaves (`VMap.Rel`), and
* issues the stores of the statement, each followed by the store of its tangent (`WritesRel`).

The map of the private variables has to be well formed (`VMap.Wf`): different variables and tangents are at
different places, and every variable of a type that carries a derivative has a tangent.
-/

open Filter Topology

namespace KernelLang

open NumLean NumLean.Tensor

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ dp : P}
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
variable {S S' : Sig} {Γ Γ' : List Ty}

/-! ### Environments -/

theorem Var.eq_of_idx : ∀ {Γ : List Ty} {τ σ : Ty} (v : Var Γ τ) (w : Var Γ σ), v.idx = w.idx → ∃ h : τ = σ, h ▸ v = w
  | _, _, _, .here, .here, _ => ⟨rfl, rfl⟩
  | _, _, _, .here, .there _, h => by simp [Var.idx] at h
  | _, _, _, .there _, .here, h => by simp [Var.idx] at h
  | _, _, _, .there v, .there w, h => by
    obtain ⟨rfl, rfl⟩ := Var.eq_of_idx v w (Nat.succ.inj h)
    exact ⟨rfl, rfl⟩

theorem Env.get_set_self : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote ℝ) (ρ : Env ℝ Γ), (ρ.set v x).get v = x
  | _, _, .here, _, _ => rfl
  | _, _, .there v, x, ρ => Env.get_set_self v x ρ.2

theorem Env.get_set_ne : ∀ {Γ : List Ty} {τ σ : Ty} (v : Var Γ τ) (w : Var Γ σ) (x : τ.denote ℝ) (ρ : Env ℝ Γ),
    v.idx ≠ w.idx → (ρ.set v x).get w = ρ.get w
  | _, _, _, .here, .here, _, _, h => absurd rfl h
  | _, _, _, .here, .there _, _, _, _ => rfl
  | _, _, _, .there _, .here, _, _, _ => rfl
  | _, _, _, .there v, .there w, x, ρ, h => Env.get_set_ne v w x ρ.2 fun e => h (congrArg Nat.succ e)

namespace VMap

variable {m : VMap Γ Γ'}

/-- **The map is well formed**: different variables are at different places, and tangents are at places of their
own. -/
structure Wf (m : VMap Γ Γ') : Prop where
  prim_inj : ∀ {τ σ : Ty} (v : Var Γ τ) (w : Var Γ σ), (m.prim v).idx = (m.prim w).idx → v.idx = w.idx
  tan_ne_prim : ∀ {τ σ : Ty} (v : Var Γ τ) (dv : Var Γ' τ) (w : Var Γ σ), m.tan v = some dv → dv.idx ≠ (m.prim w).idx
  tan_inj : ∀ {τ σ : Ty} (v : Var Γ τ) (dv : Var Γ' τ) (w : Var Γ σ) (dw : Var Γ' σ),
    m.tan v = some dv → m.tan w = some dw → dv.idx = dw.idx → v.idx = w.idx

/-- Every variable of a type that carries a derivative has a tangent (the shared arrays, the outputs). -/
def Full (m : VMap Γ Γ') : Prop := ∀ {τ : Ty} (v : Var Γ τ), m.tan v = none → τ.isDiff = false

theorem Wf.dual (h : m.Wf) (σ : Ty) : (m.dual σ).Wf where
  prim_inj v w e := by
    cases v <;> cases w <;> simp only [VMap.dual, Var.idx] at e ⊢
    · omega
    · omega
    · exact congrArg Nat.succ (h.prim_inj _ _ (by omega))
  tan_ne_prim v dv w e := by
    cases v with
    | here => cases w <;> (simp only [VMap.dual, Option.some.injEq] at e; subst e; simp [VMap.dual, Var.idx])
    | there v =>
      simp only [VMap.dual, Option.map_eq_some_iff] at e
      obtain ⟨u, hu, rfl⟩ := e
      cases w with
      | here => simp [VMap.dual, Var.idx]
      | there w =>
        have := h.tan_ne_prim v u w hu
        simp only [VMap.dual, Var.idx]
        omega
  tan_inj v dv w dw ev ew e := by
    cases v with
    | here =>
      cases w with
      | here => rfl
      | there w =>
        simp only [VMap.dual, Option.some.injEq, Option.map_eq_some_iff] at ev ew
        obtain ⟨u, -, rfl⟩ := ew
        subst ev
        simp [Var.idx] at e
    | there v =>
      simp only [VMap.dual, Option.map_eq_some_iff] at ev
      obtain ⟨u, hu, rfl⟩ := ev
      cases w with
      | here =>
        simp only [VMap.dual, Option.some.injEq] at ew
        subst ew
        simp [Var.idx] at e
      | there w =>
        simp only [VMap.dual, Option.map_eq_some_iff] at ew
        obtain ⟨u', hu', rfl⟩ := ew
        simp only [Var.idx] at e ⊢
        exact congrArg Nat.succ (h.tan_inj v u w u' hu hu' (by omega))

theorem Wf.keep (h : m.Wf) (σ : Ty) : (m.keep σ).Wf where
  prim_inj v w e := by
    cases v <;> cases w <;> simp only [VMap.keep, Var.idx] at e ⊢
    · omega
    · omega
    · exact congrArg Nat.succ (h.prim_inj _ _ (by omega))
  tan_ne_prim v dv w e := by
    cases v with
    | here => simp [VMap.keep] at e
    | there v =>
      simp only [VMap.keep, Option.map_eq_some_iff] at e
      obtain ⟨u, hu, rfl⟩ := e
      cases w with
      | here => simp [VMap.keep, Var.idx]
      | there w =>
        have := h.tan_ne_prim v u w hu
        simp only [VMap.keep, Var.idx]
        omega
  tan_inj v dv w dw ev ew e := by
    cases v with
    | here => simp [VMap.keep] at ev
    | there v =>
      simp only [VMap.keep, Option.map_eq_some_iff] at ev
      obtain ⟨u, hu, rfl⟩ := ev
      cases w with
      | here => simp [VMap.keep] at ew
      | there w =>
        simp only [VMap.keep, Option.map_eq_some_iff] at ew
        obtain ⟨u', hu', rfl⟩ := ew
        simp only [Var.idx] at e ⊢
        exact congrArg Nat.succ (h.tan_inj v u w u' hu hu' (by omega))

/-- The environment of the derivative program after an assignment to `v` and to its tangent. -/
def setDual (m : VMap Γ Γ') (ρ' : Env ℝ Γ') {τ : Ty} (v : Var Γ τ) (x dx : τ.denote ℝ) : Env ℝ Γ' :=
  match m.tan v with
  | some dv => (ρ'.set dv dx).set (m.prim v) x
  | none => ρ'.set (m.prim v) x

theorem setDual_get_of_ne (ρ' : Env ℝ Γ') {τ σ : Ty} (v : Var Γ τ) (x dx : τ.denote ℝ) (u : Var Γ' σ)
    (h1 : (m.prim v).idx ≠ u.idx) (h2 : ∀ dv, m.tan v = some dv → dv.idx ≠ u.idx) :
    (m.setDual ρ' v x dx).get u = ρ'.get u := by
  unfold setDual
  cases ht : m.tan v with
  | some dv => simp only; rw [Env.get_set_ne _ _ _ _ h1, Env.get_set_ne _ _ _ _ (h2 dv ht)]
  | none => simp only; rw [Env.get_set_ne _ _ _ _ h1]

theorem setDual_get_prim (ρ' : Env ℝ Γ') {τ : Ty} (v : Var Γ τ) (x dx : τ.denote ℝ) :
    (m.setDual ρ' v x dx).get (m.prim v) = x := by
  unfold setDual
  cases ht : m.tan v <;> simp only <;> rw [Env.get_set_self]

variable {ρ : P → Env ℝ Γ} {ρ' : Env ℝ Γ'}

theorem TanRel.congr {τ : Ty} {v : Var Γ τ} {f g : P → τ.denote ℝ} (he : f =ᶠ[𝓝 p₀] g)
    (h : m.TanRel p₀ dp ρ' v g) : m.TanRel p₀ dp ρ' v f := by
  unfold TanRel at h ⊢
  cases ht : m.tan v with
  | some dv => rw [ht] at h; exact TyRel.congr he h
  | none =>
    rw [ht] at h
    filter_upwards [he, h] with p hp1 hp2
    rw [hp1, hp2, he.self_of_nhds]

theorem Rel.congr {ρ₂ : P → Env ℝ Γ} (he : ρ =ᶠ[𝓝 p₀] ρ₂) (h : m.Rel p₀ dp ρ₂ ρ') : m.Rel p₀ dp ρ ρ' where
  prim v := by rw [h.prim v, he.self_of_nhds]
  tan v := TanRel.congr (he.mono fun p hp => by simp only [hp]) (h.tan v)

/-- **An assignment**: the variable gets the value and its tangent variable the tangent; a variable without a
tangent variable gets a value that is constant near the point. -/
theorem Rel.set (hw : m.Wf) (h : m.Rel p₀ dp ρ ρ') {τ : Ty} (v : Var Γ τ) {x : P → τ.denote ℝ} {dx : τ.denote ℝ}
    (hx : TyRel p₀ dp τ x dx) (hx0 : m.tan v = none → ∀ᶠ p in 𝓝 p₀, x p = x p₀) :
    m.Rel p₀ dp (fun p => (ρ p).set v (x p)) (m.setDual ρ' v (x p₀) dx) where
  prim w := by
    by_cases hvw : v.idx = w.idx
    · obtain ⟨rfl, rfl⟩ := Var.eq_of_idx v w hvw
      rw [setDual_get_prim, Env.get_set_self]
    · rw [setDual_get_of_ne _ _ _ _ _ (fun e => hvw (hw.prim_inj v w e)) (fun dv hdv => hw.tan_ne_prim v dv w hdv),
        Env.get_set_ne _ _ _ _ hvw, h.prim]
  tan w := by
    by_cases hvw : v.idx = w.idx
    · obtain ⟨rfl, rfl⟩ := Var.eq_of_idx v w hvw
      have e : (fun p => ((ρ p).set v (x p)).get v) = x := funext fun p => Env.get_set_self _ _ _
      rw [e]
      unfold TanRel
      cases ht : m.tan v with
      | some dv =>
        simp only [setDual, ht]
        rw [Env.get_set_ne _ _ _ _ (hw.tan_ne_prim v dv v ht).symm, Env.get_set_self]
        exact hx
      | none => exact hx0 ht
    · have e : (fun p => ((ρ p).set v (x p)).get w) = fun p => (ρ p).get w :=
        funext fun p => Env.get_set_ne _ _ _ _ hvw
      rw [e]
      have hwt := h.tan w
      unfold TanRel at hwt ⊢
      cases ht : m.tan w with
      | some dw =>
        rw [ht] at hwt
        simp only
        rw [setDual_get_of_ne _ _ _ _ _ (hw.tan_ne_prim w dw v ht).symm
          (fun dv hdv e => hvw (hw.tan_inj v dv w dw hdv ht e))]
        exact hwt
      | none => rw [ht] at hwt; exact hwt

/-- Under a declaration with a tangent. -/
theorem Rel.dual (h : m.Rel p₀ dp ρ ρ') {τ : Ty} {x : P → τ.denote ℝ} {dx : τ.denote ℝ} (hx : TyRel p₀ dp τ x dx) :
    (m.dual τ).Rel p₀ dp (fun p => (x p, ρ p)) (x p₀, dx, ρ') where
  prim v := by
    cases v with
    | here => rfl
    | there v => exact h.prim v
  tan v := by
    cases v with
    | here => exact hx
    | there v =>
      have := h.tan v
      unfold TanRel at this ⊢
      simp only [VMap.dual]
      cases ht : m.tan v with
      | some dv => rw [ht] at this; exact this
      | none => rw [ht] at this; exact this

/-- Under a declaration without a tangent, of a value that is constant near the point. -/
theorem Rel.keep (h : m.Rel p₀ dp ρ ρ') {τ : Ty} {x : P → τ.denote ℝ}
    (hx : ∀ᶠ p in 𝓝 p₀, x p = x p₀) :
    (m.keep τ).Rel p₀ dp (fun p => (x p, ρ p)) (x p₀, ρ') where
  prim v := by
    cases v with
    | here => rfl
    | there v => exact h.prim v
  tan v := by
    cases v with
    | here => exact hx
    | there v =>
      have := h.tan v
      unfold TanRel at this ⊢
      simp only [VMap.keep]
      cases ht : m.tan v with
      | some dv => rw [ht] at this; exact this
      | none => rw [ht] at this; exact this

/-- After the scope of a declaration with a tangent. -/
theorem Rel.tail_dual {τ : Ty} {E : P → Env ℝ (τ :: Γ)} {E' : Env ℝ (τ :: τ :: Γ')}
    (h : (m.dual τ).Rel p₀ dp E E') : m.Rel p₀ dp (fun p => (E p).2) E'.2.2 where
  prim v := h.prim (.there v)
  tan v := by
    have := h.tan (.there v)
    unfold TanRel at this ⊢
    simp only [VMap.dual] at this
    cases ht : m.tan v with
    | some dv => rw [ht] at this; exact this
    | none => rw [ht] at this; exact this

/-- After the scope of a declaration without a tangent. -/
theorem Rel.tail_keep {τ : Ty} {E : P → Env ℝ (τ :: Γ)} {E' : Env ℝ (τ :: Γ')}
    (h : (m.keep τ).Rel p₀ dp E E') : m.Rel p₀ dp (fun p => (E p).2) E'.2 where
  prim v := h.prim (.there v)
  tan v := by
    have := h.tan (.there v)
    unfold TanRel at this ⊢
    simp only [VMap.keep] at this
    cases ht : m.tan v with
    | some dv => rw [ht] at this; exact this
    | none => rw [ht] at this; exact this

end VMap

/-- Setting a component of a small array, at an index that is constant near the point. -/
theorem TyRel.vset {r : Rank} {s : Shape r} {f : P → SmallTensor ℝ s} {df : SmallTensor ℝ s}
    (hf : TyRel p₀ dp (.arr s) f df) {k : P → Int} (hk : ∀ᶠ p in 𝓝 p₀, k p = k p₀) {x : P → ℝ} {dx : ℝ}
    (hx : HasTan p₀ dp x dx) :
    TyRel p₀ dp (.arr s) (fun p => vset (f p) (k p) (x p)) (vset df (k p₀) dx) := by
  intro j
  by_cases hin : 0 ≤ k p₀ ∧ (k p₀).toNat < s.numel
  · by_cases hj : j.val = (k p₀).toNat
    · refine HasTan.congr (g := x) (hk.mono fun p hp => ?_) ?_
      · simp only [KernelLang.vset, hp, hin, and_self, ite_true, SmallTensor.Lemmas.getFlat_ofFlat, hj]
      · simpa only [KernelLang.vset, hin, and_self, ite_true, SmallTensor.Lemmas.getFlat_ofFlat, hj] using hx
    · refine HasTan.congr (g := fun p => (f p).getFlat j) (hk.mono fun p hp => ?_) ?_
      · simp only [KernelLang.vset, hp, hin, and_self, ite_true, SmallTensor.Lemmas.getFlat_ofFlat, hj, ite_false]
      · simpa only [KernelLang.vset, hin, and_self, ite_true, SmallTensor.Lemmas.getFlat_ofFlat, hj, ite_false] using hf j
  · refine HasTan.congr (g := fun p => (f p).getFlat j) (hk.mono fun p hp => ?_) ?_
    · simp only [KernelLang.vset, hp, hin, ite_false]
    · simpa only [KernelLang.vset, hin, ite_false] using hf j

/-! ### Stores -/

/-- **The stores of the derivative program are the stores of the family, each followed by the store of its
tangent** (for an output with a tangent). The targets and the indices are constant near the point. -/
inductive WritesRel {O O' : List Ty} (p₀ dp : P) (mo : VMap O O') :
    (P → List (Write ℝ O)) → List (Write ℝ O') → Prop where
  | nil {ws : P → List (Write ℝ O)} (h : ∀ᶠ p in 𝓝 p₀, ws p = []) : WritesRel p₀ dp mo ws []
  | consT {τ : Ty} (b : Var O τ) (db : Var O' τ) (hb : mo.tan b = some db) (i : Int) (x : P → τ.denote ℝ)
      (dx : τ.denote ℝ) {ws rest : P → List (Write ℝ O)} {rest' : List (Write ℝ O')}
      (h : ∀ᶠ p in 𝓝 p₀, ws p = { target := b, idx := i, val := x p } :: rest p)
      (hx : TyRel p₀ dp τ x dx) (hr : WritesRel p₀ dp mo rest rest') :
      WritesRel p₀ dp mo ws
        ({ target := mo.prim b, idx := i, val := x p₀ } :: { target := db, idx := i, val := dx } :: rest')
  | consN {τ : Ty} (b : Var O τ) (hb : mo.tan b = none) (i : Int) (x : P → τ.denote ℝ)
      (dx : τ.denote ℝ) {ws rest : P → List (Write ℝ O)} {rest' : List (Write ℝ O')}
      (h : ∀ᶠ p in 𝓝 p₀, ws p = { target := b, idx := i, val := x p } :: rest p)
      (hx : TyRel p₀ dp τ x dx) (hr : WritesRel p₀ dp mo rest rest') :
      WritesRel p₀ dp mo ws ({ target := mo.prim b, idx := i, val := x p₀ } :: rest')

namespace WritesRel

variable {O O' : List Ty} {mo : VMap O O'}

theorem congr {ws ws₂ : P → List (Write ℝ O)} {l : List (Write ℝ O')} (he : ws =ᶠ[𝓝 p₀] ws₂)
    (h : WritesRel p₀ dp mo ws₂ l) : WritesRel p₀ dp mo ws l := by
  cases h with
  | nil h => exact .nil ((he.and h).mono fun p hp => hp.1.trans hp.2)
  | consT b db hb i x dx h hx hr => exact .consT b db hb i x dx ((he.and h).mono fun p hp => hp.1.trans hp.2) hx hr
  | consN b hb i x dx h hx hr => exact .consN b hb i x dx ((he.and h).mono fun p hp => hp.1.trans hp.2) hx hr

theorem append {a b : P → List (Write ℝ O)} {a' b' : List (Write ℝ O')} (ha : WritesRel p₀ dp mo a a')
    (hb : WritesRel p₀ dp mo b b') : WritesRel p₀ dp mo (fun p => a p ++ b p) (a' ++ b') := by
  induction ha with
  | nil h => exact congr (h.mono fun p hp => by simp only [hp, List.nil_append]) hb
  | consT v dv hv i x dx h hx _ ih =>
    exact .consT v dv hv i x dx (h.mono fun p hp => by simp only [hp, List.cons_append]) hx ih
  | consN v hv i x dx h hx _ ih =>
    exact .consN v hv i x dx (h.mono fun p hp => by simp only [hp, List.cons_append]) hx ih

end WritesRel

/-! ### The theorem -/

variable {σ : SMap S S'} {c : P → Ctx ℝ S} {c' : Ctx ℝ S'}

/-- **The map covers the statement**: every variable the statement assigns to has a tangent variable, or a type
without a derivative. (A declared variable without a tangent is one that is not assigned to: `Stmt.fwd`.) -/
def Stmt.Covered (m : VMap Γ Γ') (s : Stmt S Γ) : Prop :=
  ∀ {τ : Ty} (v : Var Γ τ), s.assigns v = true → (m.tan v).isSome = true ∨ τ.isDiff = false

theorem Var.idx_beq_self {Γ : List Ty} {τ : Ty} (v : Var Γ τ) : (v.idx == v.idx) = true := by simp

/-- The map of a declaration covers the rest. -/
theorem Stmt.Covered.letMut {m : VMap Γ Γ'} {τ : Ty} {e : Expr S Γ τ} {rest : Stmt S (τ :: Γ)}
    (h : Stmt.Covered m (.letMut e rest)) :
    (τ.isDiff && (e.active σ m || rest.assigns .here)) = true → Stmt.Covered (m.dual τ) rest := by
  intro _ σ' v hv
  cases v with
  | here => exact .inl rfl
  | there v =>
    rcases h v hv with h' | h'
    · left
      simp only [VMap.dual]
      cases ht : m.tan v with
      | some dv => rfl
      | none => rw [ht] at h'; cases h'
    · exact .inr h'

theorem Stmt.Covered.letMut_keep {m : VMap Γ Γ'} {τ : Ty} {e : Expr S Γ τ} {rest : Stmt S (τ :: Γ)}
    (h : Stmt.Covered m (.letMut e rest)) :
    (τ.isDiff && (e.active σ m || rest.assigns .here)) = false → Stmt.Covered (m.keep τ) rest := by
  intro hD σ' v hv
  cases v with
  | here =>
    rcases Bool.and_eq_false_iff.mp hD with h' | h'
    · exact .inr h'
    · rw [(Bool.or_eq_false_iff.mp h').2] at hv; cases hv
  | there v =>
    rcases h v hv with h' | h'
    · left
      simp only [VMap.keep]
      cases ht : m.tan v with
      | some dv => rfl
      | none => rw [ht] at h'; cases h'
    · exact .inr h'

theorem Stmt.Covered.forRange {m : VMap Γ Γ'} {lo hi : Expr S Γ .int} {body : Stmt S (.int :: Γ)}
    (h : Stmt.Covered m (.forRange lo hi body)) : Stmt.Covered (m.keep .int) body := by
  intro σ' v hv
  cases v with
  | here => exact .inr rfl
  | there v =>
    rcases h v hv with h' | h'
    · left
      simp only [VMap.keep]
      cases ht : m.tan v with
      | some dv => rfl
      | none => rw [ht] at h'; cases h'
    · exact .inr h'

/-- **The derivative statement computes the derivative of the statement**: it leaves the environment and issues
the stores that follow the family of runs of the statement. -/
theorem Stmt.fwd_correct (hr : ∀ r ∈ σ.rules, r.Correct) (hc : CtxRel p₀ dp σ c c') {Γ : List Ty}
    (s : Stmt S Γ) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ') (_ : m.Wf) (_ : s.Covered m) (ρ : P → Env ℝ Γ) (ρ' : Env ℝ Γ'),
      m.Rel p₀ dp ρ ρ' → s.Smooth σ (c p₀) m (ρ p₀) →
      m.Rel p₀ dp (fun p => s.eval (c p) (ρ p)) ((s.fwd σ m).eval c' ρ') ∧
      WritesRel p₀ dp σ.outs (fun p => s.writes (c p) (ρ p)) ((s.fwd σ m).writes c' ρ') := by
  induction s with
  | skip =>
    intro Γ' m hw _ ρ ρ' h _
    exact ⟨h, .nil (.of_forall fun _ => rfl)⟩
  | seq a b iha ihb =>
    intro Γ' m hw hcov ρ ρ' h hs
    obtain ⟨h1, w1⟩ := iha m hw (fun v hv => hcov v (by simp only [Stmt.assigns, hv, Bool.true_or])) ρ ρ' h hs.1
    obtain ⟨h2, w2⟩ := ihb m hw (fun v hv => hcov v (by simp only [Stmt.assigns, hv, Bool.or_true])) _ _ h1 hs.2
    exact ⟨h2, w1.append w2⟩
  | @assign Γ τ v e =>
    intro Γ' m hw hcov ρ ρ' h hs
    obtain ⟨he, he0⟩ := e.tan_correct' hr hc h hs
    have hx0 : m.tan v = none → ∀ᶠ p in 𝓝 p₀, e.eval (c p) (ρ p) = e.eval (c p₀) (ρ p₀) := fun ht => by
      rcases hcov v (Var.idx_beq_self v) with h' | h'
      · rw [ht] at h'; cases h'
      · exact TyRel.eventually_const h' he
    have hset := h.set hw v he hx0
    have hev : ((Stmt.assign v e).fwd σ m).eval c' ρ' =
          m.setDual ρ' v (e.eval (c p₀) (ρ p₀)) ((e.tan σ m).eval c' ρ') ∧
        ((Stmt.assign v e).fwd σ m).writes c' ρ' = [] := by
      simp only [Stmt.fwd, VMap.setDual]
      cases ht : m.tan v with
      | some dv =>
        simp only [Stmt.eval, Stmt.writes, List.append_nil, and_true]
        rw [Expr.prim_eval hc (ρ₀ := ρ p₀) fun w => by
          rw [Env.get_set_ne _ _ _ _ (hw.tan_ne_prim v dv w ht), h.prim]]
      | none =>
        simp only [Stmt.eval, Stmt.writes, and_true]
        rw [Expr.prim_eval hc h.prim]
    rw [hev.1, hev.2]
    exact ⟨hset, .nil (.of_forall fun _ => rfl)⟩
  | setComp v k e =>
    intro Γ' m hw hcov ρ ρ' h hs
    have hk := TyRel.eventually_const rfl (k.tan_correct hr hc h hs.1)
    have he : HasTan p₀ dp (fun p => e.eval (c p) (ρ p)) ((e.tan σ m).eval c' ρ') := e.tan_correct hr hc h hs.2
    cases ht : m.tan v with
    | none =>
      rcases hcov v (Var.idx_beq_self v) with h' | h'
      · rw [ht] at h'; cases h'
      · simp [Ty.isDiff] at h'
    | some dv =>
      have hv := h.tan v
      unfold VMap.TanRel at hv
      rw [ht] at hv
      have hset := h.set hw v (TyRel.vset hv hk he) (fun h0 => by rw [ht] at h0; cases h0)
      have hag : ∀ {τ : Ty} (w : Var _ τ),
          (ρ'.set dv (vset (ρ'.get dv) (k.eval (c p₀) (ρ p₀)) ((e.tan σ m).eval c' ρ'))).get (m.prim w) =
            (ρ p₀).get w := fun w => by
        rw [Env.get_set_ne _ _ _ _ (hw.tan_ne_prim v dv w ht), h.prim]
      have hev : ((Stmt.setComp v k e).fwd σ m).eval c' ρ' =
            m.setDual ρ' v (vset ((ρ p₀).get v) (k.eval (c p₀) (ρ p₀)) (e.eval (c p₀) (ρ p₀)))
              (vset (ρ'.get dv) (k.eval (c p₀) (ρ p₀)) ((e.tan σ m).eval c' ρ')) ∧
          ((Stmt.setComp v k e).fwd σ m).writes c' ρ' = [] := by
        simp only [Stmt.fwd, ht, Stmt.eval, Stmt.writes, VMap.setDual, Expr.prim_eval hc h.prim,
          Expr.prim_eval hc hag, hag, List.append_nil, and_true]
      rw [hev.1, hev.2]
      exact ⟨hset, .nil (.of_forall fun _ => rfl)⟩
  | @letMut Γ τ e rest ih =>
    intro Γ' m hw hcov ρ ρ' h hs
    obtain ⟨hse, hsr⟩ := hs
    obtain ⟨he, he0⟩ := e.tan_correct' hr hc h hse
    cases hD : (τ.isDiff && (e.active σ m || rest.assigns .here)) with
    | true =>
      rw [hD] at hsr
      obtain ⟨h3, w3⟩ := ih (m.dual τ) (hw.dual τ) (hcov.letMut (σ := σ) hD) _ _ (h.dual he) hsr
      have hev : (Stmt.letMut e rest).fwd σ m =
          .letMut (e.tan σ m) (.letMut (e.prim σ (m.weaken τ)) (rest.fwd σ (m.dual τ))) := by
        simp only [Stmt.fwd, hD]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes]
      rw [Expr.prim_eval hc (m := m.weaken τ) (ρ' := ((e.tan σ m).eval c' ρ', ρ')) (ρ₀ := ρ p₀) (fun w => h.prim w)]
      exact ⟨h3.tail_dual, w3⟩
    | false =>
      rw [hD] at hsr
      have hx : ∀ᶠ p in 𝓝 p₀, e.eval (c p) (ρ p) = e.eval (c p₀) (ρ p₀) := by
        rcases Bool.and_eq_false_iff.mp hD with h' | h'
        · exact TyRel.eventually_const h' he
        · exact he0 (Bool.or_eq_false_iff.mp h').1
      obtain ⟨h3, w3⟩ := ih (m.keep τ) (hw.keep τ) (hcov.letMut_keep (σ := σ) hD) _ _ (h.keep hx) hsr
      have hev : (Stmt.letMut e rest).fwd σ m = .letMut (e.prim σ m) (rest.fwd σ (m.keep τ)) := by
        simp only [Stmt.fwd, hD]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes]
      rw [Expr.prim_eval hc h.prim]
      exact ⟨h3.tail_keep, w3⟩
  | ite k t e iht ihe =>
    intro Γ' m hw hcov ρ ρ' h hs
    have hk := TyRel.eventually_const rfl (k.tan_correct hr hc h hs.1)
    cases hkv : k.eval (c p₀) (ρ p₀) with
    | true =>
      obtain ⟨h1, w1⟩ := iht m hw (fun v hv => hcov v (by simp only [Stmt.assigns, hv, Bool.true_or])) ρ ρ' h
        (hs.2.1 hkv)
      have hev : ((Stmt.ite k t e).fwd σ m).eval c' ρ' = (t.fwd σ m).eval c' ρ' ∧
          ((Stmt.ite k t e).fwd σ m).writes c' ρ' = (t.fwd σ m).writes c' ρ' := by
        simp only [Stmt.fwd, Stmt.eval, Stmt.writes, Expr.prim_eval hc h.prim, hkv, Bool.cond_true, and_self]
      rw [hev.1, hev.2]
      exact ⟨h1.congr (hk.mono fun p hp => by simp only [Stmt.eval, hp, hkv, Bool.cond_true]),
        w1.congr (hk.mono fun p hp => by simp only [Stmt.writes, hp, hkv, Bool.cond_true])⟩
    | false =>
      obtain ⟨h1, w1⟩ := ihe m hw (fun v hv => hcov v (by simp only [Stmt.assigns, hv, Bool.or_true])) ρ ρ' h
        (hs.2.2 hkv)
      have hev : ((Stmt.ite k t e).fwd σ m).eval c' ρ' = (e.fwd σ m).eval c' ρ' ∧
          ((Stmt.ite k t e).fwd σ m).writes c' ρ' = (e.fwd σ m).writes c' ρ' := by
        simp only [Stmt.fwd, Stmt.eval, Stmt.writes, Expr.prim_eval hc h.prim, hkv, Bool.cond_false, and_self]
      rw [hev.1, hev.2]
      exact ⟨h1.congr (hk.mono fun p hp => by simp only [Stmt.eval, hp, hkv, Bool.cond_false]),
        w1.congr (hk.mono fun p hp => by simp only [Stmt.writes, hp, hkv, Bool.cond_false])⟩
  | forRange lo hi body ih =>
    intro Γ' m hw hcov ρ ρ' h hs
    have hl := TyRel.eventually_const rfl (lo.tan_correct hr hc h hs.1)
    have hh := TyRel.eventually_const rfl (hi.tan_correct hr hc h hs.2.1)
    have key : ∀ n : Nat, n ≤ (hi.eval (c p₀) (ρ p₀) - lo.eval (c p₀) (ρ p₀)).toNat →
        m.Rel p₀ dp
          (fun p => (forLoop (lo.eval (c p₀) (ρ p₀)) n
            (fun i (st : Env ℝ _ × List (Write ℝ S.outs)) =>
              ((body.eval (c p) (i, st.1)).2, st.2 ++ body.writes (c p) (i, st.1))) (ρ p, [])).1)
          (forLoop (lo.eval (c p₀) (ρ p₀)) n
            (fun i (st : Env ℝ _ × List (Write ℝ S'.outs)) =>
              (((body.fwd σ (m.keep .int)).eval c' (i, st.1)).2,
                st.2 ++ (body.fwd σ (m.keep .int)).writes c' (i, st.1))) (ρ', [])).1 ∧
        WritesRel p₀ dp σ.outs
          (fun p => (forLoop (lo.eval (c p₀) (ρ p₀)) n
            (fun i (st : Env ℝ _ × List (Write ℝ S.outs)) =>
              ((body.eval (c p) (i, st.1)).2, st.2 ++ body.writes (c p) (i, st.1))) (ρ p, [])).2)
          (forLoop (lo.eval (c p₀) (ρ p₀)) n
            (fun i (st : Env ℝ _ × List (Write ℝ S'.outs)) =>
              (((body.fwd σ (m.keep .int)).eval c' (i, st.1)).2,
                st.2 ++ (body.fwd σ (m.keep .int)).writes c' (i, st.1))) (ρ', [])).2 := by
      intro n
      induction n with
      | zero => intro _; exact ⟨h, .nil (.of_forall fun _ => rfl)⟩
      | succ n ihn =>
        intro hn
        obtain ⟨h1, w1⟩ := ihn (by omega)
        have hsm := hs.2.2 n (by omega)
        rw [← Stmt.Lemmas.writes_loop_fst (lo.eval (c p₀) (ρ p₀)) n (fun i ρ => (body.eval (c p₀) (i, ρ)).2)
          (fun i ρ => body.writes (c p₀) (i, ρ)) (ρ p₀) []] at hsm
        have h2 := h1.keep (τ := .int) (x := fun _ => lo.eval (c p₀) (ρ p₀) + n) (.of_forall fun _ => rfl)
        obtain ⟨h3, w3⟩ := ih (m.keep .int) (hw.keep .int) hcov.forRange _ _ h2 hsm
        simp only [Lemmas.forLoop_succ]
        exact ⟨h3.tail_keep, w1.append w3⟩
    obtain ⟨h1, w1⟩ := key _ (Nat.le_refl _)
    have hev : ((Stmt.forRange lo hi body).fwd σ m).eval c' ρ' =
          (forLoop (lo.eval (c p₀) (ρ p₀)) (hi.eval (c p₀) (ρ p₀) - lo.eval (c p₀) (ρ p₀)).toNat
            (fun i (st : Env ℝ _ × List (Write ℝ S'.outs)) =>
              (((body.fwd σ (m.keep .int)).eval c' (i, st.1)).2,
                st.2 ++ (body.fwd σ (m.keep .int)).writes c' (i, st.1))) (ρ', [])).1 ∧
        ((Stmt.forRange lo hi body).fwd σ m).writes c' ρ' =
          (forLoop (lo.eval (c p₀) (ρ p₀)) (hi.eval (c p₀) (ρ p₀) - lo.eval (c p₀) (ρ p₀)).toNat
            (fun i (st : Env ℝ _ × List (Write ℝ S'.outs)) =>
              (((body.fwd σ (m.keep .int)).eval c' (i, st.1)).2,
                st.2 ++ (body.fwd σ (m.keep .int)).writes c' (i, st.1))) (ρ', [])).2 := by
      simp only [Stmt.fwd, Stmt.eval, Stmt.writes, Expr.prim_eval hc h.prim]
      exact ⟨(Stmt.Lemmas.writes_loop_fst _ _ (fun i ρ => ((body.fwd σ (m.keep .int)).eval c' (i, ρ)).2)
        (fun i ρ => (body.fwd σ (m.keep .int)).writes c' (i, ρ)) _ _).symm, trivial⟩
    rw [hev.1, hev.2]
    refine ⟨h1.congr ?_, w1.congr ?_⟩
    · filter_upwards [hl, hh] with p hpl hph
      simp only [Stmt.eval, hpl, hph]
      exact (Stmt.Lemmas.writes_loop_fst _ _ (fun i ρ => (body.eval (c p) (i, ρ)).2)
        (fun i ρ => body.writes (c p) (i, ρ)) _ _).symm
    · filter_upwards [hl, hh] with p hpl hph
      simp only [Stmt.writes, hpl, hph]
  | store b i e =>
    intro Γ' m hw _ ρ ρ' h hs
    have hi := TyRel.eventually_const rfl (i.tan_correct hr hc h hs.1)
    have he := e.tan_correct hr hc h hs.2
    cases ht : σ.outs.tan b with
    | some db =>
      have hev : (Stmt.store b i e).fwd σ m =
          .seq (.store (σ.outs.prim b) (i.prim σ m) (e.prim σ m)) (.store db (i.prim σ m) (e.tan σ m)) := by
        simp only [Stmt.fwd, ht]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes, Expr.prim_eval hc h.prim, List.singleton_append]
      exact ⟨h, .consT b db ht (i.eval (c p₀) (ρ p₀)) (fun p => e.eval (c p) (ρ p)) _ (rest := fun _ => [])
        (hi.mono fun p hp => by simp only [hp]) he (.nil (.of_forall fun _ => rfl))⟩
    | none =>
      have hev : (Stmt.store b i e).fwd σ m = .store (σ.outs.prim b) (i.prim σ m) (e.prim σ m) := by
        simp only [Stmt.fwd, ht]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes, Expr.prim_eval hc h.prim]
      exact ⟨h, .consN b ht (i.eval (c p₀) (ρ p₀)) (fun p => e.eval (c p) (ρ p)) _ (rest := fun _ => [])
        (hi.mono fun p hp => by simp only [hp]) he (.nil (.of_forall fun _ => rfl))⟩

end KernelLang
