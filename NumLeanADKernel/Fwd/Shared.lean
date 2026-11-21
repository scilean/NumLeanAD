import NumLeanADKernel.Fwd.StmtCorrect

/-!
# Shared arrays and the stores of a step

What the proof of a step needs about two lists side by side (`Var.inl`, `Var.inr`, `VMap.append`, `VMap.pre`) and
about the stores of a step:

* `VMap.BufsRel.append`, `VMap.Rel.pre`: the buffers and the parameters that a work item sees (`wctx`);
* `WritesRel.valueAt`: **what a shared array holds after the stores of a step**: the derivative program's array has
  the value of the family at the point, and its tangent array has the tangent;
* `WritesRel.toOuts`, `WritesRel.flatMap`: the stores to the outputs of the launch, over the work items.
-/

open Filter Topology

namespace KernelLang

open NumLean NumLean.Tensor

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ dp : P}
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]

/-! ### Two lists side by side -/

namespace Var

theorem split_inl_eq : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ), Var.split Γ (Var.inl v : Var (Γ ++ Δ) τ) = .inl v
  | _ :: _, _, _, .here => rfl
  | _ :: _, _, _, .there v => by simp only [Var.inl, Var.split, split_inl_eq v]

theorem split_inr_eq : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ), Var.split Γ (Var.inr Γ v) = .inr v
  | [], _, _, _ => rfl
  | _ :: Γ, _, _, v => by simp only [Var.inr, Var.split, split_inr_eq Γ v]

theorem split_spec : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var (Γ ++ Δ) τ),
    (∃ u : Var Γ τ, v = Var.inl u) ∨ (∃ u : Var Δ τ, v = Var.inr Γ u)
  | [], _, _, v => .inr ⟨v, rfl⟩
  | _ :: _, _, _, .here => .inl ⟨.here, rfl⟩
  | _ :: Γ, _, _, .there v => by
    rcases split_spec Γ v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact .inl ⟨.there u, rfl⟩
    · exact .inr ⟨u, rfl⟩

theorem castTo?_self : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote ℝ), Var.castTo? v v x = some x
  | _, _, .here, _ => rfl
  | _, _, .there v, x => castTo?_self v x

theorem castTo?_ne : ∀ {Γ : List Ty} {σ τ : Ty} (u : Var Γ σ) (v : Var Γ τ) (x : σ.denote ℝ), u.idx ≠ v.idx →
    Var.castTo? u v x = none
  | _, _, _, .here, .here, _, h => absurd rfl h
  | _, _, _, .here, .there _, _, _ => rfl
  | _, _, _, .there _, .here, _, _ => rfl
  | _, _, _, .there u, .there v, x, h => castTo?_ne u v x fun e => h (congrArg Nat.succ e)

end Var

theorem Bufs.get_append_inl : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ) (a : Bufs ℝ Γ) (b : Bufs ℝ Δ),
    Bufs.get (Var.inl v) (Bufs.append a b) = Bufs.get v a
  | _ :: _, _, _, .here, _, _ => rfl
  | _ :: _, _, _, .there v, a, b => Bufs.get_append_inl v a.2 b

theorem Bufs.get_append_inr : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (a : Bufs ℝ Γ) (b : Bufs ℝ Δ),
    Bufs.get (Var.inr Γ v) (Bufs.append a b) = Bufs.get v b
  | [], _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, a, b => Bufs.get_append_inr Γ v a.2 b

namespace VMap

variable {Γ Γ' Δ Δ' : List Ty} {m₁ : VMap Γ Γ'} {m₂ : VMap Δ Δ'}

theorem append_prim_inl {τ : Ty} (u : Var Γ τ) : (m₁.append m₂).prim (Var.inl u) = Var.inl (m₁.prim u) := by
  simp only [VMap.append, Var.split_inl_eq]

theorem append_prim_inr {τ : Ty} (u : Var Δ τ) : (m₁.append m₂).prim (Var.inr Γ u) = Var.inr Γ' (m₂.prim u) := by
  simp only [VMap.append, Var.split_inr_eq]

theorem append_tan_inl {τ : Ty} (u : Var Γ τ) : (m₁.append m₂).tan (Var.inl u) = (m₁.tan u).map Var.inl := by
  simp only [VMap.append, Var.split_inl_eq]

theorem append_tan_inr {τ : Ty} (u : Var Δ τ) :
    (m₁.append m₂).tan (Var.inr Γ u) = (m₂.tan u).map (Var.inr Γ') := by
  simp only [VMap.append, Var.split_inr_eq]

theorem tanBuf_append_inl (A' : Bufs ℝ Γ') (B' : Bufs ℝ Δ') {τ : Ty} (u : Var Γ τ) (j : Nat) :
    (m₁.append m₂).tanBuf (Bufs.append A' B') (Var.inl u) j = m₁.tanBuf A' u j := by
  unfold tanBuf
  rw [append_tan_inl]
  cases m₁.tan u <;> simp only [Option.map_some, Option.map_none, Bufs.get_append_inl]

theorem tanBuf_append_inr (A' : Bufs ℝ Γ') (B' : Bufs ℝ Δ') {τ : Ty} (u : Var Δ τ) (j : Nat) :
    (m₁.append m₂).tanBuf (Bufs.append A' B') (Var.inr Γ u) j = m₂.tanBuf B' u j := by
  unfold tanBuf
  rw [append_tan_inr]
  cases m₂.tan u <;> simp only [Option.map_some, Option.map_none, Bufs.get_append_inr]

/-- The shared arrays before the buffers. -/
theorem BufsRel.append {A : P → Bufs ℝ Γ} {A' : Bufs ℝ Γ'} {B : P → Bufs ℝ Δ} {B' : Bufs ℝ Δ'}
    (h₁ : m₁.BufsRel p₀ dp A A') (h₂ : m₂.BufsRel p₀ dp B B') :
    (m₁.append m₂).BufsRel p₀ dp (fun p => Bufs.append (A p) (B p)) (Bufs.append A' B') where
  size b := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simpa only [append_prim_inl, Bufs.get_append_inl] using h₁.size u
    · simpa only [append_prim_inr, Bufs.get_append_inr] using h₂.size u
  dims b := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simpa only [append_prim_inl, Bufs.get_append_inl] using h₁.dims u
    · simpa only [append_prim_inr, Bufs.get_append_inr] using h₂.dims u
  prim b j := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simpa only [append_prim_inl, Bufs.get_append_inl] using h₁.prim u j
    · simpa only [append_prim_inr, Bufs.get_append_inr] using h₂.prim u j
  tsize b db hb := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [append_tan_inl] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa only [append_prim_inl, Bufs.get_append_inl] using h₁.tsize u du hdu
    · rw [append_tan_inr] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa only [append_prim_inr, Bufs.get_append_inr] using h₂.tsize u du hdu
  tan b j := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simpa only [append_prim_inl, Bufs.get_append_inl, tanBuf_append_inl] using h₁.tan u j
    · simpa only [append_prim_inr, Bufs.get_append_inr, tanBuf_append_inr] using h₂.tan u j

variable {m : VMap Γ Γ'} {ρ : P → Env ℝ Γ} {ρ' : Env ℝ Γ'}

/-- Under a binder without a tangent, of a value that does not depend on the point. -/
theorem Rel.keep_const (h : m.Rel p₀ dp ρ ρ') {τ : Ty} (x : τ.denote ℝ) :
    (m.keep τ).Rel p₀ dp (fun p => (x, ρ p)) (x, ρ') where
  prim v := by
    cases v with
    | here => rfl
    | there v => exact h.prim v
  tan v := by
    cases v with
    | here => exact TyRel.const x
    | there v =>
      have := h.tan v
      unfold tanVal at this ⊢
      simp only [VMap.keep]
      cases ht : m.tan v with
      | some dv => rw [ht] at this; exact this
      | none => rw [ht] at this; exact this

/-- A prefix of values that do not depend on the point (the loop counters before the parameters). -/
theorem Rel.pre (h : m.Rel p₀ dp ρ ρ') : ∀ (Δ : List Ty) (δ : Env ℝ Δ),
    (VMap.pre Δ m).Rel p₀ dp (fun p => Env.append δ (ρ p)) (Env.append δ ρ')
  | [], _ => h
  | _ :: Δ, δ => (Rel.pre h Δ δ.2).keep_const δ.1

end VMap

/-! ### The shared arrays after the stores of a step -/

section Shared

variable {S S' : Sig} {shared shared' : List Ty} {shm : VMap shared shared'} {mo : VMap S.outs S'.outs}

theorem Write.at?_eq {τ σ : Ty} (v : Var shared τ) (p : Nat) (t : Var (shared ++ S.outs) σ) (i : Int)
    (y : σ.denote ℝ) :
    Write.at? (S := S) v p { target := t, idx := i, val := y } =
      match Var.split shared t with
      | .inl u => if i = (p : Int) then Var.castTo? u v y else none
      | .inr _ => none := by
  simp only [Write.at?]
  cases Var.split shared t <;> simp only

theorem Write.valueAt_cons {τ : Ty} (v : Var shared τ) (p : Nat) (old : τ.denote ℝ)
    (w : Write ℝ (shared ++ S.outs)) (ws : List (Write ℝ (shared ++ S.outs))) :
    Write.valueAt v p old (w :: ws) = Write.valueAt v p ((Write.at? v p w).getD old) ws := rfl

/-- The tangent that a shared array holds: of its tangent array, or zero. -/
def tanAt (shm : VMap shared shared') {τ : Ty} (v : Var shared τ) (p : Nat) (dold : τ.denote ℝ)
    (ws' : List (Write ℝ (shared' ++ S'.outs))) : τ.denote ℝ :=
  match shm.tan v with
  | some dv => Write.valueAt dv p dold ws'
  | none => τ.zero

/-- `tanAt` as a tangent, whatever it is for a type without a derivative. -/
theorem TyRel.tanAt (hsh : shm.Wf) {τ : Ty} (v : Var shared τ) (p : Nat) {f : P → τ.denote ℝ}
    {dold : τ.denote ℝ} {ws' : List (Write ℝ (shared' ++ S'.outs))}
    (h : ∀ dv, shm.tan v = some dv → TyRel p₀ dp τ f (Write.valueAt dv p dold ws'))
    (hc : shm.tan v = none → ∀ᶠ q in 𝓝 p₀, f q = f p₀) :
    TyRel p₀ dp τ f (tanAt shm v p dold ws') := by
  unfold KernelLang.tanAt
  cases hv : shm.tan v with
  | some dv => exact h dv hv
  | none => exact TyRel.of_eventually_const' (hsh.full v hv) (hc hv)

/-- **What a shared array holds after the stores of a step.** Along a family of lists of stores that the stores
of the derivative program follow: the position `p` of the array `v` of the derivative program holds the value of
the family at the point, and the position `p` of its tangent array holds the tangent. -/
theorem WritesRel.valueAt (hsh : shm.Wf) {ws : P → List (Write ℝ (shared ++ S.outs))}
    {ws' : List (Write ℝ (shared' ++ S'.outs))} (h : WritesRel p₀ dp (shm.append mo) ws ws') {τ : Ty}
    (v : Var shared τ) (p : Nat) :
    ∀ (old : P → τ.denote ℝ) (dold : τ.denote ℝ), TyRel p₀ dp τ old dold →
      Write.valueAt (shm.prim v) p (old p₀) ws' = Write.valueAt v p (old p₀) (ws p₀) ∧
      (∀ dv, shm.tan v = some dv →
        TyRel p₀ dp τ (fun q => Write.valueAt v p (old q) (ws q)) (Write.valueAt dv p dold ws')) ∧
      (shm.tan v = none → ∀ᶠ q in 𝓝 p₀, Write.valueAt v p (old q) (ws q) = Write.valueAt v p (old p₀) (ws p₀)) := by
  induction h with
  | nil hnil =>
    intro old dold ho
    have e0 := hnil.self_of_nhds
    refine ⟨by rw [e0]; rfl, fun dv _ => ?_, fun hv => ?_⟩
    · exact TyRel.congr (g := old) (hnil.mono fun q hq => by simp only [hq]; rfl) ho
    · have := TyRel.eventually_const (hsh.full v hv) ho
      filter_upwards [hnil, this] with q hq hoq
      rw [hq, e0]; exact hoq
  | @consT σ b db hb i x dx ws rest rest' hcons hx hr ih =>
    intro old dold ho
    have e0 := hcons.self_of_nhds
    -- a store that does not go to the position: all three lists skip it
    have miss : (∀ y : σ.denote ℝ, Write.at? (S := S) v p { target := b, idx := i, val := y } = none) →
        (∀ y : σ.denote ℝ, Write.at? (S := S') (shm.prim v) p { target := (shm.append mo).prim b, idx := i, val := y } = none) →
        (∀ y : σ.denote ℝ, Write.at? (S := S') (shm.prim v) p { target := db, idx := i, val := y } = none) →
        (∀ dv, shm.tan v = some dv → ∀ y : σ.denote ℝ,
          Write.at? (S := S') dv p { target := (shm.append mo).prim b, idx := i, val := y } = none ∧
          Write.at? (S := S') dv p { target := db, idx := i, val := y } = none) →
        (Write.valueAt (shm.prim v) p (old p₀)
            ({ target := (shm.append mo).prim b, idx := i, val := x p₀ } :: { target := db, idx := i, val := dx } ::
              rest') = Write.valueAt v p (old p₀) (ws p₀) ∧
          (∀ dv, shm.tan v = some dv →
            TyRel p₀ dp τ (fun q => Write.valueAt v p (old q) (ws q))
              (Write.valueAt dv p dold
                ({ target := (shm.append mo).prim b, idx := i, val := x p₀ } ::
                  { target := db, idx := i, val := dx } :: rest'))) ∧
          (shm.tan v = none →
            ∀ᶠ q in 𝓝 p₀, Write.valueAt v p (old q) (ws q) = Write.valueAt v p (old p₀) (ws p₀))) := fun h1 h2 h3 h4 => by
      obtain ⟨ih1, ih2, ih3⟩ := ih old dold ho
      refine ⟨?_, fun dv hv => ?_, fun hv => ?_⟩
      · rw [e0]
        simp only [Write.valueAt_cons, h1, h2, h3, Option.getD_none]
        exact ih1
      · refine TyRel.congr (g := fun q => Write.valueAt v p (old q) (rest q)) (hcons.mono fun q hq => by
          simp only [hq, Write.valueAt_cons, h1, Option.getD_none]) ?_
        simp only [Write.valueAt_cons, (h4 dv hv _).1, (h4 dv hv _).2, Option.getD_none]
        exact ih2 dv hv
      · filter_upwards [hcons, ih3 hv] with q hq hr
        rw [hq, e0]
        simp only [Write.valueAt_cons, h1, Option.getD_none]
        exact hr
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_tan_inl] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      by_cases hip : i = (p : Int)
      · by_cases huv : u.idx = v.idx
        · -- the store goes to the position: the value and its tangent
          obtain ⟨rfl, rfl⟩ := Var.eq_of_idx u v huv
          obtain ⟨ih1, ih2, ih3⟩ := ih x dx hx
          have a1 : ∀ y : σ.denote ℝ, Write.at? (S := S) u p { target := Var.inl u, idx := i, val := y } = some y := fun y => by
            simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          have a2 : ∀ y : σ.denote ℝ, Write.at? (S := S') (shm.prim u) p
              { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = some y := fun y => by
            simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          have a3 : ∀ y : σ.denote ℝ, Write.at? (S := S') (shm.prim u) p { target := Var.inl du, idx := i, val := y } = none :=
            fun y => by
              simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true,
                Var.castTo?_ne _ _ _ (hsh.tan_ne_prim u du u hdu)]
          have a4 : ∀ y : σ.denote ℝ, Write.at? (S := S') du p
              { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = none := fun y => by
            simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (hsh.tan_ne_prim u du u hdu).symm]
          have a5 : ∀ y : σ.denote ℝ, Write.at? (S := S') du p { target := Var.inl du, idx := i, val := y } = some y :=
            fun y => by simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          refine ⟨?_, fun dv hv => ?_, fun hv => ?_⟩
          · rw [e0]
            simp only [Write.valueAt_cons, a1, a2, a3, Option.getD_some, Option.getD_none]
            exact ih1
          · obtain rfl : du = dv := Option.some.inj (hdu.symm.trans hv)
            refine TyRel.congr (g := fun q => Write.valueAt u p (x q) (rest q)) (hcons.mono fun q hq => by
              simp only [hq, Write.valueAt_cons, a1, Option.getD_some]) ?_
            simp only [Write.valueAt_cons, a4, a5, Option.getD_some, Option.getD_none]
            exact ih2 du hv
          · exact absurd (hdu.symm.trans hv) (by simp)
        · refine miss (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun dv hv y => ⟨?_, ?_⟩)
          · simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_ne _ _ _ huv]
          · simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (fun e => huv (hsh.prim_inj u v e))]
          · simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (hsh.tan_ne_prim u du v hdu)]
          · simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (hsh.tan_ne_prim v dv u hv).symm]
          · simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (fun e => huv (hsh.tan_inj u du v dv hdu hv e))]
      · refine miss (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun dv hv y => ⟨?_, ?_⟩) <;>
          simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_false]
    · rw [VMap.append_tan_inr] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      refine miss (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun dv hv y => ⟨?_, ?_⟩) <;>
        simp only [VMap.append_prim_inr, Write.at?_eq, Var.split_inr_eq]
  | @consN σ b hb i x dx ws rest rest' hcons hx hr ih =>
    intro old dold ho
    have e0 := hcons.self_of_nhds
    have miss : (∀ y : σ.denote ℝ, Write.at? (S := S) v p { target := b, idx := i, val := y } = none) →
        (∀ y : σ.denote ℝ, Write.at? (S := S') (shm.prim v) p { target := (shm.append mo).prim b, idx := i, val := y } = none) →
        (∀ dv, shm.tan v = some dv → ∀ y : σ.denote ℝ,
          Write.at? (S := S') dv p { target := (shm.append mo).prim b, idx := i, val := y } = none) →
        (Write.valueAt (shm.prim v) p (old p₀)
            ({ target := (shm.append mo).prim b, idx := i, val := x p₀ } :: rest') =
              Write.valueAt v p (old p₀) (ws p₀) ∧
          (∀ dv, shm.tan v = some dv →
            TyRel p₀ dp τ (fun q => Write.valueAt v p (old q) (ws q))
              (Write.valueAt dv p dold ({ target := (shm.append mo).prim b, idx := i, val := x p₀ } :: rest'))) ∧
          (shm.tan v = none →
            ∀ᶠ q in 𝓝 p₀, Write.valueAt v p (old q) (ws q) = Write.valueAt v p (old p₀) (ws p₀))) := fun h1 h2 h4 => by
      obtain ⟨ih1, ih2, ih3⟩ := ih old dold ho
      refine ⟨?_, fun dv hv => ?_, fun hv => ?_⟩
      · rw [e0]
        simp only [Write.valueAt_cons, h1, h2, Option.getD_none]
        exact ih1
      · refine TyRel.congr (g := fun q => Write.valueAt v p (old q) (rest q)) (hcons.mono fun q hq => by
          simp only [hq, Write.valueAt_cons, h1, Option.getD_none]) ?_
        simp only [Write.valueAt_cons, h4 dv hv, Option.getD_none]
        exact ih2 dv hv
      · filter_upwards [hcons, ih3 hv] with q hq hr
        rw [hq, e0]
        simp only [Write.valueAt_cons, h1, Option.getD_none]
        exact hr
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_tan_inl] at hb
      have hdu : shm.tan u = none := by simpa using hb
      by_cases hip : i = (p : Int)
      · by_cases huv : u.idx = v.idx
        · obtain ⟨rfl, rfl⟩ := Var.eq_of_idx u v huv
          obtain ⟨ih1, ih2, ih3⟩ := ih x dx hx
          have a1 : ∀ y : σ.denote ℝ, Write.at? (S := S) u p { target := Var.inl u, idx := i, val := y } = some y := fun y => by
            simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          have a2 : ∀ y : σ.denote ℝ, Write.at? (S := S') (shm.prim u) p
              { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = some y := fun y => by
            simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          refine ⟨?_, fun dv hv => ?_, fun hv => ?_⟩
          · rw [e0]
            simp only [Write.valueAt_cons, a1, a2, Option.getD_some]
            exact ih1
          · exact absurd (hdu.symm.trans hv) (by simp)
          · have hxc := TyRel.eventually_const (hsh.full u hdu) hx
            filter_upwards [hcons, ih3 hv, hxc] with q hq hr hxq
            rw [hq, e0]
            simp only [Write.valueAt_cons, a1, Option.getD_some]
            exact hr
        · refine miss (fun y => ?_) (fun y => ?_) (fun dv hv y => ?_)
          · simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_ne _ _ _ huv]
          · simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (fun e => huv (hsh.prim_inj u v e))]
          · simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (hsh.tan_ne_prim v dv u hv).symm]
      · refine miss (fun y => ?_) (fun y => ?_) (fun dv hv y => ?_) <;>
          simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_false]
    · refine miss (fun y => ?_) (fun y => ?_) (fun dv hv y => ?_) <;>
        simp only [VMap.append_prim_inr, Write.at?_eq, Var.split_inr_eq]

end Shared

end KernelLang
