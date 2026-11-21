import NumLeanADKernel.Fwd.SelectOut

/-!
# The derivative program is independent when the program is

A launch demands that the stores of a step to shared arrays go to different locations, and that the stores to
the output go to different locations (`WKernel.Independent`). The derivative program stores, for every store of
the program, the same value at the same index and its tangent at that index of the tangent array or output. So:

* `WritesRel.sharedKeysAll`: the destinations in shared arrays of the stores of the derivative program, from the
  ones of the program (`dualKeys`);
* `WritesRel.sharedKeys_nodup`: they are different when those of the program are;
* `WStmt.Lemmas.fwd_raceFree`: the derivative of a race-free program is race-free;
* `WritesRel.outIdx`: the indices of the stores to a tangent output are those of the stores to the output.

As the theorem of forward mode, these are along a family of runs that the derivative program follows, at a point
where the program is smooth.
-/

open Filter Topology

namespace KernelLang

open NumLean NumLean.Tensor

attribute [local instance] nnfOfOps

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace R P] {p₀ dp : P}
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {S S' : Sig} {shared shared' : List Ty}

/-! ### The destinations in shared arrays -/

/-- The stores of a list that go to shared arrays: the array and the index. -/
def Write.sharedVars (ws : List (Write R (shared ++ S.outs))) : List ((τ : Ty) × Var shared τ × Int) :=
  ws.filterMap fun w =>
    match Var.split shared w.target with
    | .inl v => some ⟨_, v, w.idx⟩
    | .inr _ => none

/-- The destination as the position of the array and the index. -/
def sharedKey (e : (τ : Ty) × Var shared τ × Int) : Nat × Int := (e.2.1.idx, e.2.2)

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem Write.Lemmas.sharedKeysAll_eq_map (ws : List (Write R (shared ++ S.outs))) :
    Write.sharedKeysAll (S := S) ws = (Write.sharedVars (S := S) ws).map sharedKey := by
  unfold Write.sharedKeysAll Write.sharedVars
  rw [List.map_filterMap]
  congr 1
  funext w
  cases Var.split shared w.target <;> rfl

/-- The destinations of the store of the derivative program and of the store of the tangent, for a store of the
program to a shared array. -/
def dualKeys (shm : VMap shared shared') (e : (τ : Ty) × Var shared τ × Int) : List (Nat × Int) :=
  ((shm.prim e.2.1).idx, e.2.2) ::
    match shm.tan e.2.1 with
    | some du => [(du.idx, e.2.2)]
    | none => []

variable {shm : VMap shared shared'} {mo : VMap S.outs S'.outs}

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem Write.Lemmas.sharedKeysAll_cons_inl {σ : Ty} (u : Var shared σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.sharedKeysAll (S := S) ({ target := Var.inl u, idx := i, val := y } :: l) =
      (u.idx, i) :: Write.sharedKeysAll (S := S) l := by
  simp only [Write.sharedKeysAll, List.filterMap_cons, Var.split_inl_eq]

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem Write.Lemmas.sharedKeysAll_cons_inr {σ : Ty} (u : Var S.outs σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.sharedKeysAll (S := S) ({ target := Var.inr shared u, idx := i, val := y } :: l) =
      Write.sharedKeysAll (S := S) l := by
  simp only [Write.sharedKeysAll, List.filterMap_cons, Var.split_inr_eq]

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem Write.Lemmas.sharedVars_cons_inl {σ : Ty} (u : Var shared σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.sharedVars (S := S) ({ target := Var.inl u, idx := i, val := y } :: l) =
      ⟨σ, u, i⟩ :: Write.sharedVars (S := S) l := by
  simp only [Write.sharedVars, List.filterMap_cons, Var.split_inl_eq]

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem Write.Lemmas.sharedVars_cons_inr {σ : Ty} (u : Var S.outs σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.sharedVars (S := S) ({ target := Var.inr shared u, idx := i, val := y } :: l) =
      Write.sharedVars (S := S) l := by
  simp only [Write.sharedVars, List.filterMap_cons, Var.split_inr_eq]

/-- **The destinations in shared arrays of the stores of the derivative program**: for every store of the
program to a shared array, that array and its tangent array at the same index. -/
theorem WritesRel.sharedKeysAll {ws : P → List (Write R (shared ++ S.outs))}
    {ws' : List (Write R (shared' ++ S'.outs))} (h : WritesRel p₀ dp (shm.append mo) ws ws') :
    Write.sharedKeysAll (S := S') ws' = (Write.sharedVars (S := S) (ws p₀)).flatMap (dualKeys shm) := by
  induction h with
  | nil hnil => rw [hnil.self_of_nhds]; rfl
  | consT b db hb i x dx hcons hx hr ih =>
    rw [hcons.self_of_nhds]
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_tan_inl] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [VMap.append_prim_inl, Write.Lemmas.sharedKeysAll_cons_inl, Write.Lemmas.sharedKeysAll_cons_inl,
        Write.Lemmas.sharedVars_cons_inl, List.flatMap_cons, ih]
      simp only [dualKeys, hdu, List.cons_append, List.nil_append]
    · rw [VMap.append_tan_inr] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [VMap.append_prim_inr, Write.Lemmas.sharedKeysAll_cons_inr, Write.Lemmas.sharedKeysAll_cons_inr,
        Write.Lemmas.sharedVars_cons_inr, ih]
  | consN b hb i x dx hcons hx hr ih =>
    rw [hcons.self_of_nhds]
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_tan_inl] at hb
      have hdu : shm.tan u = none := by simpa using hb
      rw [VMap.append_prim_inl, Write.Lemmas.sharedKeysAll_cons_inl, Write.Lemmas.sharedVars_cons_inl,
        List.flatMap_cons, ih]
      simp only [dualKeys, hdu, List.cons_append, List.nil_append]
    · rw [VMap.append_prim_inr, Write.Lemmas.sharedKeysAll_cons_inr, Write.Lemmas.sharedVars_cons_inr, ih]

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem Bufs.sizeAt_idx : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (sh : Bufs R Γ),
    Bufs.sizeAt sh v.idx = (Bufs.get v sh).size
  | _, _, .here, _ => rfl
  | _, _, .there v, sh => Bufs.sizeAt_idx v sh.2

/-- A destination of the derivative program: of the store itself or of the store of the tangent. -/
theorem Lemmas.mem_dualKeys {e : (τ : Ty) × Var shared τ × Int} {k : Nat × Int} (hk : k ∈ dualKeys shm e) :
    k = ((shm.prim e.2.1).idx, e.2.2) ∨ ∃ du, shm.tan e.2.1 = some du ∧ k = (du.idx, e.2.2) := by
  unfold dualKeys at hk
  rcases List.mem_cons.mp hk with h | h
  · exact .inl h
  · cases ht : shm.tan e.2.1 with
    | none => rw [ht] at h; cases h
    | some du =>
      rw [ht] at h
      exact .inr ⟨du, rfl, List.mem_singleton.mp h⟩

/-- **The stores of a step of the derivative program to shared arrays go to different locations when those of
the program do.** The shared arrays of the derivative program and their tangent arrays have the sizes of the
arrays of the program. -/
theorem WritesRel.sharedKeys_nodup (hsh : shm.Wf) {ws : P → List (Write R (shared ++ S.outs))}
    {ws' : List (Write R (shared' ++ S'.outs))} (h : WritesRel p₀ dp (shm.append mo) ws ws') (sh : Bufs R shared)
    (sh' : Bufs R shared')
    (hsz : ∀ {τ : Ty} (u : Var shared τ), (sh'.get (shm.prim u)).size = (sh.get u).size)
    (htz : ∀ {τ : Ty} (u : Var shared τ) (du : Var shared' τ), shm.tan u = some du → (sh'.get du).size = (sh.get u).size)
    (hn : (Write.sharedKeys (S := S) sh (ws p₀)).Nodup) : (Write.sharedKeys (S := S') sh' ws').Nodup := by
  unfold Write.sharedKeys at hn ⊢
  rw [h.sharedKeysAll]
  rw [Write.Lemmas.sharedKeysAll_eq_map, List.filter_map] at hn
  generalize Write.sharedVars (S := S) (ws p₀) = L at hn ⊢
  -- a destination of the derivative program is inside its array exactly when the store of the program is
  have hin : ∀ e : (τ : Ty) × Var shared τ × Int, ∀ k ∈ dualKeys shm e,
      decide (0 ≤ k.2 ∧ k.2.toNat < Bufs.sizeAt sh' k.1) =
        decide (0 ≤ (sharedKey e).2 ∧ (sharedKey e).2.toNat < Bufs.sizeAt sh (sharedKey e).1) := by
    intro e k hk
    rcases Lemmas.mem_dualKeys hk with rfl | ⟨du, hdu, rfl⟩
    · simp only [sharedKey, Bufs.sizeAt_idx, hsz]
    · simp only [sharedKey, Bufs.sizeAt_idx, htz _ du hdu]
  have e1 : (L.flatMap (dualKeys shm)).filter (fun k => decide (0 ≤ k.2 ∧ k.2.toNat < Bufs.sizeAt sh' k.1)) =
      (L.filter ((fun k => decide (0 ≤ k.2 ∧ k.2.toNat < Bufs.sizeAt sh k.1)) ∘ sharedKey)).flatMap
        (dualKeys shm) := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, List.filter_append, ih (by
        rw [List.filter_cons] at hn
        split at hn
        · exact (List.nodup_cons.mp (by simpa only [List.map_cons] using hn)).2
        · exact hn)]
      by_cases ha : decide (0 ≤ (sharedKey a).2 ∧ (sharedKey a).2.toNat < Bufs.sizeAt sh (sharedKey a).1) = true
      · rw [List.filter_cons_of_pos (by simpa using ha), List.flatMap_cons]
        congr 1
        exact List.filter_eq_self.mpr fun k hk => by rw [hin a k hk]; exact ha
      · rw [List.filter_cons_of_neg (by simpa using ha)]
        have : (dualKeys shm a).filter (fun k => decide (0 ≤ k.2 ∧ k.2.toNat < Bufs.sizeAt sh' k.1)) = [] :=
          List.filter_eq_nil_iff.mpr fun k hk => by rw [hin a k hk]; exact ha
        rw [this, List.nil_append]
  rw [e1]
  generalize L.filter ((fun k => decide (0 ≤ k.2 ∧ k.2.toNat < Bufs.sizeAt sh k.1)) ∘ sharedKey) = M at hn ⊢
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => ?_, ?_⟩
  · unfold dualKeys
    cases ht : shm.tan e.2.1 with
    | none => simp
    | some du =>
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_true, Prod.mk.injEq]
      exact fun e' => absurd e'.symm (hsh.tan_ne_prim e.2.1 du e.2.1 ht)
  · refine (List.pairwise_map.mp hn).imp fun {a b} hab => ?_
    intro k hka hkb
    apply hab
    rcases Lemmas.mem_dualKeys hka with rfl | ⟨du, hdu, rfl⟩ <;>
      rcases Lemmas.mem_dualKeys hkb with e | ⟨dv, hdv, e⟩
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext (hsh.prim_inj _ _ e.1) e.2
    · simp only [Prod.mk.injEq] at e
      exact absurd e.1.symm (hsh.tan_ne_prim b.2.1 dv a.2.1 hdv)
    · simp only [Prod.mk.injEq] at e
      exact absurd e.1 (hsh.tan_ne_prim a.2.1 du b.2.1 hdu)
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext (hsh.tan_inj _ du _ dv hdu hdv e.1) e.2

/-! ### Race-freedom of the derivative program -/

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem Write.Lemmas.sharedKeys_flatMap {ι : Type} (sh : Bufs R shared) (l : List ι)
    (f : ι → List (Write R (shared ++ S.outs))) :
    Write.sharedKeys (S := S) sh (l.flatMap f) = l.flatMap fun i => Write.sharedKeys (S := S) sh (f i) := by
  simp only [Write.sharedKeys, Write.sharedKeysAll, List.filterMap_flatMap, List.filter_flatMap]

variable {σ : SMap S S'} {params : P → Env R S.params} {params' : Env R S'.params}
  {bufs : P → Bufs R S.bufs} {bufs' : Bufs R S'.bufs}

/-- **The derivative of a race-free program is race-free**: in every step the stores of the derivative program
to shared arrays go to different locations. -/
theorem WStmt.Lemmas.fwd_raceFree (hr : ∀ r ∈ σ.rules, r.Correct) (hp : σ.params.Rel p₀ dp params params')
    (hb : σ.bufs.BufsRel p₀ dp bufs bufs') (hsh : shm.Wf) (hfull : shm.Full) (acts : Nat → Bool) (lsize g : Nat)
    {d : Nat} {Γ : List Ty} (w : WStmt S shared d Γ) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ') (_ : m.Wf) (_ : w.Closed σ acts shm m = true) (δ : Env R (counters d))
      (st : P → WState R shared S.outs lsize Γ) (st' : WState R shared' S'.outs lsize Γ'),
      StRel p₀ dp shm σ.outs m st st' →
      w.Smooth σ acts shm lsize (params p₀) (bufs p₀) g m δ (st p₀) →
      w.RaceFree lsize (params p₀) (bufs p₀) g δ (st p₀) →
      (w.fwd σ acts shm m).RaceFree lsize params' bufs' g δ st' := by
  induction w with
  | skip => exact fun _ _ _ _ _ _ _ _ _ => trivial
  | seq a b iha ihb =>
    intro Γ' m hw hcl δ st st' h hs hrf
    simp only [WStmt.Closed, Bool.and_eq_true] at hcl
    exact ⟨iha m hw hcl.1 δ st st' h hs.1 hrf.1,
      ihb m hw hcl.2 δ _ _ (WStmt.fwd_correct hr hp hb hsh hfull acts lsize g a m hw hcl.1 δ st st' h hs.1) hs.2
        hrf.2⟩
  | @step d Γ s =>
    intro Γ' m hw hcov δ st st' h hs hrf
    have hctx := fun lid : Fin lsize => CtxRel.wctx (σ := σ) hp hb h.sh lsize g δ lid.val
    have hst := fun lid : Fin lsize =>
      Stmt.fwd_correct (σ := σ.work shm d) hr (hctx lid) acts s m hw hcov _ _ (h.pv lid) (hs lid)
    have hW := WritesRel.flatMap (List.finRange lsize) _ _ fun lid _ => (hst lid).2
    show ((List.finRange lsize).flatMap fun lid => Write.sharedKeys st'.sh
      ((s.fwd (σ.work shm d) acts m).writes (wctx lsize params' bufs' g δ st'.sh lid.val) st'.pv[lid])).Nodup
    rw [← Write.Lemmas.sharedKeys_flatMap]
    refine hW.sharedKeys_nodup hsh (st p₀).sh st'.sh (fun u => ((h.sh.size u).self_of_nhds).symm)
      (fun u du hdu => (h.sh.tsize u du hdu).trans ((h.sh.size u).self_of_nhds).symm) ?_
    rw [Write.Lemmas.sharedKeys_flatMap]
    exact hrf
  | @letMut d Γ τ e rest ih =>
    intro Γ' m hw hcov δ st st' h hs hrf
    obtain ⟨hse, hsr⟩ := hs
    have hctx := fun lid : Fin lsize => CtxRel.wctx (σ := σ) hp hb h.sh lsize g δ lid.val
    have he := fun lid : Fin lsize => Expr.tan_correct' (σ := σ.work shm d) hr (hctx lid) (h.pv lid) e (hse lid)
    simp only [WStmt.Closed] at hcov
    cases hD : (τ.isDiff && acts Γ.length) with
    | true =>
      rw [hD] at hsr hcov
      have hev : (WStmt.letMut e rest).fwd σ acts shm m =
          .letMut (e.tan (σ.work shm d) m)
            (.letMut (e.prim (σ.work shm d) (m.weaken τ)) (rest.fwd σ acts shm (m.dual τ))) := by
        simp only [WStmt.fwd, hD]
      rw [hev]
      have h2 : StRel p₀ dp shm σ.outs (m.dual τ)
          (fun q => { st q with pv := Vector.ofFn fun lid : Fin lsize =>
            (e.eval (wctx lsize (params q) (bufs q) g δ (st q).sh lid.val) (st q).pv[lid], (st q).pv[lid]) })
          { st' with pv := Vector.ofFn fun lid : Fin lsize =>
            ((e.prim (σ.work shm d) (m.weaken τ)).eval (wctx lsize params' bufs' g δ st'.sh lid.val)
                (Vector.ofFn fun lid : Fin lsize =>
                  ((e.tan (σ.work shm d) m).eval (wctx lsize params' bufs' g δ st'.sh lid.val) st'.pv[lid],
                    st'.pv[lid]))[lid],
              (Vector.ofFn fun lid : Fin lsize =>
                  ((e.tan (σ.work shm d) m).eval (wctx lsize params' bufs' g δ st'.sh lid.val) st'.pv[lid],
                    st'.pv[lid]))[lid]) } :=
        { sh := h.sh
          outs := h.outs
          pv := fun lid => by
            have := (h.pv lid).dual (he lid).1
            have e1 := Expr.prim_eval (hctx lid) (m := m.weaken τ)
              (ρ' := ((e.tan (σ.work shm d) m).eval (wctx lsize params' bufs' g δ st'.sh lid.val) st'.pv[lid.val],
                st'.pv[lid.val]))
              (ρ₀ := (st p₀).pv[lid.val]) (fun w => (h.pv lid).prim w) e
            simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
            rw [e1]
            exact this }
      exact ih (m.dual τ) (hw.dual τ) hcov δ _ _ h2 hsr hrf
    | false =>
      rw [hD] at hsr hcov
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcov
      have hev : (WStmt.letMut e rest).fwd σ acts shm m =
          .letMut (e.prim (σ.work shm d) m) (rest.fwd σ acts shm (m.keep τ)) := by
        simp only [WStmt.fwd, hD]
      rw [hev]
      have hx : ∀ lid : Fin lsize, ∀ᶠ q in 𝓝 p₀,
          e.eval (wctx lsize (params q) (bufs q) g δ (st q).sh lid.val) (st q).pv[lid] =
            e.eval (wctx lsize (params p₀) (bufs p₀) g δ (st p₀).sh lid.val) (st p₀).pv[lid] := fun lid => by
        rcases hcov.1 with h' | h'
        · exact TyRel.eventually_const h' (he lid).1
        · exact (he lid).2 h'
      have h2 : StRel p₀ dp shm σ.outs (m.keep τ)
          (fun q => { st q with pv := Vector.ofFn fun lid : Fin lsize =>
            (e.eval (wctx lsize (params q) (bufs q) g δ (st q).sh lid.val) (st q).pv[lid], (st q).pv[lid]) })
          { st' with pv := Vector.ofFn fun lid : Fin lsize =>
            ((e.prim (σ.work shm d) m).eval (wctx lsize params' bufs' g δ st'.sh lid.val) st'.pv[lid],
              st'.pv[lid]) } :=
        { sh := h.sh
          outs := h.outs
          pv := fun lid => by
            have := (h.pv lid).keep (hx lid)
            have e1 := Expr.prim_eval (hctx lid) (m := m) (ρ' := st'.pv[lid.val]) (ρ₀ := (st p₀).pv[lid.val])
              (fun w => (h.pv lid).prim w) e
            simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
            rw [e1]
            exact this }
      exact ih (m.keep τ) (hw.keep τ) hcov.2 δ _ _ h2 hsr hrf
  | @forRange d Γ lo hi body ih =>
    intro Γ' m hw hcov δ st st' h hs hrf
    obtain ⟨hlo, hhi, hbody⟩ := hs
    have hu := CtxRel.uctx (σ := σ) hp hb lsize g δ
    have key : ∀ n : Nat,
        n ≤ (hi.eval (uctx lsize (params p₀) (bufs p₀) g δ) () - lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ()).toNat →
        StRel p₀ dp shm σ.outs m
          (fun q => forLoop (lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ()) n
            (fun i st => body.eval lsize (params q) (bufs q) g (i, δ) st) (st q))
          (forLoop (lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ()) n
            (fun i st => (body.fwd σ acts shm m).eval lsize params' bufs' g (i, δ) st) st') := by
      intro n
      induction n with
      | zero => intro _; exact h
      | succ n ihn =>
        intro hn
        simp only [Lemmas.forLoop_succ]
        exact WStmt.fwd_correct hr hp hb hsh hfull acts lsize g body m hw hcov (_, δ) _ _ (ihn (by omega))
          (hbody n (by omega))
    intro k hk
    have el : (lo.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) () =
        lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) () := Expr.prim_eval hu (ρ₀ := ()) (fun v => by cases v) lo
    have eh : (hi.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) () =
        hi.eval (uctx lsize (params p₀) (bufs p₀) g δ) () := Expr.prim_eval hu (ρ₀ := ()) (fun v => by cases v) hi
    have hk' : k < (hi.eval (uctx lsize (params p₀) (bufs p₀) g δ) () -
        lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ()).toNat := by
      have : k < ((hi.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) () -
        (lo.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) ()).toNat := hk
      rwa [el, eh] at this
    show (body.fwd σ acts shm m).RaceFree lsize params' bufs' g
      ((lo.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) () + k, δ)
      (forLoop ((lo.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) ()) k
        (fun i st => (body.fwd σ acts shm m).eval lsize params' bufs' g (i, δ) st) st')
    rw [el]
    exact ih m hw hcov (_, δ) _ _ (key k (by omega)) (hbody k hk') (hrf k hk')

/-! ### The stores to a tangent output -/

/-- Independence of a list of stores is about its destinations only. -/
theorem Stores.Lemmas.independent_of_map_fst {α β : Type} {m : Nat} {l : List (Int × α)} {l' : List (Int × β)}
    (h : l'.map Prod.fst = l.map Prod.fst) (hl : Stores.Independent m l) : Stores.Independent m l' := by
  unfold Stores.Independent at hl ⊢
  have e : ∀ {γ : Type} (l : List (Int × γ)),
      (l.filter fun w => decide (Stores.InB m w.1)).map Prod.fst =
        (l.map Prod.fst).filter fun d => decide (Stores.InB m d) := fun l =>
    (List.filter_map (f := Prod.fst) (p := fun d => decide (Stores.InB m d)) (l := l)).symm
  rw [e] at hl ⊢
  rw [h]
  exact hl

/-- **The stores of the derivative program to a tangent output have the destinations of the stores of the
program to the output.** -/
theorem WritesRel.outIdx {O O' : List Ty} {mo : VMap O O'} (hmo : mo.Wf) {ws : P → List (Write R O)}
    {ws' : List (Write R O')} (h : WritesRel p₀ dp mo ws ws') (b : Var O .real) (db : Var O' .real)
    (hdb : mo.tan b = some db) :
    (ws'.filterMap (Write.realAt db.idx)).map Prod.fst = ((ws p₀).filterMap (Write.realAt b.idx)).map Prod.fst := by
  induction h with
  | nil hnil => rw [hnil.self_of_nhds]; rfl
  | @consT σ c dc hc i x dx ws rest rest' hcons hx hr ih =>
    rw [hcons.self_of_nhds]
    by_cases hσ : σ = .real
    · subst hσ
      by_cases hcb : c.idx = b.idx
      · obtain ⟨hty, e⟩ := Var.eq_of_idx c b hcb
        cases hty
        subst e
        obtain rfl : dc = db := Option.some.inj (hc.symm.trans hdb)
        have n1 : ¬(mo.prim c).idx = dc.idx := fun e => hmo.tan_ne_prim c dc c hc e.symm
        simp only [List.filterMap_cons, Write.realAt_real, n1, ite_false, ite_true, List.map_cons]
        rw [ih]
      · have n1 : ¬(mo.prim c).idx = db.idx := fun e => hmo.tan_ne_prim b db c hdb e.symm
        have n2 : ¬dc.idx = db.idx := fun e => hcb (hmo.tan_inj c dc b db hc hdb e)
        simp only [List.filterMap_cons, Write.realAt_real, n1, n2, hcb, ite_false]
        exact ih
    · simp only [List.filterMap_cons, Write.realAt_of_ne _ hσ]
      exact ih
  | @consN σ c hc i x dx ws rest rest' hcons hx hr ih =>
    rw [hcons.self_of_nhds]
    by_cases hσ : σ = .real
    · subst hσ
      by_cases hcb : c.idx = b.idx
      · obtain ⟨hty, e⟩ := Var.eq_of_idx c b hcb
        cases hty
        subst e
        exact absurd (hc.symm.trans hdb) (by simp)
      · have n1 : ¬(mo.prim c).idx = db.idx := fun e => hmo.tan_ne_prim b db c hdb e.symm
        simp only [List.filterMap_cons, Write.realAt_real, n1, hcb, ite_false]
        exact ih
    · simp only [List.filterMap_cons, Write.realAt_of_ne _ hσ]
      exact ih

/-! ### The launch of the program of a tangent -/

namespace WKernel.Lemmas

variable (k : WKernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)
  {params : P → Env R k.sig.params} {bufs : P → Bufs R k.sig.bufs}
  {params' : Env R (k.fwd pa ba rules acts).sig.params} {bufs' : Bufs R (k.fwd pa ba rules acts).sig.bufs}

/-- **The launch of the program of a tangent output is independent when the launch of the program is.** Under
the hypotheses of the theorem of forward mode: the derivative program is race-free in its shared arrays, and its
stores to the tangent output `db` go to the locations of the stores of the program to the output `b`. -/
theorem fwd_independent (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    (hp : (VMap.ofMask (maskOf pa) k.sig.params).Rel p₀ dp params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel p₀ dp bufs bufs') (gdims : List Nat)
    (hs : k.Smooth (params p₀) (bufs p₀) gdims pa ba rules acts) (b : Var k.sig.outs .real)
    (db : Var (k.fwd pa ba rules acts).sig.outs .real) (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db)
    (m : Nat)
    (hrf : ∀ g, g < axesSize gdims →
      k.body.RaceFree (S := k.asig) k.lsize (k.gparams (params p₀) gdims g) (bufs p₀) g () k.initState)
    (ho : Stores.Independent m (k.outStores (params p₀) (bufs p₀) gdims b.idx)) :
    ((k.fwd pa ba rules acts).selectOut db).Independent params' bufs' gdims m := by
  refine independent_selectOut (k.fwd pa ba rules acts) db params' bufs' gdims m (fun g hg => ?_) ?_
  · have hinit : StRel p₀ dp (VMap.ofMask allActive k.shared) (VMap.ofMask allActive k.sig.outs)
        (VMap.id : VMap (counters k.laxes.length) (counters k.laxes.length))
        (fun _ : P => (k.initState : WState R k.shared k.sig.outs k.lsize _))
        ((k.fwd pa ba rules acts).initState :
          WState R (k.fwd pa ba rules acts).shared (k.fwd pa ba rules acts).sig.outs k.lsize _) :=
      { sh := VMap.BufsRel.zerosN k.shared k.ssize
        pv := fun _ => VMap.Rel.id_const _
        outs := .nil (.of_forall fun _ => rfl) }
    exact WStmt.Lemmas.fwd_raceFree (S := k.asig) (σ := k.amap pa ba rules)
      (params := fun q => k.gparams (params q) gdims g) (bufs := bufs)
      (params' := (k.fwd pa ba rules acts).gparams params' gdims g) (bufs' := bufs')
      hr (hp.pre (counters k.laxes.length) (axisEnv k.laxes.length gdims g)) hb
      (VMap.Wf.ofMask_allActive k.shared) (VMap.Full.ofMask_allActive k.shared) acts k.lsize g k.body VMap.id
      (VMap.Wf.id_counters _) hcl () (fun _ => k.initState) _ hinit (hs g hg) (hrf g hg)
  · exact Stores.Lemmas.independent_of_map_fst
      ((fwd_stores k pa ba rules acts hr hcl hp hb gdims hs).outIdx (VMap.Wf.ofMask_allActive _) b db hdb) ho

end WKernel.Lemmas

end KernelLang
