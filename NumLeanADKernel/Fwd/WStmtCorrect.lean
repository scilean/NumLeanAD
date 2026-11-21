import NumLeanADKernel.Fwd.Shared

/-!
# The derivative of the synchronised part of a work-group program

`WStmt.fwd_correct`: along a family of runs of a group that the derivative program follows (`StRel`: the shared
arrays, the private variables of every work item, the stores to the outputs), and when the run at the point meets
no point without a derivative (`WStmt.Smooth`), the state after the derivative statements follows the family of
states after the statements. The steps, the barriers and the loops of the group are the same in both programs.
-/

open Filter Topology

namespace KernelLang

open NumLean NumLean.Tensor

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ dp : P}
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
variable {S S' : Sig} {shared shared' : List Ty}

/-! ### The stores to the outputs -/

theorem Write.toOuts_cons_inl {σ : Ty} (u : Var shared σ) (i : Int) (y : σ.denote ℝ)
    (l : List (Write ℝ (shared ++ S.outs))) :
    Write.toOuts (S := S) ({ target := Var.inl u, idx := i, val := y } :: l) = Write.toOuts (S := S) l := by
  simp only [Write.toOuts, List.filterMap_cons, Var.split_inl_eq]

theorem Write.toOuts_cons_inr {σ : Ty} (u : Var S.outs σ) (i : Int) (y : σ.denote ℝ)
    (l : List (Write ℝ (shared ++ S.outs))) :
    Write.toOuts (S := S) ({ target := Var.inr shared u, idx := i, val := y } :: l) =
      { target := u, idx := i, val := y } :: Write.toOuts (S := S) l := by
  simp only [Write.toOuts, List.filterMap_cons, Var.split_inr_eq]

namespace WritesRel

variable {shm : VMap shared shared'} {mo : VMap S.outs S'.outs}

/-- The stores to the outputs of the launch, among the stores of a step. -/
theorem toOuts {ws : P → List (Write ℝ (shared ++ S.outs))} {ws' : List (Write ℝ (shared' ++ S'.outs))}
    (h : WritesRel p₀ dp (shm.append mo) ws ws') :
    WritesRel p₀ dp mo (fun q => Write.toOuts (S := S) (ws q)) (Write.toOuts (S := S') ws') := by
  induction h with
  | nil h => exact .nil (h.mono fun q hq => by rw [hq]; rfl)
  | consT b db hb i x dx hcons hx hr ih =>
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_tan_inl] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [VMap.append_prim_inl, Write.toOuts_cons_inl, Write.toOuts_cons_inl]
      exact congr (hcons.mono fun q hq => by simp only [hq, Write.toOuts_cons_inl]) ih
    · rw [VMap.append_tan_inr] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [VMap.append_prim_inr, Write.toOuts_cons_inr, Write.toOuts_cons_inr]
      exact .consT u du hdu i x dx (hcons.mono fun q hq => by simp only [hq, Write.toOuts_cons_inr]) hx ih
  | consN b hb i x dx hcons hx hr ih =>
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_prim_inl, Write.toOuts_cons_inl]
      exact congr (hcons.mono fun q hq => by simp only [hq, Write.toOuts_cons_inl]) ih
    · rw [VMap.append_tan_inr] at hb
      have hdu : mo.tan u = none := by simpa using hb
      rw [VMap.append_prim_inr, Write.toOuts_cons_inr]
      exact .consN u hdu i x dx (hcons.mono fun q hq => by simp only [hq, Write.toOuts_cons_inr]) hx ih

/-- The stores of the elements of a list, one after the other. -/
theorem flatMap {O O' : List Ty} {mo : VMap O O'} {ι : Type} (l : List ι) (f : ι → P → List (Write ℝ O))
    (f' : ι → List (Write ℝ O')) (h : ∀ i ∈ l, WritesRel p₀ dp mo (f i) (f' i)) :
    WritesRel p₀ dp mo (fun q => l.flatMap fun i => f i q) (l.flatMap f') := by
  induction l with
  | nil => exact .nil (.of_forall fun _ => rfl)
  | cons a l ih =>
    simpa only [List.flatMap_cons] using
      (h a List.mem_cons_self).append (ih fun i hi => h i (List.mem_cons_of_mem a hi))

end WritesRel

/-! ### The extents of the shared arrays -/

theorem Bufs.dims_set_write : ∀ {Γ : List Ty} {σ τ : Ty} (u : Var Γ σ) (v : Var Γ τ) (sh : Bufs ℝ Γ) (i : Int)
    (x : σ.denote ℝ), (Bufs.get v (Bufs.set u ((Bufs.get u sh).write i x) sh)).dims = (Bufs.get v sh).dims
  | _, _, _, .here, .here, sh, i, x => by
    show (BufView.write sh.1 i x).dims = sh.1.dims
    unfold BufView.write
    split <;> rfl
  | _, _, _, .here, .there _, _, _, _ => rfl
  | _, _, _, .there _, .here, _, _, _ => rfl
  | _, _, _, .there u, .there v, sh, i, x => Bufs.dims_set_write u v sh.2 i x

theorem Bufs.dims_applyShared {τ : Ty} (v : Var shared τ) :
    ∀ (ws : List (Write ℝ (shared ++ S.outs))) (sh : Bufs ℝ shared),
      (Bufs.get v (Write.applyShared sh ws)).dims = (Bufs.get v sh).dims := by
  intro ws
  induction ws with
  | nil => intro sh; rfl
  | cons w ws ih =>
    intro sh
    cases hs : Var.split shared w.target with
    | inr u =>
      have e1 : Write.applyShared sh (w :: ws) = Write.applyShared sh ws := by simp only [Write.applyShared, hs]
      rw [e1]; exact ih sh
    | inl u =>
      have e1 : Write.applyShared sh (w :: ws)
          = Write.applyShared (Bufs.set u ((Bufs.get u sh).write w.idx w.val) sh) ws := by
        simp only [Write.applyShared, hs]
      rw [e1, ih]
      exact Bufs.dims_set_write u v sh w.idx w.val

theorem Bufs.dims_freeze : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (sh : Bufs ℝ Γ),
    (Bufs.get v sh.freeze).dims = (Bufs.get v sh).dims
  | _, _, .here, _ => rfl
  | _, _, .there v, sh => Bufs.dims_freeze v sh.2

theorem WStmt.Lemmas.dims_sh_step (lsize : Nat) (params : Env ℝ S.params) (bufs : Bufs ℝ S.bufs) (g : Nat)
    {d : Nat} {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env ℝ (counters d))
    (st : WState ℝ shared S.outs lsize Γ) {τ : Ty} (v : Var shared τ) :
    (Bufs.get v ((WStmt.step s).eval lsize params bufs g δ st).sh).dims = (Bufs.get v st.sh).dims := by
  show (Bufs.get v (List.foldl _ st.sh (List.finRange lsize)).freeze).dims = _
  rw [Bufs.dims_freeze, WStmt.Lemmas.foldl_applyShared (fun lid : Fin lsize =>
    (Vector.ofFn fun lid : Fin lsize => s.writes (wctx lsize params bufs g δ st.sh lid.val) st.pv[lid])[lid])]
  exact Bufs.dims_applyShared v _ st.sh

/-! ### The state of a group -/

theorem VMap.TanBufRel.congr {Γ Γ' : List Ty} {m : VMap Γ Γ'} {B' : Bufs ℝ Γ'} {τ : Ty} {b : Var Γ τ} {j : Nat}
    {f g : P → τ.denote ℝ} (he : f =ᶠ[𝓝 p₀] g) (h : m.TanBufRel p₀ dp B' b j g) : m.TanBufRel p₀ dp B' b j f := by
  unfold VMap.TanBufRel at h ⊢
  cases ht : m.tan b with
  | some db => rw [ht] at h; exact TyRel.congr he h
  | none =>
    rw [ht] at h
    filter_upwards [he, h] with p hp1 hp2
    rw [hp1, hp2, he.self_of_nhds]

theorem VMap.BufsRel.congr {Γ Γ' : List Ty} {m : VMap Γ Γ'} {B B₂ : P → Bufs ℝ Γ} {B' : Bufs ℝ Γ'}
    (he : B =ᶠ[𝓝 p₀] B₂) (h : m.BufsRel p₀ dp B₂ B') : m.BufsRel p₀ dp B B' where
  size b := (he.and (h.size b)).mono fun q hq => by rw [hq.1, hq.2]
  dims b := (he.and (h.dims b)).mono fun q hq => by rw [hq.1, hq.2]
  prim b j hj := by rw [h.prim b j hj, he.self_of_nhds]
  tsize := h.tsize
  tan b j hj := VMap.TanBufRel.congr (he.mono fun q hq => by simp only [hq]) (h.tan b j hj)

/-- **The state of a group of the derivative program follows a family of states of the group.** -/
structure StRel {O O' Γ Γ' : List Ty} {lsize : Nat} (p₀ dp : P) (shm : VMap shared shared') (mo : VMap O O')
    (m : VMap Γ Γ') (st : P → WState ℝ shared O lsize Γ) (st' : WState ℝ shared' O' lsize Γ') : Prop where
  sh : shm.BufsRel p₀ dp (fun q => (st q).sh) st'.sh
  pv : ∀ lid : Fin lsize, m.Rel p₀ dp (fun q => (st q).pv[lid]) st'.pv[lid]
  outs : WritesRel p₀ dp mo (fun q => (st q).out) st'.out

theorem StRel.congr {O O' Γ Γ' : List Ty} {lsize : Nat} {shm : VMap shared shared'} {mo : VMap O O'}
    {m : VMap Γ Γ'} {st st₂ : P → WState ℝ shared O lsize Γ} {st' : WState ℝ shared' O' lsize Γ'}
    (he : st =ᶠ[𝓝 p₀] st₂) (h : StRel p₀ dp shm mo m st₂ st') : StRel p₀ dp shm mo m st st' where
  sh := h.sh.congr (he.mono fun q hq => by simp only [hq])
  pv lid := (h.pv lid).congr (he.mono fun q hq => by simp only [hq])
  outs := h.outs.congr (he.mono fun q hq => by simp only [hq])

variable {σ : SMap S S'} {shm : VMap shared shared'} {params : P → Env ℝ S.params} {params' : Env ℝ S'.params}
  {bufs : P → Bufs ℝ S.bufs} {bufs' : Bufs ℝ S'.bufs}

/-- What a work item sees in the derivative program follows what it sees along the family. -/
theorem CtxRel.wctx (hp : σ.params.Rel p₀ dp params params') (hb : σ.bufs.BufsRel p₀ dp bufs bufs')
    {sh : P → Bufs ℝ shared} {sh' : Bufs ℝ shared'} (hs : shm.BufsRel p₀ dp sh sh') (lsize g : Nat) {d : Nat}
    (δ : Env ℝ (counters d)) (lid : Nat) :
    CtxRel p₀ dp (σ.work shm d) (fun q => KernelLang.wctx lsize (params q) (bufs q) g δ (sh q) lid)
      (KernelLang.wctx lsize params' bufs' g δ sh' lid) where
  params := ((hp.pre (counters d) δ).keep_const (τ := .int) (g : Int)).keep_const (τ := .int) (lid : Int)
  bufs := hs.append hb
  gid _ := rfl
  odims _ := rfl

/-- What a uniform expression sees. -/
theorem CtxRel.uctx (hp : σ.params.Rel p₀ dp params params') (hb : σ.bufs.BufsRel p₀ dp bufs bufs')
    (lsize g : Nat) {d : Nat} (δ : Env ℝ (counters d)) :
    CtxRel p₀ dp (σ.uniform d) (fun q => KernelLang.uctx lsize (params q) (bufs q) g δ)
      (KernelLang.uctx lsize params' bufs' g δ) where
  params := (hp.pre (counters d) δ).keep_const (τ := .int) (g : Int)
  bufs := hb
  gid _ := rfl
  odims _ := rfl

/-! ### The theorem -/

set_option linter.getElemSetElemLhs false

theorem WStmt.Lemmas.pv_step (lsize : Nat) (params : Env ℝ S.params) (bufs : Bufs ℝ S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env ℝ (counters d)) (st : WState ℝ shared S.outs lsize Γ)
    (lid : Fin lsize) :
    ((WStmt.step s).eval lsize params bufs g δ st).pv[lid]
      = s.eval (wctx lsize params bufs g δ st.sh lid.val) st.pv[lid] :=
  WStmt.Lemmas.pv_eval_step lsize params bufs g s δ st lid.val lid.isLt

/-- **The map covers the program**: every private variable a step assigns to has a tangent variable, or a type
without a derivative. -/
def WStmt.Covered {d : Nat} {Γ Γ' : List Ty} (m : VMap Γ Γ') (w : WStmt S shared d Γ) : Prop :=
  ∀ {τ : Ty} (v : Var Γ τ), w.assigns v = true → (m.tan v).isSome = true ∨ τ.isDiff = false

theorem WStmt.Covered.letMut {sh : VMap shared shared'} {d : Nat} {Γ Γ' : List Ty} {m : VMap Γ Γ'} {τ : Ty}
    {e : Expr (wsig S shared d) Γ τ} {rest : WStmt S shared d (τ :: Γ)} (h : WStmt.Covered m (.letMut e rest)) :
    (τ.isDiff && (e.active (σ.work sh d) m || rest.assigns .here)) = true → WStmt.Covered (m.dual τ) rest := by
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

theorem WStmt.Covered.letMut_keep {sh : VMap shared shared'} {d : Nat} {Γ Γ' : List Ty} {m : VMap Γ Γ'} {τ : Ty}
    {e : Expr (wsig S shared d) Γ τ} {rest : WStmt S shared d (τ :: Γ)} (h : WStmt.Covered m (.letMut e rest)) :
    (τ.isDiff && (e.active (σ.work sh d) m || rest.assigns .here)) = false → WStmt.Covered (m.keep τ) rest := by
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

/-- **The derivative of the synchronised statements computes their derivative**: the state of the group after
them follows the family of states of the group. -/
theorem WStmt.fwd_correct (hr : ∀ r ∈ σ.rules, r.Correct) (hp : σ.params.Rel p₀ dp params params')
    (hb : σ.bufs.BufsRel p₀ dp bufs bufs') (hsh : shm.Wf) (hfull : shm.Full) (lsize g : Nat) {d : Nat}
    {Γ : List Ty} (w : WStmt S shared d Γ) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ') (_ : m.Wf) (_ : w.Covered m) (δ : Env ℝ (counters d))
      (st : P → WState ℝ shared S.outs lsize Γ) (st' : WState ℝ shared' S'.outs lsize Γ'),
      StRel p₀ dp shm σ.outs m st st' →
      w.Smooth σ shm lsize (params p₀) (bufs p₀) g m δ (st p₀) →
      StRel p₀ dp shm σ.outs m (fun q => w.eval lsize (params q) (bufs q) g δ (st q))
        ((w.fwd σ shm m).eval lsize params' bufs' g δ st') := by
  induction w with
  | skip =>
    intro Γ' m hw _ δ st st' h _
    exact h
  | seq a b iha ihb =>
    intro Γ' m hw hcov δ st st' h hs
    exact ihb m hw (fun v hv => hcov v (by simp only [WStmt.assigns, hv, Bool.or_true])) δ _ _
      (iha m hw (fun v hv => hcov v (by simp only [WStmt.assigns, hv, Bool.true_or])) δ st st' h hs.1) hs.2
  | @step d Γ s =>
    intro Γ' m hw hcov δ st st' h hs
    have hctx := fun lid : Fin lsize => CtxRel.wctx (σ := σ) hp hb h.sh lsize g δ lid.val
    have hst := fun lid : Fin lsize =>
      Stmt.fwd_correct (σ := σ.work shm d) hr (hctx lid) s m hw (fun v hv => hcov v hv) _ _ (h.pv lid) (hs lid)
    have hW := WritesRel.flatMap (List.finRange lsize) _ _ fun lid _ => (hst lid).2
    change StRel p₀ dp shm σ.outs m _
      ((WStmt.step (s.fwd (σ.work shm d) m)).eval lsize params' bufs' g δ st')
    refine { sh := { size := ?_, dims := ?_, prim := ?_, tsize := ?_, tan := ?_ }, pv := ?_, outs := ?_ }
    · intro τ b
      refine (h.sh.size b).mono fun q hq => ?_
      show (Bufs.get b ((WStmt.step s).eval lsize (params q) (bufs q) g δ (st q)).sh).size =
        (Bufs.get (shm.prim b) ((WStmt.step (s.fwd (σ.work shm d) m)).eval lsize params' bufs' g δ st').sh).size
      rw [WStmt.Lemmas.size_sh_eval, WStmt.Lemmas.size_sh_eval]
      exact hq
    · intro τ b
      refine (h.sh.dims b).mono fun q hq => ?_
      show (Bufs.get b ((WStmt.step s).eval lsize (params q) (bufs q) g δ (st q)).sh).dims =
        (Bufs.get (shm.prim b) ((WStmt.step (s.fwd (σ.work shm d) m)).eval lsize params' bufs' g δ st').sh).dims
      rw [WStmt.Lemmas.dims_sh_step, WStmt.Lemmas.dims_sh_step]
      exact hq
    · intro τ b j hj
      have hj' : j < (Bufs.get (shm.prim b) st'.sh).size := by rwa [WStmt.Lemmas.size_sh_eval] at hj
      have hj0 : j < (Bufs.get b (st p₀).sh).size := by rw [(h.sh.size b).self_of_nhds]; exact hj'
      show (Bufs.get (shm.prim b) ((WStmt.step (s.fwd (σ.work shm d) m)).eval lsize params' bufs' g δ st').sh).get j =
        (Bufs.get b ((WStmt.step s).eval lsize (params p₀) (bufs p₀) g δ (st p₀)).sh).get j
      rw [(WStmt.Lemmas.get_sh_step _ _ _ _ (s.fwd (σ.work shm d) m) δ st' (shm.prim b) j hj').2,
        (WStmt.Lemmas.get_sh_step _ _ _ _ s δ (st p₀) b j hj0).2, h.sh.prim b j hj']
      have hold := h.sh.tan b j hj'
      unfold VMap.TanBufRel at hold
      cases htb : shm.tan b with
      | some db =>
        rw [htb] at hold
        exact (hW.valueAt hsh hfull b j (fun q => ((st q).sh.get b).get j) _ hold).1
      | none =>
        rw [htb] at hold
        exact (hW.valueAt hsh hfull b j (fun q => ((st q).sh.get b).get j) (((st p₀).sh.get b).get j)
          (TyRel.of_eventually_const' (hfull b htb) hold)).1
    · intro τ b db hdb
      show (Bufs.get db ((WStmt.step (s.fwd (σ.work shm d) m)).eval lsize params' bufs' g δ st').sh).size =
        (Bufs.get (shm.prim b) ((WStmt.step (s.fwd (σ.work shm d) m)).eval lsize params' bufs' g δ st').sh).size
      rw [WStmt.Lemmas.size_sh_eval, WStmt.Lemmas.size_sh_eval]
      exact h.sh.tsize b db hdb
    · intro τ b j hj
      have hj' : j < (Bufs.get (shm.prim b) st'.sh).size := by rwa [WStmt.Lemmas.size_sh_eval] at hj
      have ev : (fun q => (Bufs.get b ((WStmt.step s).eval lsize (params q) (bufs q) g δ (st q)).sh).get j)
          =ᶠ[𝓝 p₀] fun q => Write.valueAt b j (((st q).sh.get b).get j)
            ((List.finRange lsize).flatMap fun lid =>
              s.writes (wctx lsize (params q) (bufs q) g δ (st q).sh lid.val) (st q).pv[lid]) :=
        (h.sh.size b).mono fun q hq =>
          (WStmt.Lemmas.get_sh_step _ _ _ _ s δ (st q) b j (by rw [hq]; exact hj')).2
      refine VMap.TanBufRel.congr ev ?_
      have hold := h.sh.tan b j hj'
      unfold VMap.TanBufRel at hold ⊢
      cases htb : shm.tan b with
      | some db =>
        rw [htb] at hold
        simp only
        have hjd : j < (Bufs.get db st'.sh).size := by rw [h.sh.tsize b db htb]; exact hj'
        rw [(WStmt.Lemmas.get_sh_step _ _ _ _ (s.fwd (σ.work shm d) m) δ st' db j hjd).2]
        exact (hW.valueAt hsh hfull b j (fun q => ((st q).sh.get b).get j) _ hold).2.1 db htb
      | none =>
        rw [htb] at hold
        exact (hW.valueAt hsh hfull b j (fun q => ((st q).sh.get b).get j) (((st p₀).sh.get b).get j)
          (TyRel.of_eventually_const' (hfull b htb) hold)).2.2 htb
    · intro lid
      simp only [WStmt.Lemmas.pv_step]
      exact (hst lid).1
    · simp only [WStmt.Lemmas.out_eval_step]
      exact h.outs.append (WritesRel.flatMap _ _ _ fun lid _ => (hst lid).2.toOuts)
  | @letMut d Γ τ e rest ih =>
    intro Γ' m hw hcov δ st st' h hs
    obtain ⟨hse, hsr⟩ := hs
    have hctx := fun lid : Fin lsize => CtxRel.wctx (σ := σ) hp hb h.sh lsize g δ lid.val
    have he := fun lid : Fin lsize => Expr.tan_correct' (σ := σ.work shm d) hr (hctx lid) (h.pv lid) e (hse lid)
    cases hD : (τ.isDiff && (e.active (σ.work shm d) m || rest.assigns .here)) with
    | true =>
      rw [hD] at hsr
      have hev : (WStmt.letMut e rest).fwd σ shm m =
          .letMut (e.tan (σ.work shm d) m)
            (.letMut (e.prim (σ.work shm d) (m.weaken τ)) (rest.fwd σ shm (m.dual τ))) := by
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
      have h3 := ih (m.dual τ) (hw.dual τ) (WStmt.Covered.letMut (σ := σ) (sh := shm) hcov hD) δ _ _ h2 hsr
      refine { sh := h3.sh, pv := fun lid => ?_, outs := h3.outs }
      have := (h3.pv lid).tail_dual
      simpa only [WStmt.Lemmas.eval_letMut, Fin.getElem_fin, Vector.getElem_map] using this
    | false =>
      rw [hD] at hsr
      have hev : (WStmt.letMut e rest).fwd σ shm m =
          .letMut (e.prim (σ.work shm d) m) (rest.fwd σ shm (m.keep τ)) := by
        simp only [WStmt.fwd, hD]
      rw [hev]
      have hx : ∀ lid : Fin lsize, ∀ᶠ q in 𝓝 p₀,
          e.eval (wctx lsize (params q) (bufs q) g δ (st q).sh lid.val) (st q).pv[lid] =
            e.eval (wctx lsize (params p₀) (bufs p₀) g δ (st p₀).sh lid.val) (st p₀).pv[lid] := fun lid => by
        rcases Bool.and_eq_false_iff.mp hD with h' | h'
        · exact TyRel.eventually_const h' (he lid).1
        · exact (he lid).2 (Bool.or_eq_false_iff.mp h').1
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
      have h3 := ih (m.keep τ) (hw.keep τ) (WStmt.Covered.letMut_keep (σ := σ) (sh := shm) hcov hD) δ _ _ h2 hsr
      refine { sh := h3.sh, pv := fun lid => ?_, outs := h3.outs }
      have := (h3.pv lid).tail_keep
      simpa only [WStmt.Lemmas.eval_letMut, Fin.getElem_fin, Vector.getElem_map] using this
  | @forRange d Γ lo hi body ih =>
    intro Γ' m hw hcov δ st st' h hs
    obtain ⟨hlo, hhi, hbody⟩ := hs
    have hu := CtxRel.uctx (σ := σ) hp hb lsize g δ
    have hre : (VMap.id : VMap [] []).Rel p₀ dp (fun _ : P => ()) () := 
      { prim := fun v => by cases v
        tan := fun v => by cases v }
    have hl := TyRel.eventually_const rfl (Expr.tan_correct (σ := σ.uniform d) hr hu hre lo hlo)
    have hh := TyRel.eventually_const rfl (Expr.tan_correct (σ := σ.uniform d) hr hu hre hi hhi)
    have key : ∀ n : Nat,
        n ≤ (hi.eval (uctx lsize (params p₀) (bufs p₀) g δ) () - lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ()).toNat →
        StRel p₀ dp shm σ.outs m
          (fun q => forLoop (lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ()) n
            (fun i st => body.eval lsize (params q) (bufs q) g (i, δ) st) (st q))
          (forLoop (lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ()) n
            (fun i st => (body.fwd σ shm m).eval lsize params' bufs' g (i, δ) st) st') := by
      intro n
      induction n with
      | zero => intro _; exact h
      | succ n ihn =>
        intro hn
        simp only [Lemmas.forLoop_succ]
        exact ih m hw (fun v hv => hcov v hv) (_, δ) _ _ (ihn (by omega)) (hbody n (by omega))
    have hev : ((WStmt.forRange lo hi body).fwd σ shm m).eval lsize params' bufs' g δ st' =
        forLoop (lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ())
          (hi.eval (uctx lsize (params p₀) (bufs p₀) g δ) () - lo.eval (uctx lsize (params p₀) (bufs p₀) g δ) ()).toNat
          (fun i st => (body.fwd σ shm m).eval lsize params' bufs' g (i, δ) st) st' := by
      show forLoop ((lo.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) ())
        ((hi.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) () -
          (lo.prim (σ.uniform d) VMap.id).eval (uctx lsize params' bufs' g δ) ()).toNat _ st' = _
      rw [Expr.prim_eval hu (ρ₀ := ()) (fun v => by cases v), Expr.prim_eval hu (ρ₀ := ()) (fun v => by cases v)]
    rw [hev]
    refine (key _ (Nat.le_refl _)).congr ((hl.and hh).mono fun q hq => ?_)
    show forLoop (lo.eval (uctx lsize (params q) (bufs q) g δ) ())
      (hi.eval (uctx lsize (params q) (bufs q) g δ) () - lo.eval (uctx lsize (params q) (bufs q) g δ) ()).toNat _ (st q) = _
    rw [hq.1, hq.2]

end KernelLang
