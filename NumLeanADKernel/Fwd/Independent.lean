/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.SelectOut
public import NumLeanADKernel.Fwd.Shape

/-!
# The derivative program is independent when the program is

A launch demands that the stores of a step to shared arrays go to different locations, and that the stores to
the output go to different locations (`Kernel.Independent`). The derivative program stores, for every store of
the program, the same value at the same index and its tangent at that index of the tangent array or output. So:

* `WritesRel.sharedKeysAll`: the destinations in shared arrays of the stores of the derivative program, from the
  ones of the program (`dualKeys`);
* `WritesRel.sharedKeys_nodup`: they are different when those of the program are;
* `Prog.Lemmas.fwd_raceFree`: the derivative of a race-free program is race-free;
* `WritesRel.outIdx`: the indices of the stores to a tangent output are those of the stores to the output.

All of it is by the structure of the derivative program (`Fwd/Shape.lean`): **in every model `R` (floats
included), for every input, without a hypothesis of smoothness.**
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

variable {R : Type} [ROps R]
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

omit [ROps R] in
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

omit [ROps R] in
theorem Write.Lemmas.sharedVars_cons_inl {σ : Ty} (u : Var shared σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.sharedVars (S := S) ({ target := Var.inl u, idx := i, val := y } :: l) =
      ⟨σ, u, i⟩ :: Write.sharedVars (S := S) l := by
  simp only [Write.sharedVars, List.filterMap_cons, Var.split_inl_eq]

omit [ROps R] in
theorem Write.Lemmas.sharedVars_cons_inr {σ : Ty} (u : Var S.outs σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.sharedVars (S := S) ({ target := Var.inr shared u, idx := i, val := y } :: l) =
      Write.sharedVars (S := S) l := by
  simp only [Write.sharedVars, List.filterMap_cons, Var.split_inr_eq]

omit [ROps R] in
/-- **The destinations in shared arrays of the stores of the derivative program**: for every store of the
program to a shared array, that array and its tangent array at the same index. -/
theorem WritesSh.sharedKeysAll {ws : List (Write R (shared ++ S.outs))}
    {ws' : List (Write R (shared' ++ S'.outs))} (h : WritesSh (shm.append mo) ws ws') :
    Write.sharedKeysAll (S := S') ws' = (Write.sharedVars (S := S) ws).flatMap (dualKeys shm) := by
  induction h with
  | nil => rfl
  | consT b db hb i x dx hr ih =>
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
  | consN b hb i x hr ih =>
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_tan_inl] at hb
      have hdu : shm.tan u = none := by simpa using hb
      rw [VMap.append_prim_inl, Write.Lemmas.sharedKeysAll_cons_inl, Write.Lemmas.sharedVars_cons_inl,
        List.flatMap_cons, ih]
      simp only [dualKeys, hdu, List.cons_append, List.nil_append]
    · rw [VMap.append_prim_inr, Write.Lemmas.sharedKeysAll_cons_inr, Write.Lemmas.sharedVars_cons_inr, ih]

omit [ROps R] in
theorem Bufs.sizeAt_idx : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (sh : Bufs R Γ),
    Bufs.sizeAt sh v.idx = (Bufs.get v sh).size
  | _, _, .here, _ => rfl
  | _, _, .there v, sh => Bufs.sizeAt_idx v sh.2

omit [ROps R] in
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

omit [ROps R] in
/-- **The stores of a step of the derivative program to shared arrays go to different locations when those of
the program do.** The shared arrays of the derivative program and their tangent arrays have the sizes of the
arrays of the program. -/
theorem WritesSh.sharedKeys_nodup (hsh : shm.Wf) {ws : List (Write R (shared ++ S.outs))}
    {ws' : List (Write R (shared' ++ S'.outs))} (h : WritesSh (shm.append mo) ws ws') (sh : Bufs R shared)
    (sh' : Bufs R shared')
    (hsz : ∀ {τ : Ty} (u : Var shared τ), (sh'.get (shm.prim u)).size = (sh.get u).size)
    (htz : ∀ {τ : Ty} (u : Var shared τ) (du : Var shared' τ), shm.tan u = some du → (sh'.get du).size = (sh.get u).size)
    (hn : (Write.sharedKeys (S := S) sh ws).Nodup) : (Write.sharedKeys (S := S') sh' ws').Nodup := by
  unfold Write.sharedKeys at hn ⊢
  rw [h.sharedKeysAll]
  rw [Write.Lemmas.sharedKeysAll_eq_map, List.filter_map] at hn
  generalize Write.sharedVars (S := S) ws = L at hn ⊢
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

variable {σ : SMap S S'} {params : Env R S.params} {params' : Env R S'.params}
  {bufs : Bufs R S.bufs} {bufs' : Bufs R S'.bufs}

/-- **The derivative of a race-free program is race-free**: in every step the stores of the derivative program
to shared arrays go to different locations. -/
theorem Prog.Lemmas.fwd_raceFree (hp : σ.params.PrimEq params params') (hb : σ.bufs.BufsSh bufs bufs')
    (hsh : shm.Wf) (acts : Nat → Bool) (groupSize : Nat) (gdims : List Nat) (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ') (_ : m.Wf) (δ : Env R (counters d))
      (st : GroupState R shared S.outs groupSize Γ) (st' : GroupState R shared' S'.outs groupSize Γ'),
      StSh shm σ.outs m st st' →
      w.RaceFree groupSize gdims params bufs g δ st →
      (w.fwd σ acts shm m).RaceFree groupSize gdims params' bufs' g δ st' := by
  induction w with
  | skip => exact fun _ _ _ _ _ _ _ => trivial
  | seq a b iha ihb =>
    intro Γ' m hw δ st st' h hrf
    exact ⟨iha m hw δ st st' h hrf.1, ihb m hw δ _ _ (Prog.fwd_sh hp hb hsh acts groupSize gdims g a m hw δ st st' h) hrf.2⟩
  | @step d Γ s =>
    intro Γ' m hw δ st st' h hrf
    have hctx := fun lid : Fin groupSize => CtxSh.stepCtx (σ := σ) hp hb h.sh gdims g δ lid.val
    have hst := fun lid : Fin groupSize => Stmt.fwd_sh (σ := σ.work shm d) (hctx lid) acts s m hw _ _ (h.pv lid)
    have hW := WritesSh.flatMap (List.finRange groupSize) _ _ fun lid _ => (hst lid).2
    show ((List.finRange groupSize).flatMap fun lid => Write.sharedKeys st'.sh
      ((s.fwd (σ.work shm d) acts m).writes (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid])).Nodup
    rw [← Write.Lemmas.sharedKeys_flatMap]
    refine hW.sharedKeys_nodup hsh st.sh st'.sh (fun u => h.sh.size u) (fun u du hdu => h.sh.tsize u du hdu) ?_
    rw [Write.Lemmas.sharedKeys_flatMap]
    exact hrf
  | @letMut d Γ τ e rest ih =>
    intro Γ' m hw δ st st' h hrf
    have hctx := fun lid : Fin groupSize => CtxSh.stepCtx (σ := σ) hp hb h.sh gdims g δ lid.val
    cases hD : (τ.isDiff && acts Γ.length) with
    | true =>
      have hev : (Prog.letMut e rest).fwd σ acts shm m =
          .letMut (e.tan (σ.work shm d) m)
            (.letMut (e.prim (σ.work shm d) (m.weaken τ)) (rest.fwd σ acts shm (m.dual τ))) := by
        simp only [Prog.fwd, hD]
      rw [hev]
      have h2 : StSh shm σ.outs (m.dual τ)
          { st with pv := Vector.ofFn fun lid : Fin groupSize =>
            (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
          { st' with pv := Vector.ofFn fun lid : Fin groupSize =>
            ((e.prim (σ.work shm d) (m.weaken τ)).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val)
                (Vector.ofFn fun lid : Fin groupSize =>
                  ((e.tan (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid],
                    st'.pv[lid]))[lid],
              (Vector.ofFn fun lid : Fin groupSize =>
                  ((e.tan (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid],
                    st'.pv[lid]))[lid]) } :=
        { sh := h.sh
          outs := h.outs
          pv := fun lid => by
            have := (h.pv lid).dual (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid])
              ((e.tan (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid])
            have e1 := Expr.prim_eval_sh (hctx lid) (m := m.weaken τ)
              (ρ' := ((e.tan (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid.val],
                st'.pv[lid.val]))
              (ρ := st.pv[lid.val]) ((h.pv lid).weaken _) e
            simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
            rw [e1]
            exact this }
      exact ih (m.dual τ) (hw.dual τ) δ _ _ h2 hrf
    | false =>
      have hev : (Prog.letMut e rest).fwd σ acts shm m =
          .letMut (e.prim (σ.work shm d) m) (rest.fwd σ acts shm (m.keep τ)) := by
        simp only [Prog.fwd, hD]
      rw [hev]
      have h2 : StSh shm σ.outs (m.keep τ)
          { st with pv := Vector.ofFn fun lid : Fin groupSize =>
            (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
          { st' with pv := Vector.ofFn fun lid : Fin groupSize =>
            ((e.prim (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid],
              st'.pv[lid]) } :=
        { sh := h.sh
          outs := h.outs
          pv := fun lid => by
            have := (h.pv lid).keep (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid])
            have e1 := Expr.prim_eval_sh (hctx lid) (m := m) (ρ' := st'.pv[lid.val]) (ρ := st.pv[lid.val])
              (h.pv lid) e
            simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
            rw [e1]
            exact this }
      exact ih (m.keep τ) (hw.keep τ) δ _ _ h2 hrf
  | @forRange d Γ lo hi body ih =>
    intro Γ' m hw δ st st' h hrf
    have hu := CtxSh.uniformCtx (σ := σ) hp hb gdims g δ
    have hnil : (VMap.id : VMap [] []).PrimEq (R := R) (Rt := Rt) () () := ⟨fun v => by cases v⟩
    have el : (lo.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) () =
        lo.eval (uniformCtx gdims params bufs g δ) () := Expr.prim_eval_sh hu hnil lo
    have eh : (hi.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) () =
        hi.eval (uniformCtx gdims params bufs g δ) () := Expr.prim_eval_sh hu hnil hi
    have key : ∀ n : Nat,
        StSh shm σ.outs m
          (forLoop (lo.eval (uniformCtx gdims params bufs g δ) ()) n
            (fun i st => body.eval groupSize gdims params bufs g (i, δ) st) st)
          (forLoop (lo.eval (uniformCtx gdims params bufs g δ) ()) n
            (fun i st => (body.fwd σ acts shm m).eval groupSize gdims params' bufs' g (i, δ) st) st') := by
      intro n
      induction n with
      | zero => exact h
      | succ n ihn =>
        simp only [Lemmas.forLoop_succ]
        exact Prog.fwd_sh hp hb hsh acts groupSize gdims g body m hw (_, δ) _ _ ihn
    intro k hk
    have hk' : k < (hi.eval (uniformCtx gdims params bufs g δ) () - lo.eval (uniformCtx gdims params bufs g δ) ()).toNat := by
      have : k < ((hi.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) () -
        (lo.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) ()).toNat := hk
      rwa [el, eh] at this
    show (body.fwd σ acts shm m).RaceFree groupSize gdims params' bufs' g
      ((lo.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) () + k, δ)
      (forLoop ((lo.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) ()) k
        (fun i st => (body.fwd σ acts shm m).eval groupSize gdims params' bufs' g (i, δ) st) st')
    rw [el]
    exact ih m hw (_, δ) _ _ (key k) (hrf k hk')

/-! ### The stores to a tangent output -/

omit [ROps R] in
/-- The destinations of the stores of scalars of a store do not depend on its value. -/
theorem Write.map_fst_scalarsAt_congr {O O' : List Ty} {j j' : Nat} {τ : Ty} (t : Var O τ) (t' : Var O' τ)
    (h : t.idx = j ↔ t'.idx = j') (i : Int) (v v' : τ.denote R) :
    (Write.scalarsAt j ({ target := t, idx := i, val := v } : Write R O)).map Prod.fst =
      (Write.scalarsAt j' ({ target := t', idx := i, val := v' } : Write R O')).map Prod.fst := by
  cases τ <;> simp only [Write.scalarsAt, h] <;> split <;> simp

omit [ROps R] in
/-- **The stores of the derivative program to a tangent output have the destinations of the stores of the
program to the output** (an output of reals or of small arrays: the stores of scalars). -/
theorem WritesSh.outIdx {O O' : List Ty} {mo : VMap O O'} (hmo : mo.Wf) {ws : List (Write R O)}
    {ws' : List (Write R O')} (h : WritesSh mo ws ws') {τ : Ty} (b : Var O τ) (db : Var O' τ)
    (hdb : mo.tan b = some db) :
    (ws'.flatMap (Write.scalarsAt db.idx)).map Prod.fst = (ws.flatMap (Write.scalarsAt b.idx)).map Prod.fst := by
  induction h with
  | nil => rfl
  | @consT σ c dc hc i x dx rest rest' hr ih =>
    simp only [List.flatMap_cons, List.map_append]
    rw [ih]
    by_cases hcb : c.idx = b.idx
    · obtain ⟨hty, e⟩ := Var.Lemmas.eq_of_idx c b hcb
      cases hty
      subst e
      obtain rfl : dc = db := Option.some.inj (hc.symm.trans hdb)
      have n1 : (mo.prim c).idx ≠ dc.idx := fun e => hmo.tan_ne_prim c dc c hc e.symm
      rw [Write.Lemmas.scalarsAt_of_idx_ne _ { target := mo.prim c, idx := i, val := x } n1, List.map_nil,
        List.nil_append, Write.map_fst_scalarsAt_congr dc c (iff_of_true rfl rfl) i dx x]
    · have n1 : (mo.prim c).idx ≠ db.idx := fun e => hmo.tan_ne_prim b db c hdb e.symm
      have n2 : dc.idx ≠ db.idx := fun e => hcb (hmo.tan_inj c dc b db hc hdb e)
      rw [Write.Lemmas.scalarsAt_of_idx_ne _ { target := mo.prim c, idx := i, val := x } n1,
        Write.Lemmas.scalarsAt_of_idx_ne _ { target := dc, idx := i, val := dx } n2,
        Write.Lemmas.scalarsAt_of_idx_ne _ { target := c, idx := i, val := x } hcb]
      rfl
  | @consN σ c hc i x rest rest' hr ih =>
    have hcb : c.idx ≠ b.idx := fun hcb => by
      obtain ⟨hty, e⟩ := Var.Lemmas.eq_of_idx c b hcb
      cases hty
      subst e
      exact absurd (hc.symm.trans hdb) (by simp)
    have n1 : (mo.prim c).idx ≠ db.idx := fun e => hmo.tan_ne_prim b db c hdb e.symm
    simp only [List.flatMap_cons, List.map_append]
    rw [ih, Write.Lemmas.scalarsAt_of_idx_ne _ { target := mo.prim c, idx := i, val := x } n1,
      Write.Lemmas.scalarsAt_of_idx_ne _ { target := c, idx := i, val := x } hcb]

/-! ### The launch of the derivative program -/

namespace Kernel.Lemmas

variable (k : Kernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)
  {params : Env R k.sig.params} {bufs : Bufs R k.sig.bufs}
  {params' : Env R (k.fwd pa ba rules acts).sig.params} {bufs' : Bufs R (k.fwd pa ba rules acts).sig.bufs}

/-- **The derivative program is race-free in its shared arrays when the program is**, group by group: in every
model, for every input whose values are the inputs of the program, and every choice of the active variables. -/
theorem fwd_raceFree (hp : (VMap.ofMask (maskOf pa) k.sig.params).PrimEq params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsSh bufs bufs') (gdims : List Nat) (g : Nat)
    (hrf : k.body.RaceFree k.groupSize gdims params bufs g () k.initState) :
    (k.fwd pa ba rules acts).body.RaceFree (k.fwd pa ba rules acts).groupSize gdims params' bufs' g ()
      (k.fwd pa ba rules acts).initState :=
  Prog.Lemmas.fwd_raceFree (σ := k.amap pa ba rules) (params := params) (bufs := bufs) (params' := params')
    (bufs' := bufs') hp hb (VMap.Wf.ofMask_allActive k.shared)
    acts k.groupSize gdims g k.body VMap.id (VMap.Wf.id_counters _) () k.initState _ (initState_sh k pa ba rules acts) hrf

/-- **The stores of the derivative program to the output `b` and to its tangent output are independent when
those of the program to `b` are.** -/
theorem fwd_outStores_independent (hp : (VMap.ofMask (maskOf pa) k.sig.params).PrimEq params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsSh bufs bufs') (gdims : List Nat) {τ : Ty}
    (b : Var k.sig.outs τ) (db : Var (k.fwd pa ba rules acts).sig.outs τ) (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db)
    (m : Nat) (ho : Stores.Independent m (k.outStores params bufs gdims b.idx)) :
    Stores.Independent m ((k.fwd pa ba rules acts).outStores params' bufs' gdims
        ((VMap.ofMask allActive k.sig.outs).prim b).idx) ∧
      Stores.Independent m ((k.fwd pa ba rules acts).outStores params' bufs' gdims db.idx) :=
  ⟨by rw [fwd_outStores_prim k pa ba rules acts hp hb gdims b]; exact ho,
    Stores.Lemmas.independent_of_map_fst
      ((fwd_stores_sh k pa ba rules acts hp hb gdims).outIdx (VMap.Wf.ofMask_allActive _) b db hdb) ho⟩

/-- **The launch of the program of a tangent output is independent when the launch of the program is**: in every
model (floats included), for every input whose values are the inputs of the program, every choice of the active
variables and every rule; no hypothesis of smoothness. -/
theorem fwd_independent (hp : (VMap.ofMask (maskOf pa) k.sig.params).PrimEq params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsSh bufs bufs') (gdims : List Nat) {τ : Ty}
    (b : Var k.sig.outs τ) (db : Var (k.fwd pa ba rules acts).sig.outs τ) (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db)
    (m : Nat)
    (hrf : ∀ g, g < axesSize gdims →
      k.body.RaceFree k.groupSize gdims params bufs g () k.initState)
    (ho : Stores.Independent m (k.outStores params bufs gdims b.idx)) :
    ((k.fwd pa ba rules acts).selectOut db).Independent params' bufs' gdims m :=
  independent_selectOut (k.fwd pa ba rules acts) db params' bufs' gdims m
    (fun g hg => fwd_raceFree k pa ba rules acts hp hb gdims g (hrf g hg))
    (fwd_outStores_independent k pa ba rules acts hp hb gdims b db hdb m ho).2

end Kernel.Lemmas

end NumLean.KernelLang
