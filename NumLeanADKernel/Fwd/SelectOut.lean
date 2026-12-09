/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.KernelCorrect

/-!
# A program with some of its outputs

`Kernel.selectOut k j` is the program `k` with the output `j` as its only output: the stores to the other
outputs are erased, everything else is kept. So the derivative program, whose outputs are the outputs and their
tangents, gives the program of one tangent, an ordinary single-output program for `Kernel.run`.

(It is what the compiled code of a forward derivative launches, `foo.tanKernel` of `kernel_fwd`: the host
compiles a launch of one output. With a compiled launch of several outputs it is not needed.)

* `Expr.reOuts`, `Stmt.selOuts`, `Prog.selOuts`: the program over another list of outputs, with the map of the
  outputs that are kept (`OutSel`);
* `Stmt.Lemmas.eval_selOuts`, `writes_selOuts`, `Prog.Lemmas.eval_selOuts`: the same environments, shared arrays
  and private variables, and the stores to the kept outputs;
* `Kernel.Lemmas.stores_selectOut`, `outStores_selectOut`: the stores of the launch.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {P B O O' : List Ty} {Γ : List Ty}

/-- Which outputs are kept, and where they are in the new list of outputs. -/
abbrev OutSel (O O' : List Ty) := {τ : Ty} → Var O τ → Option (Var O' τ)

/-- The expression over another list of outputs (an expression does not mention them). -/
def Expr.reOuts : {τ : Ty} → Expr ⟨P, B, O⟩ Γ τ → Expr ⟨P, B, O'⟩ Γ τ
  | _, .var v => .var v
  | _, .param v => .param v
  | _, .gid => .gid
  | _, .len b => .len b
  | _, .dim b k => .dim b k
  | _, .odim k => .odim k
  | _, .loadv b n i => Expr.loadv (S := ⟨P, B, O'⟩) b n i.reOuts
  | _, .gaxis r k => .gaxis r k
  | _, .load b i => .load b i.reOuts
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci a s e => .litSci a s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op a.reOuts
  | _, .rbin op a b => .rbin op a.reOuts b.reOuts
  | _, .ineg a => .ineg a.reOuts
  | _, .ibin op a b => .ibin op a.reOuts b.reOuts
  | _, .rcmp op a b => .rcmp op a.reOuts b.reOuts
  | _, .icmp op a b => .icmp op a.reOuts b.reOuts
  | _, .not a => .not a.reOuts
  | _, .and a b => .and a.reOuts b.reOuts
  | _, .or a b => .or a.reOuts b.reOuts
  | _, .select c a b => .select c.reOuts a.reOuts b.reOuts
  | _, .toReal a => .toReal a.reOuts
  | _, .vofFn f => .vofFn fun j => (f j).reOuts
  | _, .vconst a => .vconst a.reOuts
  | _, .vuna op a => .vuna op a.reOuts
  | _, .vbin op a b => .vbin op a.reOuts b.reOuts
  | _, .comp a k => .comp a.reOuts k.reOuts
  | _, .call f xs => .call f fun i => (xs i).reOuts
  | _, .dot a b => .dot a.reOuts b.reOuts

/-- The same context, for the other list of outputs. -/
def Ctx.reOuts (c : Ctx R ⟨P, B, O⟩) : Ctx R ⟨P, B, O'⟩ :=
  { params := c.params, bufs := c.bufs, gid := c.gid, odims := c.odims }

theorem Expr.Lemmas.eval_reOuts (c : Ctx R ⟨P, B, O⟩) (ρ : Env R Γ) {τ : Ty} (e : Expr ⟨P, B, O⟩ Γ τ) :
    (e.reOuts (O' := O')).eval c.reOuts ρ = e.eval c ρ := by
  induction e with
  | var | param | gid | len | dim | odim | gaxis | litInt | litNat | litSci | litBool => rfl
  | load b i ih => simp only [Expr.reOuts, Expr.eval, ih]; rfl
  | loadv b n i ih => simp only [Expr.reOuts, Expr.eval, ih]; rfl
  | runa op a ih => simp only [Expr.reOuts, Expr.eval, ih]
  | rbin op a b iha ihb => simp only [Expr.reOuts, Expr.eval, iha, ihb]
  | ineg a ih => simp only [Expr.reOuts, Expr.eval, ih]
  | ibin op a b iha ihb => simp only [Expr.reOuts, Expr.eval, iha, ihb]
  | rcmp op a b iha ihb => simp only [Expr.reOuts, Expr.eval, iha, ihb]
  | icmp op a b iha ihb => simp only [Expr.reOuts, Expr.eval, iha, ihb]
  | not a ih => simp only [Expr.reOuts, Expr.eval, ih]
  | and a b iha ihb => simp only [Expr.reOuts, Expr.eval, iha, ihb]
  | or a b iha ihb => simp only [Expr.reOuts, Expr.eval, iha, ihb]
  | select k a b ihk iha ihb => simp only [Expr.reOuts, Expr.eval, ihk, iha, ihb]
  | toReal a ih => simp only [Expr.reOuts, Expr.eval, ih]
  | vofFn f ih => simp only [Expr.reOuts, Expr.eval, ih]
  | vconst a ih => simp only [Expr.reOuts, Expr.eval, ih]
  | vuna op a ih => simp only [Expr.reOuts, Expr.eval, ih]
  | vbin op a b iha ihb => simp only [Expr.reOuts, Expr.eval, iha, ihb]
  | comp a k iha ihk => simp only [Expr.reOuts, Expr.eval, iha, ihk]
  | call f xs ih => simp only [Expr.reOuts, Expr.eval, ih]
  | dot a b iha ihb => simp only [Expr.reOuts, Expr.eval, iha, ihb]

/-- The statement with the stores to the outputs that are not kept erased. -/
def Stmt.selOuts (f : OutSel O O') : {Γ : List Ty} → Stmt ⟨P, B, O⟩ Γ → Stmt ⟨P, B, O'⟩ Γ
  | _, .skip => .skip
  | _, .seq a b => .seq (a.selOuts f) (b.selOuts f)
  | _, .assign v e => .assign v e.reOuts
  | _, .setComp v k e => .setComp v k.reOuts e.reOuts
  | _, .letMut e rest => .letMut e.reOuts (rest.selOuts f)
  | _, .ite c t e => .ite c.reOuts (t.selOuts f) (e.selOuts f)
  | _, .forRange lo hi body => .forRange lo.reOuts hi.reOuts (body.selOuts f)
  | _, .store b i e =>
    match f b with
    | some b' => .store b' i.reOuts e.reOuts
    | none => .skip

/-- A store, when its output is kept. -/
def Write.sel (f : OutSel O O') (w : Write R O) : Option (Write R O') :=
  (f w.target).map fun t => { target := t, idx := w.idx, val := w.val }

theorem Stmt.Lemmas.eval_selOuts (f : OutSel O O') (c : Ctx R ⟨P, B, O⟩) {Γ : List Ty} (s : Stmt ⟨P, B, O⟩ Γ) :
    ∀ ρ : Env R Γ, (s.selOuts f).eval c.reOuts ρ = s.eval c ρ := by
  induction s with
  | skip => exact fun _ => rfl
  | seq a b iha ihb => intro ρ; simp only [Stmt.selOuts, Stmt.eval, iha, ihb]
  | assign v e => intro ρ; simp only [Stmt.selOuts, Stmt.eval, Expr.Lemmas.eval_reOuts]
  | setComp v k e => intro ρ; simp only [Stmt.selOuts, Stmt.eval, Expr.Lemmas.eval_reOuts]
  | letMut e rest ih => intro ρ; simp only [Stmt.selOuts, Stmt.eval, Expr.Lemmas.eval_reOuts, ih]
  | ite k t e iht ihe => intro ρ; simp only [Stmt.selOuts, Stmt.eval, Expr.Lemmas.eval_reOuts, iht, ihe]
  | forRange lo hi body ih => intro ρ; simp only [Stmt.selOuts, Stmt.eval, Expr.Lemmas.eval_reOuts, ih]
  | store b i e =>
    intro ρ
    simp only [Stmt.selOuts]
    cases f b <;> rfl

theorem Stmt.Lemmas.writes_selOuts (f : OutSel O O') (c : Ctx R ⟨P, B, O⟩) {Γ : List Ty} (s : Stmt ⟨P, B, O⟩ Γ) :
    ∀ ρ : Env R Γ, (s.selOuts f).writes c.reOuts ρ = (s.writes c ρ).filterMap (Write.sel f) := by
  induction s with
  | skip => exact fun _ => rfl
  | seq a b iha ihb =>
    intro ρ
    simp only [Stmt.selOuts, Stmt.writes, iha, ihb, Stmt.Lemmas.eval_selOuts, List.filterMap_append]
  | assign v e => exact fun _ => rfl
  | setComp v k e => exact fun _ => rfl
  | letMut e rest ih => intro ρ; simp only [Stmt.selOuts, Stmt.writes, Expr.Lemmas.eval_reOuts, ih]
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.selOuts, Stmt.writes, Expr.Lemmas.eval_reOuts, iht, ihe]
    cases k.eval c ρ <;> rfl
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.selOuts, Stmt.writes, Expr.Lemmas.eval_reOuts]
    have h := Lemmas.forLoop_map
      (fun st : Env R _ × List (Write R O) => (st.1, st.2.filterMap (Write.sel f)))
      (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat
      (fun i (st : Env R _ × List (Write R O)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
      (fun i (st : Env R _ × List (Write R O')) =>
        (((body.selOuts f).eval c.reOuts (i, st.1)).2, st.2 ++ (body.selOuts f).writes c.reOuts (i, st.1)))
      (fun i st => by simp only [Stmt.Lemmas.eval_selOuts, ih, List.filterMap_append]) (ρ, [])
    exact (congrArg Prod.snd h).symm
  | store b i e =>
    intro ρ
    simp only [Stmt.selOuts, Stmt.writes, List.filterMap_cons, List.filterMap_nil, Write.sel]
    cases f b <;> simp only [Stmt.writes, Expr.Lemmas.eval_reOuts, Option.map_some, Option.map_none]

/-! ### Work-group programs -/

variable {shared : List Ty}

/-- The shared arrays are kept; the outputs of the launch as `f` says. -/
def OutSel.withShared (sh : List Ty) (f : OutSel O O') : OutSel (sh ++ O) (sh ++ O') := fun v =>
  match Var.split sh v with
  | .inl u => some (Var.inl u)
  | .inr u => (f u).map (Var.inr sh)

/-- The synchronised statements with the stores to the outputs that are not kept erased. -/
def Prog.selOuts (f : OutSel O O') :
    {d : Nat} → {Γ : List Ty} → Prog ⟨P, B, O⟩ shared d Γ → Prog ⟨P, B, O'⟩ shared d Γ
  | _, _, .skip => .skip
  | _, _, .seq a b => .seq (a.selOuts f) (b.selOuts f)
  | d, _, .step s =>
    .step (Stmt.selOuts (P := .int :: (counters d ++ P)) (B := shared ++ B) (OutSel.withShared shared f) s)
  | d, _, .letMut e rest =>
    .letMut (Expr.reOuts (P := .int :: (counters d ++ P)) (B := shared ++ B) (O' := shared ++ O') e)
      (rest.selOuts f)
  | _, _, .forRange lo hi body => .forRange lo hi (body.selOuts f)

/-- The state of a group with the stores to the kept outputs. -/
def GroupState.sel (f : OutSel O O') {groupSize : Nat} {Γ : List Ty} (st : GroupState R shared O groupSize Γ) :
    GroupState R shared O' groupSize Γ :=
  ⟨st.sh, st.pv, st.out.filterMap (Write.sel f)⟩

omit [ROps R] in
theorem Write.Lemmas.applyShared_sel (f : OutSel O O') : ∀ (ws : List (Write R (shared ++ O))) (sh : Bufs R shared),
    Write.applyShared (S := ⟨P, B, O'⟩) sh (ws.filterMap (Write.sel (OutSel.withShared shared f))) =
      Write.applyShared (S := ⟨P, B, O⟩) sh ws := by
  intro ws
  induction ws with
  | nil => exact fun _ => rfl
  | cons w ws ih =>
    intro sh
    obtain ⟨t, i, v⟩ := w
    rcases Var.split_spec shared t with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp only [List.filterMap_cons, Write.sel, OutSel.withShared, Var.split_inl_eq, Option.map_some,
        Write.applyShared]
      exact ih _
    · simp only [List.filterMap_cons, Write.sel, OutSel.withShared, Var.split_inr_eq]
      cases f u with
      | none => simp only [Option.map_none, Write.applyShared, Var.split_inr_eq]; exact ih sh
      | some u' => simp only [Option.map_some, Write.applyShared, Var.split_inr_eq]; exact ih sh

omit [ROps R] in
theorem Write.Lemmas.toOuts_sel (f : OutSel O O') : ∀ ws : List (Write R (shared ++ O)),
    Write.toOuts (S := ⟨P, B, O'⟩) (ws.filterMap (Write.sel (OutSel.withShared shared f))) =
      (Write.toOuts (S := ⟨P, B, O⟩) ws).filterMap (Write.sel f) := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨t, i, v⟩ := w
    rcases Var.split_spec shared t with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp only [List.filterMap_cons, Write.sel, OutSel.withShared, Var.split_inl_eq, Option.map_some,
        Write.toOuts]
      exact ih
    · simp only [List.filterMap_cons, Write.sel, OutSel.withShared, Var.split_inr_eq, Write.toOuts]
      cases f u with
      | none => simp only [Option.map_none]; exact ih
      | some u' =>
        simp only [Option.map_some, List.filterMap_cons, Var.split_inr_eq]
        exact congrArg _ ih

theorem Prog.Lemmas.eval_selOuts (f : OutSel O O') (groupSize : Nat) (gdims : List Nat) (params : Env R P) (bufs : Bufs R B) (g : Nat)
    {d : Nat} {Γ : List Ty} (w : Prog ⟨P, B, O⟩ shared d Γ) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared O groupSize Γ),
      (w.selOuts f).eval groupSize gdims params bufs g δ (st.sel f) = (w.eval groupSize gdims params bufs g δ st).sel f := by
  induction w with
  | skip => exact fun _ _ => rfl
  | seq a b iha ihb =>
    intro δ st
    show (b.selOuts f).eval groupSize gdims params bufs g δ ((a.selOuts f).eval groupSize gdims params bufs g δ (st.sel f)) = _
    rw [iha, ihb]
    rfl
  | @step d Γ s =>
    intro δ st
    have hw : ∀ lid : Fin groupSize,
        (Stmt.selOuts (P := .int :: (counters d ++ P)) (B := shared ++ B) (OutSel.withShared shared f) s).writes
          (stepCtx (S := ⟨P, B, O'⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid] =
        (s.writes (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid]).filterMap
          (Write.sel (OutSel.withShared shared f)) := fun lid =>
      Stmt.Lemmas.writes_selOuts (OutSel.withShared shared f) (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) s _
    have he : ∀ lid : Fin groupSize,
        (Stmt.selOuts (P := .int :: (counters d ++ P)) (B := shared ++ B) (OutSel.withShared shared f) s).eval
          (stepCtx (S := ⟨P, B, O'⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid] =
        s.eval (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid] := fun lid =>
      Stmt.Lemmas.eval_selOuts (OutSel.withShared shared f) (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) s _
    simp only [Prog.selOuts, Prog.eval, GroupState.sel, Fin.getElem_fin, Vector.getElem_ofFn] at hw he ⊢
    simp only [hw, he]
    rw [GroupState.mk.injEq]
    refine ⟨?_, rfl, ?_⟩
    · congr 2
      funext sh lid
      exact Write.Lemmas.applyShared_sel f _ sh
    · rw [List.filterMap_append, List.filterMap_flatMap]
      congr 2
      funext lid
      exact Write.Lemmas.toOuts_sel f _
  | @letMut d Γ τ e rest ih =>
    intro δ st
    have he : ∀ lid : Fin groupSize,
        (Expr.reOuts (P := .int :: (counters d ++ P)) (B := shared ++ B) (O' := shared ++ O') e).eval
          (stepCtx (S := ⟨P, B, O'⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid] =
        e.eval (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid] := fun lid =>
      Expr.Lemmas.eval_reOuts (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) _ e
    have := ih δ { st with pv := Vector.ofFn fun lid : Fin groupSize =>
      (e.eval (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
    simp only [Prog.selOuts, Prog.eval, GroupState.sel, he] at this ⊢
    rw [this]
  | forRange lo hi body ih =>
    intro δ st
    exact (Lemmas.forLoop_map (GroupState.sel f) _ _ _ _ (fun i st' => (ih (i, δ) st').symm) st).symm

/-! ### Races -/

omit [ROps R] in
theorem Write.Lemmas.sharedKeysAll_sel (f : OutSel O O') : ∀ ws : List (Write R (shared ++ O)),
    Write.sharedKeysAll (S := ⟨P, B, O'⟩) (ws.filterMap (Write.sel (OutSel.withShared shared f))) =
      Write.sharedKeysAll (S := ⟨P, B, O⟩) ws := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨t, i, v⟩ := w
    rcases Var.split_spec shared t with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp only [List.filterMap_cons, Write.sel, OutSel.withShared, Var.split_inl_eq, Option.map_some,
        Write.sharedKeysAll] at ih ⊢
      rw [ih]
    · simp only [List.filterMap_cons, Write.sel, OutSel.withShared, Var.split_inr_eq, Write.sharedKeysAll] at ih ⊢
      cases f u with
      | none => simpa only [Option.map_none] using ih
      | some u' => simpa only [Option.map_some, List.filterMap_cons, Var.split_inr_eq] using ih

/-- Erasing stores to outputs changes nothing about the stores to shared arrays: the program is race-free as it
was. -/
theorem Prog.Lemmas.raceFree_selOuts (f : OutSel O O') (groupSize : Nat) (gdims : List Nat) (params : Env R P) (bufs : Bufs R B)
    (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog ⟨P, B, O⟩ shared d Γ) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared O groupSize Γ),
      w.RaceFree groupSize gdims params bufs g δ st → (w.selOuts f).RaceFree groupSize gdims params bufs g δ (st.sel f) := by
  induction w with
  | skip => exact fun _ _ _ => trivial
  | seq a b iha ihb =>
    intro δ st h
    refine ⟨iha δ st h.1, ?_⟩
    rw [Prog.Lemmas.eval_selOuts]
    exact ihb δ _ h.2
  | @step d Γ s =>
    intro δ st h
    have hw : ∀ lid : Fin groupSize,
        (Stmt.selOuts (P := .int :: (counters d ++ P)) (B := shared ++ B) (OutSel.withShared shared f)
            s).writes (stepCtx (S := ⟨P, B, O'⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid] =
        (s.writes (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid]).filterMap
          (Write.sel (OutSel.withShared shared f)) := fun lid =>
      Stmt.Lemmas.writes_selOuts (OutSel.withShared shared f)
        (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) s _
    simp only [Prog.selOuts, Prog.RaceFree, GroupState.sel, Write.sharedKeys, Fin.getElem_fin] at hw h ⊢
    simp only [hw]
    refine (congrArg List.Nodup ?_).mpr h
    congr 1
    funext lid
    congr 1
    exact Write.Lemmas.sharedKeysAll_sel f _
  | @letMut d Γ τ e rest ih =>
    intro δ st h
    have he : ∀ lid : Fin groupSize,
        (Expr.reOuts (P := .int :: (counters d ++ P)) (B := shared ++ B) (O' := shared ++ O') e).eval
          (stepCtx (S := ⟨P, B, O'⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid] =
        e.eval (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) st.pv[lid] := fun lid =>
      Expr.Lemmas.eval_reOuts (stepCtx (S := ⟨P, B, O⟩) gdims params bufs g δ st.sh lid.val) _ e
    have := ih δ _ h
    simp only [Prog.selOuts, Prog.RaceFree, GroupState.sel, he] at this ⊢
    exact this
  | forRange lo hi body ih =>
    intro δ st h k hk
    have e := Lemmas.forLoop_map (GroupState.sel f) (lo.eval (uniformCtx (S := ⟨P, B, O⟩) gdims params bufs g δ) ()) k
      (fun i st => body.eval groupSize gdims params bufs g (i, δ) st)
      (fun i st => (body.selOuts f).eval groupSize gdims params bufs g (i, δ) st)
      (fun i st' => (Prog.Lemmas.eval_selOuts f groupSize gdims params bufs g body (i, δ) st').symm) st
    exact (congrArg (fun s => (body.selOuts f).RaceFree groupSize gdims params bufs g
      (lo.eval (uniformCtx (S := ⟨P, B, O⟩) gdims params bufs g δ) () + k, δ) s) e).mp (ih _ _ (h k hk))

/-! ### The program of one output -/

/-- The output `j` as the only output; the others are not kept. -/
def Var.only : {O : List Ty} → {σ τ : Ty} → Var O σ → Var O τ → Option (Var [σ] τ)
  | _, _, _, .here, .here => some .here
  | _, _, _, .there u, .there v => Var.only u v
  | _, _, _, _, _ => none

theorem Var.only_self : ∀ {O : List Ty} {σ : Ty} (j : Var O σ), Var.only j j = some .here
  | _, _, .here => rfl
  | _, _, .there j => Var.only_self j

theorem Var.only_ne : ∀ {O : List Ty} {σ τ : Ty} (j : Var O σ) (t : Var O τ), j.idx ≠ t.idx → Var.only j t = none
  | _, _, _, .here, .here, h => absurd rfl h
  | _, _, _, .here, .there _, _ => rfl
  | _, _, _, .there _, .here, _ => rfl
  | _, _, _, .there j, .there t, h => Var.only_ne j t fun e => h (congrArg Nat.succ e)

/-- **The program with the output `j` as its only output**: the stores to the other outputs are erased. -/
def Kernel.selectOut (k : Kernel) {σ : Ty} (j : Var k.sig.outs σ) : Kernel :=
  { sig := ⟨k.sig.params, k.sig.bufs, [σ]⟩
    shared := k.shared
    sharedSizes := k.sharedSizes
    groupAxes := k.groupAxes
    body := Prog.selOuts (P := k.sig.params) (B := k.sig.bufs) (O := k.sig.outs)
      (fun v => Var.only j v) k.body }

namespace Kernel.Lemmas

variable (k : Kernel) {σ : Ty} (j : Var k.sig.outs σ) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
  (gdims : List Nat)

theorem evalGroup_selectOut (g : Nat) :
    (k.selectOut j).evalGroup params bufs gdims g =
      (k.evalGroup params bufs gdims g).filterMap (Write.sel fun v => Var.only j v) :=
  congrArg (·.out) (Prog.Lemmas.eval_selOuts (P := k.sig.params) (B := k.sig.bufs)
    (fun v => Var.only j v) k.groupSize gdims params bufs g k.body () k.initState)

/-- **The stores of the launch of the program of one output**: the stores of the launch to that output. -/
theorem stores_selectOut :
    (k.selectOut j).stores params bufs gdims = (k.stores params bufs gdims).filterMap (Write.sel fun v => Var.only j v) := by
  unfold Kernel.stores
  rw [List.filterMap_flatMap]
  congr 1
  funext g
  exact evalGroup_selectOut k j params bufs gdims g

end Kernel.Lemmas

omit [ROps R] in
/-- A store to the kept output is a store to the output number `0`, with the same stores of scalars. -/
theorem Write.Lemmas.scalarsAt_only {O : List Ty} {σ : Ty} (j : Var O σ) (w : Write R O) :
    (Write.sel (fun v => Var.only j v) w).toList.flatMap (Write.scalarsAt 0) = Write.scalarsAt j.idx w := by
  obtain ⟨t, i, v⟩ := w
  by_cases h : j.idx = t.idx
  · obtain ⟨hty, e⟩ := Var.Lemmas.eq_of_idx j t h
    cases hty
    subst e
    simp only [Write.sel, Var.only_self, Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact Write.scalarsAt_congr _ _ (by simp only [Var.idx]) i v
  · simp only [Write.sel, Var.only_ne j t h, Option.map_none, Option.toList_none, List.flatMap_nil]
    exact (Write.Lemmas.scalarsAt_of_idx_ne _ _ fun e => h e.symm).symm

/-- A `filterMap` under a `flatMap`. -/
theorem Lemmas.flatMap_filterMap_toList {α β γ : Type _} (f : α → Option β) (g : β → List γ) (l : List α) :
    (l.filterMap f).flatMap g = l.flatMap fun a => (f a).toList.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h, ih]

namespace Kernel.Lemmas

variable (k : Kernel) {σ : Ty} (j : Var k.sig.outs σ) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
  (gdims : List Nat)

/-- **The output number `0` of the program of the output `j` is the output `j`.** -/
theorem outStores_selectOut :
    (k.selectOut j).outStores params bufs gdims 0 = k.outStores params bufs gdims j.idx := by
  unfold Kernel.outStores
  rw [stores_selectOut]
  refine (Lemmas.flatMap_filterMap_toList ..).trans ?_
  congr 1
  funext w
  exact Write.Lemmas.scalarsAt_only j w

/-- **The launch of the program of the output `j` is independent** when the program is race-free in its shared
arrays and the stores to the output `j` go to different locations. -/
theorem independent_selectOut (m : Nat)
    (hr : ∀ g, g < axesSize gdims →
      k.body.RaceFree k.groupSize gdims params bufs g () k.initState)
    (ho : Stores.Independent m (k.outStores params bufs gdims j.idx)) :
    (k.selectOut j).Independent params bufs gdims m :=
  Kernel.Lemmas.independent_of (fun g hg => Prog.Lemmas.raceFree_selOuts (P := k.sig.params) (B := k.sig.bufs)
    (fun v => Var.only j v) k.groupSize gdims params bufs g k.body () k.initState (hr g hg))
    (by rw [outStores_selectOut]; exact ho)

end Kernel.Lemmas

end NumLean.KernelLang
