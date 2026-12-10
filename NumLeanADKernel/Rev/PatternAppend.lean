/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternBroadcast

/-!
# Two patterns side by side: one tensor read in several ways

A kernel that reads one tensor in several ways (the neighbours of a stencil and the item itself, the row `i` and
the row `j` of the item `(i, j)`) reads it through one pattern whose slots are the slots of the ways, one after
the other. The tensor is then one input of the launch, and its cotangent is one launch over its entries, which
adds the slots of every way that read the entry: no launch and no tensor per way, and no sum of tensors after.

* `Rel.append s₁ r₁ r₂`: **the relation with the slots of `r₁`, then those of `r₂`** (`s₁`: the number of slots
  that `r₁` is given); backward, the slots of `r₁` and then those of `r₂`.
  `Rel.Lemmas.append_transposed`: it is a relation with its transpose when the two are.
* `AccessPattern.append p q`: **its pattern**. A position `i * s + k` of a slot of `p` or of `q` is moved to its
  position among the slots of both (`slotPosE`, as the launch does for its inputs).
* `AccessPattern.Lemmas.append_computes`: it computes the relation when `p` and `q` compute theirs.
* `AccessPattern.Lemmas.slotVal_append_left`, `slotVal_append_right`: the value of a slot is the value of the
  slot of `p`, or of `q`.

The pattern `q` is applied to the slot `k - p.slots` by instantiation of its expression at a local
(`Expr.inst`, as `AccessPattern.lift` applies a pattern), so that the value of a slot of `q` among the slots of
both is, by `Expr.Lemmas.eval_inst`, its value in `q` alone.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- **Two relations side by side**: the slot `k < s₁` of an item is its slot `k` in `r₁` (nothing beyond the
slots that it has there), and the slot `s₁ + k` is its slot `k` in `r₂`; the backward slots of a source are those
of `r₁`, then those of `r₂`. -/
def Rel.append {I J : Type} (s₁ : Nat) (r₁ r₂ : Rel I J) : Rel I J where
  fcount i := s₁ + r₂.fcount i
  fwd i k := if k < s₁ then (if k < r₁.fcount i then r₁.fwd i k else none) else r₂.fwd i (k - s₁)
  bcount j := r₁.bcount j + r₂.bcount j
  bwd j k' :=
    if k' < r₁.bcount j then r₁.bwd j k'
    else (r₂.bwd j (k' - r₁.bcount j)).map fun p => (p.1, s₁ + p.2)

/-- **Two relations with their transposes, side by side, are one**: when an item has at most `s₁` slots in the
first. -/
theorem Rel.Lemmas.append_transposed {I J : Type} (s₁ : Nat) {r₁ r₂ : Rel I J} (h₁ : r₁.Transposed)
    (h₂ : r₂.Transposed) (hs : ∀ i, r₁.fcount i ≤ s₁) : (Rel.append s₁ r₁ r₂).Transposed where
  sound j k' i k hk' hb := by
    simp only [Rel.append] at hk' hb ⊢
    by_cases h : k' < r₁.bcount j
    · rw [ite_eq_left h] at hb
      obtain ⟨hk, hf⟩ := h₁.sound j k' i k h hb
      have := hs i
      refine ⟨by omega, ?_⟩
      rw [ite_eq_left (by omega), ite_eq_left hk]
      exact hf
    · rw [ite_eq_right h] at hb
      obtain ⟨⟨i', k₂⟩, hb₂, hp⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      obtain ⟨hk, hf⟩ : k₂ < r₂.fcount i' ∧ r₂.fwd i' k₂ = some j :=
        h₂.sound j (k' - r₁.bcount j) i' k₂ (by omega) hb₂
      refine ⟨show s₁ + k₂ < s₁ + r₂.fcount i' by omega, ?_⟩
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact hf
  complete i k j hk hf := by
    simp only [Rel.append] at hk hf ⊢
    by_cases h : k < s₁
    · rw [ite_eq_left h] at hf
      by_cases h' : k < r₁.fcount i
      · rw [ite_eq_left h'] at hf
        obtain ⟨k', hk', hb⟩ := h₁.complete i k j h' hf
        exact ⟨k', by omega, by rw [ite_eq_left hk']; exact hb⟩
      · rw [ite_eq_right h'] at hf
        cases hf
    · rw [ite_eq_right h] at hf
      obtain ⟨k', hk', hb⟩ := h₂.complete i (k - s₁) j (by omega) hf
      refine ⟨r₁.bcount j + k', by omega, ?_⟩
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hb]
      show some (i, s₁ + (k - s₁)) = some (i, k)
      rw [Nat.add_sub_cancel' (by omega)]
  inj j k₁ k₂ p hk₁ hk₂ hb₁ hb₂ := by
    simp only [Rel.append] at hk₁ hk₂ hb₁ hb₂
    obtain ⟨i, k⟩ := p
    by_cases h1 : k₁ < r₁.bcount j <;> by_cases h2 : k₂ < r₁.bcount j
    · rw [ite_eq_left h1] at hb₁
      rw [ite_eq_left h2] at hb₂
      exact h₁.inj j k₁ k₂ (i, k) h1 h2 hb₁ hb₂
    · -- a slot of the first relation is before `s₁`, one of the second is not
      rw [ite_eq_left h1] at hb₁
      rw [ite_eq_right h2] at hb₂
      obtain ⟨q, _, hp⟩ := Option.map_eq_some_iff.mp hb₂
      have hk := (h₁.sound j k₁ i k h1 hb₁).1
      have := hs i
      have e : s₁ + q.2 = k := congrArg Prod.snd hp
      omega
    · rw [ite_eq_right h1] at hb₁
      rw [ite_eq_left h2] at hb₂
      obtain ⟨q, _, hp⟩ := Option.map_eq_some_iff.mp hb₁
      have hk := (h₁.sound j k₂ i k h2 hb₂).1
      have := hs i
      have e : s₁ + q.2 = k := congrArg Prod.snd hp
      omega
    · rw [ite_eq_right h1] at hb₁
      rw [ite_eq_right h2] at hb₂
      obtain ⟨⟨a₁, b₁⟩, hq₁, hp₁⟩ := Option.map_eq_some_iff.mp hb₁
      obtain ⟨⟨a₂, b₂⟩, hq₂, hp₂⟩ := Option.map_eq_some_iff.mp hb₂
      obtain ⟨rfl, e₁⟩ := Prod.mk.inj hp₁
      obtain ⟨rfl, e₂⟩ := Prod.mk.inj hp₂
      have e : b₂ = b₁ := by omega
      subst e
      have := h₂.inj j _ _ (a₂, b₂) (by omega) (by omega) hq₁ hq₂
      omega

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **Two patterns side by side** (`Rel.append`): the slots of `p`, then the slots of `q`; backward, the slots
of `p` and then those of `q`, each position `i * s + k` of a pattern moved to the position of the slot among the
slots of both. -/
def AccessPattern.append (p q : AccessPattern S) : AccessPattern S where
  slots := p.slots + q.slots
  fcount i := .ibin .add (.litInt (p.slots : Int)) (q.fcount i)
  fwd i k :=
    .select (.icmp .lt k (.litInt (p.slots : Int)))
      (.select (.icmp .lt k ((p.fcount (Γ := [.int]) (.var .here)).inst (AccessPattern.arg1 i))) (p.fwd i k)
        (.litInt (-1)))
      ((q.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).inst
        (AccessPattern.arg2 i (.ibin .sub k (.litInt (p.slots : Int)))))
  bcount j := .ibin .add (p.bcount j) (q.bcount j)
  bwd j k :=
    .select (.icmp .lt k (p.bcount j))
      (slotPosE p.slots (p.slots + q.slots) 0 (p.bwd j k))
      (slotPosE q.slots (p.slots + q.slots) p.slots
        ((q.bwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).inst
          (AccessPattern.arg2 j (.ibin .sub k (p.bcount j)))))

/-- An expression with one local at an argument expression: its value at the value of the argument. -/
theorem AccessPattern.Lemmas.eval_inst_arg1 (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) (i : Expr S Γ .int)
    (e : Expr S [.int] .int) : (e.inst (AccessPattern.arg1 i)).eval c ρ = e.eval c (i.eval c ρ, ()) :=
  Expr.Lemmas.eval_inst (ρ := ((i.eval c ρ, ()) : Env R [.int])) (fun v => by
    rcases v with _ | v
    · rfl
    · exact nomatch v) e

/-- An expression with two locals at two argument expressions: its value at the values of the arguments. -/
theorem AccessPattern.Lemmas.eval_inst_arg2 (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) (i k : Expr S Γ .int)
    (e : Expr S [.int, .int] .int) :
    (e.inst (AccessPattern.arg2 i k)).eval c ρ = e.eval c (i.eval c ρ, k.eval c ρ, ()) :=
  Expr.Lemmas.eval_inst (ρ := ((i.eval c ρ, k.eval c ρ, ()) : Env R [.int, .int])) (fun v => by
    rcases v with _ | v
    · rfl
    rcases v with _ | v
    · rfl
    · exact nomatch v) e

/-- **Two patterns side by side compute the two relations side by side**, when each computes its own. -/
theorem AccessPattern.Lemmas.append_computes {I J : Type} {p q : AccessPattern S} {r₁ r₂ : Rel I J}
    {encI : I → Nat} {encJ : J → Nat} {c : Ctx R S} (hp : p.Computes r₁ encI encJ c)
    (hq : q.Computes r₂ encI encJ c) :
    (p.append q).Computes (Rel.append p.slots r₁ r₂) encI encJ c where
  transposed := Rel.Lemmas.append_transposed _ hp.transposed hq.transposed hp.fcount_le
  fcount_le i := Nat.add_le_add_left (hq.fcount_le i) _
  eval_fcount ρ ie i hi := by
    show (p.slots : Int) + (q.fcount ie).eval c ρ = ((p.slots + r₂.fcount i : Nat) : Int)
    rw [hq.eval_fcount ρ ie i hi, Int.natCast_add]
  eval_fwd ρ ie ke i k hi hk hlt := by
    have hlt' : k < p.slots + r₂.fcount i := hlt
    have hfc : (((p.fcount (Γ := [.int]) (.var .here)).inst (AccessPattern.arg1 ie)).eval c ρ : Int)
        = (r₁.fcount i : Int) :=
      (AccessPattern.Lemmas.eval_inst_arg1 c ρ ie _).trans
        (hp.eval_fcount (Γ := [.int]) ((ie.eval c ρ, ()) : Env R [.int]) (.var .here) i hi)
    have hfw : (((q.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).inst
        (AccessPattern.arg2 ie (.ibin .sub ke (.litInt (p.slots : Int))))).eval c ρ : Int)
        = Rel.encSrc encJ (r₂.fwd i (k - p.slots)) ∨ k < p.slots := by
      by_cases h : k < p.slots
      · exact .inr h
      · refine .inl ((AccessPattern.Lemmas.eval_inst_arg2 c ρ ie _ _).trans ?_)
        refine hq.eval_fwd (Γ := [.int, .int])
          ((ie.eval c ρ, (Expr.ibin .sub ke (.litInt (p.slots : Int))).eval c ρ, ()) : Env R [.int, .int])
          (.var .here) (.var (.there .here)) i (k - p.slots) hi ?_ (by omega)
        have e : (k : Int) - (p.slots : Int) = ((k - p.slots : Nat) : Int) := by omega
        exact (congrArg (fun z : Int => z - (p.slots : Int)) hk).trans e
    show (bif decide ((ke.eval c ρ : Int) < (p.slots : Int)) then
        (bif decide ((ke.eval c ρ : Int)
            < (((p.fcount (Γ := [.int]) (.var .here)).inst (AccessPattern.arg1 ie)).eval c ρ : Int))
          then (p.fwd ie ke).eval c ρ else -1)
      else ((q.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).inst
        (AccessPattern.arg2 ie (.ibin .sub ke (.litInt (p.slots : Int))))).eval c ρ)
      = Rel.encSrc encJ (if k < p.slots then (if k < r₁.fcount i then r₁.fwd i k else none)
          else r₂.fwd i (k - p.slots))
    rw [hk, hfc]
    by_cases h : k < p.slots
    · rw [ite_eq_left h, decide_eq_true (show (k : Int) < (p.slots : Int) by omega), Bool.cond_true]
      by_cases h' : k < r₁.fcount i
      · rw [ite_eq_left h', decide_eq_true (show (k : Int) < (r₁.fcount i : Int) by omega), Bool.cond_true]
        exact hp.eval_fwd ρ ie ke i k hi hk h'
      · rw [ite_eq_right h', decide_eq_false (show ¬ (k : Int) < (r₁.fcount i : Int) by omega), Bool.cond_false]
        rfl
    · rw [ite_eq_right h, decide_eq_false (show ¬ (k : Int) < (p.slots : Int) by omega), Bool.cond_false]
      exact hfw.resolve_right h
  eval_bcount ρ je j hj := by
    show (p.bcount je).eval c ρ + (q.bcount je).eval c ρ = ((r₁.bcount j + r₂.bcount j : Nat) : Int)
    rw [hp.eval_bcount ρ je j hj, hq.eval_bcount ρ je j hj, Int.natCast_add]
  eval_bwd ρ je ke j k' hj hk hlt := by
    have hlt' : k' < r₁.bcount j + r₂.bcount j := hlt
    have hbc : ((p.bcount je).eval c ρ : Int) = (r₁.bcount j : Int) := hp.eval_bcount ρ je j hj
    show (bif decide ((ke.eval c ρ : Int) < ((p.bcount je).eval c ρ : Int)) then
        (slotPosE p.slots (p.slots + q.slots) 0 (p.bwd je ke)).eval c ρ
      else (slotPosE q.slots (p.slots + q.slots) p.slots
        ((q.bwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).inst
          (AccessPattern.arg2 je (.ibin .sub ke (p.bcount je))))).eval c ρ)
      = Rel.encSlot encI (p.slots + q.slots) (if k' < r₁.bcount j then r₁.bwd j k'
          else (r₂.bwd j (k' - r₁.bcount j)).map fun a => (a.1, p.slots + a.2))
    rw [hk, hbc]
    by_cases h : k' < r₁.bcount j
    · rw [ite_eq_left h, decide_eq_true (show (k' : Int) < (r₁.bcount j : Int) by omega), Bool.cond_true]
      have hb := hp.eval_bwd ρ je ke j k' hj hk h
      cases hr : r₁.bwd j k' with
      | none =>
        rw [hr] at hb
        exact PatternKernel.Lemmas.eval_slotPosE_neg c ρ _ _ _ _ hb
      | some ik =>
        obtain ⟨i, k⟩ := ik
        rw [hr] at hb
        have hks := (hp.transposed.sound j k' i k h hr).1
        have := hp.fcount_le i
        exact PatternKernel.Lemmas.eval_slotPosE c ρ p.slots (p.slots + q.slots) 0 _ (encI i) k (by omega) hb
    · rw [ite_eq_right h, decide_eq_false (show ¬ (k' : Int) < (r₁.bcount j : Int) by omega), Bool.cond_false]
      have hb : ((q.bwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).inst
          (AccessPattern.arg2 je (.ibin .sub ke (p.bcount je)))).eval c ρ
          = Rel.encSlot encI q.slots (r₂.bwd j (k' - r₁.bcount j)) := by
        refine (AccessPattern.Lemmas.eval_inst_arg2 c ρ je _ _).trans ?_
        refine hq.eval_bwd (Γ := [.int, .int])
          ((je.eval c ρ, (Expr.ibin .sub ke (p.bcount je)).eval c ρ, ()) : Env R [.int, .int])
          (.var .here) (.var (.there .here)) j (k' - r₁.bcount j) hj ?_ (by omega)
        have e : (k' : Int) - (r₁.bcount j : Int) = ((k' - r₁.bcount j : Nat) : Int) := by omega
        exact (congrArg₂ (fun y z : Int => y - z) hk hbc).trans e
      cases hr : r₂.bwd j (k' - r₁.bcount j) with
      | none =>
        rw [hr] at hb
        exact PatternKernel.Lemmas.eval_slotPosE_neg c ρ _ _ _ _ hb
      | some ik =>
        obtain ⟨i, k⟩ := ik
        rw [hr] at hb
        have hks : k < r₂.fcount i := (hq.transposed.sound j (k' - r₁.bcount j) i k (by omega) hr).1
        have := hq.fcount_le i
        refine (PatternKernel.Lemmas.eval_slotPosE c ρ q.slots (p.slots + q.slots) p.slots _ (encI i) k
          (by omega) hb).trans ?_
        show _ = (((encI i * (p.slots + q.slots) + (p.slots + k) : Nat)) : Int)
        rw [Nat.add_assoc]

/-- **A slot of the first pattern, among the slots of both, has its value in the first**, when the number of
slots of the second is not negative. -/
theorem AccessPattern.Lemmas.slotVal_append_left (p q : AccessPattern S) (c : Ctx R S) (x : BufView R .real)
    (k : Nat) (hk : k < p.slots)
    (hf : (0 : Int) ≤ ((q.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int)) :
    (p.append q).slotVal c x k = p.slotVal c x k := by
  show (bif decide ((k : Int)
        < (p.slots : Int) + ((q.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int))
      then x.read (bif decide ((k : Int) < (p.slots : Int)) then
          (bif decide ((k : Int) < (((p.fcount (Γ := [.int]) (.var .here)).inst
              (AccessPattern.arg1 (.var .here))).eval c (((c.gid : Int), (k : Int), ()) : Env R [.int, .int]) : Int))
            then (p.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).eval c ((c.gid : Int), (k : Int), ())
            else -1)
        else _)
      else 0) = _
  rw [decide_eq_true (show (k : Int) < (p.slots : Int)
      + ((q.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int) by omega), Bool.cond_true,
    decide_eq_true (show (k : Int) < (p.slots : Int) by omega), Bool.cond_true,
    AccessPattern.Lemmas.eval_inst_arg1]
  show x.read (bif decide ((k : Int) < ((p.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int))
      then (p.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).eval c ((c.gid : Int), (k : Int), ())
      else -1)
    = (bif decide ((k : Int) < ((p.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int))
      then x.read ((p.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).eval c ((c.gid : Int), (k : Int), ()))
      else 0)
  cases decide ((k : Int) < ((p.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int)) with
  | true => rfl
  | false =>
    show x.read (-1) = 0
    unfold BufView.read
    exact ite_eq_right (by omega)

/-- **A slot of the second pattern, among the slots of both, has its value in the second.** -/
theorem AccessPattern.Lemmas.slotVal_append_right (p q : AccessPattern S) (c : Ctx R S) (x : BufView R .real)
    (k : Nat) : (p.append q).slotVal c x (p.slots + k) = q.slotVal c x k := by
  show (bif decide (((p.slots + k : Nat) : Int)
        < (p.slots : Int) + ((q.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int))
      then x.read (bif decide (((p.slots + k : Nat) : Int) < (p.slots : Int)) then _
        else ((q.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).inst
          (AccessPattern.arg2 (.var .here) (.ibin .sub (.var (.there .here)) (.litInt (p.slots : Int))))).eval c
            (((c.gid : Int), ((p.slots + k : Nat) : Int), ()) : Env R [.int, .int]))
      else 0)
    = (bif decide ((k : Int) < ((q.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int))
      then x.read ((q.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).eval c ((c.gid : Int), (k : Int), ()))
      else 0)
  rw [decide_eq_false (show ¬ ((p.slots + k : Nat) : Int) < (p.slots : Int) by omega), Bool.cond_false,
    AccessPattern.Lemmas.eval_inst_arg2]
  have e : ((p.slots + k : Nat) : Int) - (p.slots : Int) = (k : Int) := by omega
  have ed : decide (((p.slots + k : Nat) : Int)
      < (p.slots : Int) + ((q.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int))
      = decide ((k : Int) < ((q.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()) : Int)) := by
    rw [decide_eq_decide]
    omega
  rw [ed]
  show (bif _ then x.read ((q.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).eval c
    ((c.gid : Int), ((p.slots + k : Nat) : Int) - (p.slots : Int), ())) else 0) = _
  rw [e]

end NumLean.KernelLang
