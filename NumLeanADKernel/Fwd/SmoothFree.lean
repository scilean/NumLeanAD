/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public import NumLeanADKernel.Fwd.Smooth

/-!
# Programs that are smooth on every input

`Kernel.SmoothFree k rules` is a proposition about the program alone: it has none of the operations that may
fail to have a derivative (`abs`, `sqrt`, `log`, a division, `min`, `max`, a comparison of reals), and every
primitive it calls with a rule has the proposition of its rule at all arguments (for `fma`: that the primitive is
the fused multiply-add, `rfl`). Such a program is smooth at every input and for every grid
(`Kernel.Lemmas.smooth_of_smoothFree`). The proposition is closed by the tactic `kernel_smooth_free`, which
walks the program.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}

/-- The unary operation has a derivative everywhere. -/
def RUn.smoothFree : RUn → Bool
  | .abs | .sqrt | .log => false
  | _ => true

/-- The binary operation has a derivative everywhere. -/
def RBin.smoothFree : RBin → Bool
  | .div | .min | .max => false
  | _ => true

/-- The expression has no operation that may fail to have a derivative. -/
def Expr.SmoothFree (rules : List PrimRule) : {τ : Ty} → Expr S Γ τ → Prop
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _
  | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => True
  | _, .load _ i => i.SmoothFree rules
  | _, .loadv _ _ i => i.SmoothFree rules
  | _, .runa op a => a.SmoothFree rules ∧ op.smoothFree = true
  | _, .rbin op a b => a.SmoothFree rules ∧ b.SmoothFree rules ∧ op.smoothFree = true
  | _, .ineg a => a.SmoothFree rules
  | _, .ibin _ a b => a.SmoothFree rules ∧ b.SmoothFree rules
  | _, .rcmp _ _ _ => False
  | _, .icmp _ a b => a.SmoothFree rules ∧ b.SmoothFree rules
  | _, .not a => a.SmoothFree rules
  | _, .and a b => a.SmoothFree rules ∧ b.SmoothFree rules
  | _, .or a b => a.SmoothFree rules ∧ b.SmoothFree rules
  | _, .select k a b => k.SmoothFree rules ∧ a.SmoothFree rules ∧ b.SmoothFree rules
  | _, .toReal a => a.SmoothFree rules
  | _, .vofFn f => ∀ j, (f j).SmoothFree rules
  | _, .vconst a => a.SmoothFree rules
  | _, .vuna op a => a.SmoothFree rules ∧ op.smoothFree = true
  | _, .vbin op a b => a.SmoothFree rules ∧ b.SmoothFree rules ∧ op.smoothFree = true
  | _, .comp a k => a.SmoothFree rules ∧ k.SmoothFree rules
  | _, .call (args := args) (ret := ret) f xs =>
    (∀ i, (xs i).SmoothFree rules) ∧
      match PrimRule.find rules f.name with
      | some r =>
        ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (v : Env R args),
          r.ok args ret f v
      | none => ∀ i : Fin args.length, (args.get i).isDiff = false
  | _, .dot a b => a.SmoothFree rules ∧ b.SmoothFree rules

def Stmt.SmoothFree (rules : List PrimRule) : {Γ : List Ty} → Stmt S Γ → Prop
  | _, .skip => True
  | _, .seq a b => a.SmoothFree rules ∧ b.SmoothFree rules
  | _, .assign _ e => e.SmoothFree rules
  | _, .setComp _ k e => k.SmoothFree rules ∧ e.SmoothFree rules
  | _, .letMut e rest => e.SmoothFree rules ∧ rest.SmoothFree rules
  | _, .ite k t e => k.SmoothFree rules ∧ t.SmoothFree rules ∧ e.SmoothFree rules
  | _, .forRange lo hi body => lo.SmoothFree rules ∧ hi.SmoothFree rules ∧ body.SmoothFree rules
  | _, .store _ i e => i.SmoothFree rules ∧ e.SmoothFree rules

variable {shared : List Ty}

def Prog.SmoothFree (rules : List PrimRule) : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Prop
  | _, _, .skip => True
  | _, _, .seq a b => a.SmoothFree rules ∧ b.SmoothFree rules
  | _, _, .step s => s.SmoothFree rules
  | _, _, .letMut e rest => e.SmoothFree rules ∧ rest.SmoothFree rules
  | _, _, .forRange lo hi body => lo.SmoothFree rules ∧ hi.SmoothFree rules ∧ body.SmoothFree rules

/-- **The program has no operation that may fail to have a derivative**, with the derivative rules `rules` of
its primitives. -/
def Kernel.SmoothFree (k : Kernel) (rules : List PrimRule := []) : Prop := k.body.SmoothFree rules

/-- Closes `k.SmoothFree rules` for a program `k` given by its definition: walks the program, and proves the
proposition of a rule at a call by `rfl`. -/
macro "kernel_smooth_free" : tactic =>
  `(tactic| repeat' (first | trivial | rfl | (refine Fin.cases ?_ ?_) | (exact fun i => Fin.elim0 i) | (intro _) |
    constructor))

open Lean Lean.Elab Lean.Elab.Tactic Lean.Meta in
/-- Closes a goal `a = b` by `rfl` checked by the kernel only. For `k.Closed pa ba rules = true`, a check of the
program that the elaborator is slow to evaluate (the analysis of the active variables is run again at every
declaration; the kernel shares it). -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← g.getType'
  let some (_, lhs, _) := t.eq? | throwError "kernel_rfl: the goal is not an equation"
  g.assign (← mkEqRefl lhs)
  replaceMainGoal []

theorem RUn.Lemmas.smoothAt_of_smoothFree {op : RUn} (h : op.smoothFree = true) (a : R) : op.SmoothAt a := by
  cases op <;> trivial

theorem RBin.Lemmas.smoothAt_of_smoothFree {op : RBin} (h : op.smoothFree = true) (a b : R) : op.SmoothAt a b := by
  cases op <;> trivial

variable {S' : Sig} {Γ' : List Ty}

theorem Expr.Lemmas.smooth_of_smoothFree (σ : SMap S S') (m : VMap Γ Γ') (c : Ctx R S) (ρ : Env R Γ) {τ : Ty}
    (e : Expr S Γ τ) (h : e.SmoothFree σ.rules) : e.Smooth σ m c ρ := by
  induction e with
  | var | param | gid | len | dim | odim | gaxis | litInt | litNat | litSci | litBool => trivial
  | load b i ih => exact ih h
  | loadv b n i ih => exact ih h
  | runa op a ih => exact ⟨ih h.1, fun _ => RUn.Lemmas.smoothAt_of_smoothFree h.2 _⟩
  | rbin op a b iha ihb => exact ⟨iha h.1, ihb h.2.1, fun _ => RBin.Lemmas.smoothAt_of_smoothFree h.2.2 _ _⟩
  | ineg a ih => exact ih h
  | ibin op a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | rcmp op a b => exact h.elim
  | icmp op a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | not a ih => exact ih h
  | and a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | select k a b ihk iha ihb => exact ⟨ihk h.1, fun _ => iha h.2.1, fun _ => ihb h.2.2⟩
  | toReal a ih => exact ih h
  | vofFn f ih => exact fun j => ih j (h j)
  | vconst a ih => exact ih h
  | vuna op a ih => exact ⟨ih h.1, fun _ _ => RUn.Lemmas.smoothAt_of_smoothFree h.2 _⟩
  | vbin op a b iha ihb => exact ⟨iha h.1, ihb h.2.1, fun _ _ => RBin.Lemmas.smoothAt_of_smoothFree h.2.2 _ _⟩
  | comp a k iha ihk => exact ⟨iha h.1, ihk h.2⟩
  | @call args ret f xs ih =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun i => ih i (h1 i), fun hact => ?_⟩
    cases hfind : PrimRule.find σ.rules f.name with
    | none =>
      rw [hfind] at h2
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hact
      obtain ⟨i, hi, -⟩ := hact
      rw [h2 i] at hi
      cases hi
    | some r => rw [hfind] at h2; exact h2 _
  | dot a b iha ihb => exact ⟨iha h.1, ihb h.2⟩

theorem Stmt.Lemmas.smooth_of_smoothFree (σ : SMap S S') (acts : Nat → Bool) (c : Ctx R S) {Γ : List Ty}
    (s : Stmt S Γ) (h : s.SmoothFree σ.rules) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ') (ρ : Env R Γ), s.Smooth σ acts c m ρ := by
  induction s with
  | skip => exact fun _ _ => trivial
  | seq a b iha ihb => exact fun m ρ => ⟨iha h.1 m ρ, ihb h.2 m _⟩
  | assign v e => exact fun m ρ => Expr.Lemmas.smooth_of_smoothFree σ m c ρ e h
  | setComp v k e =>
    exact fun m ρ => ⟨Expr.Lemmas.smooth_of_smoothFree σ m c ρ k h.1, Expr.Lemmas.smooth_of_smoothFree σ m c ρ e h.2⟩
  | @letMut Γ τ e rest ih =>
    intro Γ' m ρ
    refine ⟨Expr.Lemmas.smooth_of_smoothFree σ m c ρ e h.1, ?_⟩
    cases (τ.isDiff && acts Γ.length)
    · exact ih h.2 _ _
    · exact ih h.2 _ _
  | ite k t e iht ihe =>
    exact fun m ρ => ⟨Expr.Lemmas.smooth_of_smoothFree σ m c ρ k h.1, fun _ => iht h.2.1 m ρ, fun _ => ihe h.2.2 m ρ⟩
  | forRange lo hi body ih =>
    exact fun m ρ => ⟨Expr.Lemmas.smooth_of_smoothFree σ m c ρ lo h.1,
      Expr.Lemmas.smooth_of_smoothFree σ m c ρ hi h.2.1, fun _ _ => ih h.2.2 _ _⟩
  | store b i e =>
    exact fun m ρ => ⟨Expr.Lemmas.smooth_of_smoothFree σ m c ρ i h.1, Expr.Lemmas.smooth_of_smoothFree σ m c ρ e h.2⟩

variable {shared' : List Ty}

theorem Prog.Lemmas.smooth_of_smoothFree (σ : SMap S S') (acts : Nat → Bool) (sh : VMap shared shared') (groupSize : Nat)
    (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty}
    (w : Prog S shared d Γ)
    (h : w.SmoothFree σ.rules) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ') (δ : Env R (counters d)) (st : GroupState R shared S.outs groupSize Γ),
      w.Smooth σ acts sh groupSize gdims params bufs g m δ st := by
  induction w with
  | skip => exact fun _ _ _ => trivial
  | seq a b iha ihb => exact fun m δ st => ⟨iha h.1 m δ st, ihb h.2 m δ _⟩
  | @step d Γ s => exact fun m δ st lid => Stmt.Lemmas.smooth_of_smoothFree (σ.work sh d) acts _ s h m _
  | @letMut d Γ τ e rest ih =>
    intro Γ' m δ st
    refine ⟨fun lid => Expr.Lemmas.smooth_of_smoothFree (σ.work sh d) m _ _ e h.1, ?_⟩
    cases (τ.isDiff && acts Γ.length)
    · exact ih h.2 _ δ _
    · exact ih h.2 _ δ _
  | @forRange d Γ lo hi body ih =>
    exact fun m δ st => ⟨Expr.Lemmas.smooth_of_smoothFree (σ.uniform d) VMap.id _ _ lo h.1,
      Expr.Lemmas.smooth_of_smoothFree (σ.uniform d) VMap.id _ _ hi h.2.1, fun _ _ => ih h.2.2 m _ _⟩

/-- **A program without the operations that may fail to have a derivative is smooth at every input**, whatever
is differentiated and whichever variables are active. -/
theorem Kernel.Lemmas.smooth_of_smoothFree (k : Kernel) (rules : List PrimRule) (h : k.SmoothFree rules)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (pa ba : List Bool)
    (acts : Nat → Bool := k.activity pa ba rules) : k.Smooth params bufs gdims pa ba rules acts :=
  fun g _ => Prog.Lemmas.smooth_of_smoothFree (k.amap pa ba rules) acts _ _ _ _ _ g k.body h _ _ _

/-! ### The check that knows what is differentiated

`Kernel.smoothCheck k pa ba rules acts` is a check of the program for given flags: an operation that may fail to
have a derivative is allowed **when its operands are not active** (for a division: when its divisor is not,
`RBin.asks`). So a comparison of geometry, a division by a parameter or by data that is not differentiated, a
square root of a constant pass. It is a `Bool`, evaluated by `kernel_rfl`.
A call of a primitive with an active argument passes when its rule accepts the primitive at all values
(`PrimRule.total`: the operations of NumLean's library with a derivative everywhere, `fma` and `tanh`); for
another primitive, `Kernel.SmoothFree`. -/

def Expr.smoothCheck (σ : SMap S S') (m : VMap Γ Γ') : {τ : Ty} → Expr S Γ τ → Bool
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _
  | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => true
  | _, .load _ i => i.smoothCheck σ m
  | _, .loadv _ _ i => i.smoothCheck σ m
  | _, .runa op a => a.smoothCheck σ m && (!a.active σ m || op.smoothFree)
  | _, .rbin op a b =>
    a.smoothCheck σ m && b.smoothCheck σ m && (!op.asks (a.active σ m) (b.active σ m) || op.smoothFree)
  | _, .ineg a => a.smoothCheck σ m
  | _, .ibin _ a b => a.smoothCheck σ m && b.smoothCheck σ m
  | _, .rcmp _ a b => a.smoothCheck σ m && b.smoothCheck σ m && !(a.active σ m || b.active σ m)
  | _, .icmp _ a b => a.smoothCheck σ m && b.smoothCheck σ m
  | _, .not a => a.smoothCheck σ m
  | _, .and a b => a.smoothCheck σ m && b.smoothCheck σ m
  | _, .or a b => a.smoothCheck σ m && b.smoothCheck σ m
  | _, .select k a b => k.smoothCheck σ m && a.smoothCheck σ m && b.smoothCheck σ m
  | _, .toReal a => a.smoothCheck σ m
  | _, .vofFn f => (List.finRange _).all fun j => (f j).smoothCheck σ m
  | _, .vconst a => a.smoothCheck σ m
  | _, .vuna op a => a.smoothCheck σ m && (!a.active σ m || op.smoothFree)
  | _, .vbin op a b =>
    a.smoothCheck σ m && b.smoothCheck σ m && (!op.asks (a.active σ m) (b.active σ m) || op.smoothFree)
  | _, .comp a k => a.smoothCheck σ m && k.smoothCheck σ m
  | _, .call (args := args) (ret := ret) f xs =>
    ((List.finRange _).all fun i => (xs i).smoothCheck σ m) &&
      (!((List.finRange _).any fun i => (args.get i).isDiff && (xs i).active σ m) ||
        match PrimRule.find σ.rules f.name with
        | some r => r.total args ret f
        | none => false)
  | _, .dot a b => a.smoothCheck σ m && b.smoothCheck σ m

def Stmt.smoothCheck (σ : SMap S S') (acts : Nat → Bool) : {Γ Γ' : List Ty} → VMap Γ Γ' → Stmt S Γ → Bool
  | _, _, _, .skip => true
  | _, _, m, .seq a b => a.smoothCheck σ acts m && b.smoothCheck σ acts m
  | _, _, m, .assign _ e => e.smoothCheck σ m
  | _, _, m, .setComp _ k e => k.smoothCheck σ m && e.smoothCheck σ m
  | Γ, _, m, .letMut (τ := τ) e rest =>
    e.smoothCheck σ m &&
      match τ.isDiff && acts Γ.length with
      | true => rest.smoothCheck σ acts (m.dual τ)
      | false => rest.smoothCheck σ acts (m.keep τ)
  | _, _, m, .ite k t e => k.smoothCheck σ m && t.smoothCheck σ acts m && e.smoothCheck σ acts m
  | _, _, m, .forRange lo hi body =>
    lo.smoothCheck σ m && hi.smoothCheck σ m && body.smoothCheck σ acts (m.keep .int)
  | _, _, m, .store _ i e => i.smoothCheck σ m && e.smoothCheck σ m

def Prog.smoothCheck (σ : SMap S S') (acts : Nat → Bool) (sh : VMap shared shared') :
    {d : Nat} → {Γ Γ' : List Ty} → VMap Γ Γ' → Prog S shared d Γ → Bool
  | _, _, _, _, .skip => true
  | _, _, _, m, .seq a b => a.smoothCheck σ acts sh m && b.smoothCheck σ acts sh m
  | d, _, _, m, .step s => s.smoothCheck (σ.work sh d) acts m
  | d, Γ, _, m, .letMut (τ := τ) e rest =>
    e.smoothCheck (σ.work sh d) m &&
      match τ.isDiff && acts Γ.length with
      | true => rest.smoothCheck σ acts sh (m.dual τ)
      | false => rest.smoothCheck σ acts sh (m.keep τ)
  | d, _, _, m, .forRange lo hi body =>
    lo.smoothCheck (σ.uniform d) VMap.id && hi.smoothCheck (σ.uniform d) VMap.id && body.smoothCheck σ acts sh m

/-- **The program is smooth for these flags, by a check**: every operation that may fail to have a derivative
has operands that are not active. -/
def Kernel.smoothCheck (k : Kernel) (pa ba : List Bool := []) (rules : List PrimRule := [])
    (acts : Nat → Bool := k.activity pa ba rules) : Bool :=
  k.body.smoothCheck (k.amap pa ba rules) acts (VMap.ofMask allActive k.shared) VMap.id

theorem RUn.Lemmas.smoothAt_of_check {op : RUn} {b : Bool} (h : (!b || op.smoothFree) = true) (hb : b = true)
    (a : R) : op.SmoothAt a := by
  subst hb
  exact RUn.Lemmas.smoothAt_of_smoothFree (by simpa using h) a

theorem RBin.Lemmas.smoothAt_of_check {op : RBin} {b : Bool} (h : (!b || op.smoothFree) = true) (hb : b = true)
    (x y : R) : op.SmoothAt x y := by
  subst hb
  exact RBin.Lemmas.smoothAt_of_smoothFree (by simpa using h) x y

theorem Expr.Lemmas.smooth_of_smoothCheck (σ : SMap S S') (m : VMap Γ Γ') (c : Ctx R S) (ρ : Env R Γ) {τ : Ty}
    (e : Expr S Γ τ) (h : e.smoothCheck σ m = true) : e.Smooth σ m c ρ := by
  induction e with
  | var | param | gid | len | dim | odim | gaxis | litInt | litNat | litSci | litBool => trivial
  | load b i ih => exact ih h
  | loadv b n i ih => exact ih h
  | runa op a ih =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨ih h.1, fun hb => RUn.Lemmas.smoothAt_of_check h.2 hb _⟩
  | rbin op a b iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1.1, ihb h.1.2, fun hb => RBin.Lemmas.smoothAt_of_check h.2 hb _ _⟩
  | ineg a ih => exact ih h
  | ibin op a b iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | rcmp op a b iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨iha h.1.1, ihb h.1.2, fun hb => by rw [h.2] at hb; cases hb⟩
  | icmp op a b iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | not a ih => exact ih h
  | and a b iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | select k a b ihk iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨ihk h.1.1, fun _ => iha h.1.2, fun _ => ihb h.2⟩
  | toReal a ih => exact ih h
  | vofFn f ih =>
    simp only [Expr.smoothCheck, List.all_eq_true] at h
    exact fun j => ih j (h j (List.mem_finRange j))
  | vconst a ih => exact ih h
  | vuna op a ih =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨ih h.1, fun hb _ => RUn.Lemmas.smoothAt_of_check h.2 hb _⟩
  | vbin op a b iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1.1, ihb h.1.2, fun hb _ => RBin.Lemmas.smoothAt_of_check h.2 hb _ _⟩
  | comp a k iha ihk =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihk h.2⟩
  | call f xs ih =>
    simp only [Expr.smoothCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨fun i => ih i (h.1 i (List.mem_finRange i)), fun hb => ?_⟩
    rcases h.2 with h2 | h2
    · rw [h2] at hb; cases hb
    · cases hr : PrimRule.find σ.rules f.name with
      | none => rw [hr] at h2; cases h2
      | some r =>
        rw [hr] at h2
        exact r.total_ok (R := R) (Rt := Rt) _ _ _ h2 _
  | dot a b iha ihb =>
    simp only [Expr.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩

theorem Stmt.Lemmas.smooth_of_smoothCheck (σ : SMap S S') (acts : Nat → Bool) (c : Ctx R S) {Γ : List Ty}
    (s : Stmt S Γ) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ'), s.smoothCheck σ acts m = true → ∀ ρ : Env R Γ, s.Smooth σ acts c m ρ := by
  induction s with
  | skip => exact fun _ _ _ => trivial
  | seq a b iha ihb =>
    intro Γ' m h ρ
    simp only [Stmt.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha m h.1 ρ, ihb m h.2 _⟩
  | assign v e => exact fun m h ρ => Expr.Lemmas.smooth_of_smoothCheck σ m c ρ e h
  | setComp v k e =>
    intro Γ' m h ρ
    simp only [Stmt.smoothCheck, Bool.and_eq_true] at h
    exact ⟨Expr.Lemmas.smooth_of_smoothCheck σ m c ρ k h.1, Expr.Lemmas.smooth_of_smoothCheck σ m c ρ e h.2⟩
  | @letMut Γ τ e rest ih =>
    intro Γ' m h ρ
    simp only [Stmt.smoothCheck, Bool.and_eq_true] at h
    refine ⟨Expr.Lemmas.smooth_of_smoothCheck σ m c ρ e h.1, ?_⟩
    have h2 := h.2
    cases hD : (τ.isDiff && acts Γ.length) <;> rw [hD] at h2 <;> exact ih _ h2 _
  | ite k t e iht ihe =>
    intro Γ' m h ρ
    simp only [Stmt.smoothCheck, Bool.and_eq_true] at h
    exact ⟨Expr.Lemmas.smooth_of_smoothCheck σ m c ρ k h.1.1, fun _ => iht m h.1.2 ρ, fun _ => ihe m h.2 ρ⟩
  | forRange lo hi body ih =>
    intro Γ' m h ρ
    simp only [Stmt.smoothCheck, Bool.and_eq_true] at h
    exact ⟨Expr.Lemmas.smooth_of_smoothCheck σ m c ρ lo h.1.1, Expr.Lemmas.smooth_of_smoothCheck σ m c ρ hi h.1.2,
      fun _ _ => ih _ h.2 _⟩
  | store b i e =>
    intro Γ' m h ρ
    simp only [Stmt.smoothCheck, Bool.and_eq_true] at h
    exact ⟨Expr.Lemmas.smooth_of_smoothCheck σ m c ρ i h.1, Expr.Lemmas.smooth_of_smoothCheck σ m c ρ e h.2⟩

theorem Prog.Lemmas.smooth_of_smoothCheck (σ : SMap S S') (acts : Nat → Bool) (sh : VMap shared shared')
    (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty}
    (w : Prog S shared d Γ) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ'), w.smoothCheck σ acts sh m = true →
      ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs groupSize Γ),
        w.Smooth σ acts sh groupSize gdims params bufs g m δ st := by
  induction w with
  | skip => exact fun _ _ _ _ => trivial
  | seq a b iha ihb =>
    intro Γ' m h δ st
    simp only [Prog.smoothCheck, Bool.and_eq_true] at h
    exact ⟨iha m h.1 δ st, ihb m h.2 δ _⟩
  | @step d Γ s => exact fun m h δ st lid => Stmt.Lemmas.smooth_of_smoothCheck (σ.work sh d) acts _ s m h _
  | @letMut d Γ τ e rest ih =>
    intro Γ' m h δ st
    simp only [Prog.smoothCheck, Bool.and_eq_true] at h
    refine ⟨fun lid => Expr.Lemmas.smooth_of_smoothCheck (σ.work sh d) m _ _ e h.1, ?_⟩
    have h2 := h.2
    cases hD : (τ.isDiff && acts Γ.length) <;> rw [hD] at h2 <;> exact ih _ h2 δ _
  | @forRange d Γ lo hi body ih =>
    intro Γ' m h δ st
    simp only [Prog.smoothCheck, Bool.and_eq_true] at h
    exact ⟨Expr.Lemmas.smooth_of_smoothCheck (σ.uniform d) VMap.id _ _ lo h.1.1,
      Expr.Lemmas.smooth_of_smoothCheck (σ.uniform d) VMap.id _ _ hi h.1.2, fun _ _ => ih m h.2 _ _⟩

/-- **A program that passes the check for the flags is smooth at every input**, for these flags. -/
theorem Kernel.Lemmas.smooth_of_smoothCheck (k : Kernel) (pa ba : List Bool) (rules : List PrimRule)
    (acts : Nat → Bool) (h : k.smoothCheck pa ba rules acts = true) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) : k.Smooth params bufs gdims pa ba rules acts :=
  fun g _ => Prog.Lemmas.smooth_of_smoothCheck (k.amap pa ba rules) acts _ _ _ _ _ g k.body _ h _ _

end NumLean.KernelLang
