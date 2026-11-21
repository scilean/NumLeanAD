import NumLeanADKernel.Fwd.Smooth

/-!
# Programs that are smooth on every input

`WKernel.SmoothFree k rules` is a proposition about the program alone: it has none of the operations that may
fail to have a derivative (`abs`, `sqrt`, `log`, a division, `min`, `max`, a comparison of reals), and every
primitive it calls with a rule has the proposition of its rule at all arguments (for `fma`: that the primitive is
the fused multiply-add, `rfl`). Such a program is smooth at every input and for every grid
(`WKernel.Lemmas.smooth_of_smoothFree`). The proposition is closed by the tactic `kernel_smooth_free`, which
walks the program.
-/

namespace KernelLang

open NumLean NumLean.Tensor

variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] {S : Sig} {Γ : List Ty}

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
      | some r => ∀ {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] (v : Env ℝ args), r.ok args ret f v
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

def WStmt.SmoothFree (rules : List PrimRule) : {d : Nat} → {Γ : List Ty} → WStmt S shared d Γ → Prop
  | _, _, .skip => True
  | _, _, .seq a b => a.SmoothFree rules ∧ b.SmoothFree rules
  | _, _, .step s => s.SmoothFree rules
  | _, _, .letMut e rest => e.SmoothFree rules ∧ rest.SmoothFree rules
  | _, _, .forRange lo hi body => lo.SmoothFree rules ∧ hi.SmoothFree rules ∧ body.SmoothFree rules

/-- **The program has no operation that may fail to have a derivative**, with the derivative rules `rules` of
its primitives. -/
def WKernel.SmoothFree (k : WKernel) (rules : List PrimRule := []) : Prop := k.body.SmoothFree rules

/-- Closes `k.SmoothFree rules` for a program `k` given by its definition: walks the program, and proves the
proposition of a rule at a call by `rfl`. -/
macro "kernel_smooth_free" : tactic =>
  `(tactic| repeat' (first | trivial | rfl | (refine Fin.cases ?_ ?_) | (exact fun i => Fin.elim0 i) | (intro _) |
    constructor))

theorem RUn.Lemmas.smoothAt_of_smoothFree {op : RUn} (h : op.smoothFree = true) (a : ℝ) : op.SmoothAt a := by
  cases op <;> trivial

theorem RBin.Lemmas.smoothAt_of_smoothFree {op : RBin} (h : op.smoothFree = true) (a b : ℝ) : op.SmoothAt a b := by
  cases op <;> trivial

theorem Expr.Lemmas.smooth_of_smoothFree (rules : List PrimRule) (c : Ctx ℝ S) (ρ : Env ℝ Γ) {τ : Ty}
    (e : Expr S Γ τ) (h : e.SmoothFree rules) : e.Smooth rules c ρ := by
  induction e with
  | var | param | gid | len | dim | odim | gaxis | litInt | litNat | litSci | litBool => trivial
  | load b i ih => exact ih h
  | loadv b n i ih => exact ih h
  | runa op a ih => exact ⟨ih h.1, RUn.Lemmas.smoothAt_of_smoothFree h.2 _⟩
  | rbin op a b iha ihb => exact ⟨iha h.1, ihb h.2.1, RBin.Lemmas.smoothAt_of_smoothFree h.2.2 _ _⟩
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
  | vuna op a ih => exact ⟨ih h.1, fun _ => RUn.Lemmas.smoothAt_of_smoothFree h.2 _⟩
  | vbin op a b iha ihb => exact ⟨iha h.1, ihb h.2.1, fun _ => RBin.Lemmas.smoothAt_of_smoothFree h.2.2 _ _⟩
  | comp a k iha ihk => exact ⟨iha h.1, ihk h.2⟩
  | call f xs ih =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun i => ih i (h1 i), ?_⟩
    cases hfind : PrimRule.find rules f.name with
    | none => rw [hfind] at h2; exact h2
    | some r => rw [hfind] at h2; exact h2 _
  | dot a b iha ihb => exact ⟨iha h.1, ihb h.2⟩

theorem Stmt.Lemmas.smooth_of_smoothFree (rules : List PrimRule) (c : Ctx ℝ S) {Γ : List Ty} (s : Stmt S Γ)
    (h : s.SmoothFree rules) : ∀ ρ : Env ℝ Γ, s.Smooth rules c ρ := by
  induction s with
  | skip => exact fun _ => trivial
  | seq a b iha ihb => exact fun ρ => ⟨iha h.1 ρ, ihb h.2 _⟩
  | assign v e => exact fun ρ => Expr.Lemmas.smooth_of_smoothFree rules c ρ e h
  | setComp v k e =>
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree rules c ρ k h.1, Expr.Lemmas.smooth_of_smoothFree rules c ρ e h.2⟩
  | letMut e rest ih => exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree rules c ρ e h.1, ih h.2 _⟩
  | ite k t e iht ihe =>
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree rules c ρ k h.1, fun _ => iht h.2.1 ρ, fun _ => ihe h.2.2 ρ⟩
  | forRange lo hi body ih =>
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree rules c ρ lo h.1,
      Expr.Lemmas.smooth_of_smoothFree rules c ρ hi h.2.1, fun _ _ => ih h.2.2 _⟩
  | store b i e =>
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree rules c ρ i h.1, Expr.Lemmas.smooth_of_smoothFree rules c ρ e h.2⟩

theorem WStmt.Lemmas.smooth_of_smoothFree (rules : List PrimRule) (lsize : Nat) (params : Env ℝ S.params)
    (bufs : Bufs ℝ S.bufs) (g : Nat) {d : Nat} {Γ : List Ty} (w : WStmt S shared d Γ) (h : w.SmoothFree rules) :
    ∀ (δ : Env ℝ (counters d)) (st : WState ℝ shared S.outs lsize Γ),
      w.Smooth rules lsize params bufs g δ st := by
  induction w with
  | skip => exact fun _ _ => trivial
  | seq a b iha ihb => exact fun δ st => ⟨iha h.1 δ st, ihb h.2 δ _⟩
  | step s => exact fun δ st lid => Stmt.Lemmas.smooth_of_smoothFree rules _ s h _
  | letMut e rest ih =>
    exact fun δ st => ⟨fun lid => Expr.Lemmas.smooth_of_smoothFree rules _ _ e h.1, ih h.2 δ _⟩
  | forRange lo hi body ih =>
    exact fun δ st => ⟨Expr.Lemmas.smooth_of_smoothFree rules _ _ lo h.1,
      Expr.Lemmas.smooth_of_smoothFree rules _ _ hi h.2.1, fun _ _ => ih h.2.2 _ _⟩

/-- **A program without the operations that may fail to have a derivative is smooth at every input.** -/
theorem WKernel.Lemmas.smooth_of_smoothFree (k : WKernel) (rules : List PrimRule) (h : k.SmoothFree rules)
    (params : Env ℝ k.sig.params) (bufs : Bufs ℝ k.sig.bufs) (gdims : List Nat) : k.Smooth params bufs gdims rules :=
  fun g _ => WStmt.Lemmas.smooth_of_smoothFree (S := k.asig) rules _ _ _ g k.body h _ _

end KernelLang
