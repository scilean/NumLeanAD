import NumLeanADKernel.Fwd.Smooth

/-!
# Programs that are smooth on every input

`WKernel.smoothFree k` is a check of the program alone: it has none of the operations that may fail to have a
derivative (`abs`, `sqrt`, `log`, a division, `min`, `max`, a comparison of reals, a call of a primitive with real
arguments). Such a program is smooth at every input and for every grid (`WKernel.Lemmas.smooth_of_smoothFree`), so
for it the proposition `WKernel.Smooth` is discharged by evaluating the check: `by decide` or `rfl`.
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
def Expr.smoothFree : {τ : Ty} → Expr S Γ τ → Bool
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _
  | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => true
  | _, .load _ i => i.smoothFree
  | _, .loadv _ _ i => i.smoothFree
  | _, .runa op a => a.smoothFree && op.smoothFree
  | _, .rbin op a b => a.smoothFree && b.smoothFree && op.smoothFree
  | _, .ineg a => a.smoothFree
  | _, .ibin _ a b => a.smoothFree && b.smoothFree
  | _, .rcmp _ _ _ => false
  | _, .icmp _ a b => a.smoothFree && b.smoothFree
  | _, .not a => a.smoothFree
  | _, .and a b => a.smoothFree && b.smoothFree
  | _, .or a b => a.smoothFree && b.smoothFree
  | _, .select k a b => k.smoothFree && a.smoothFree && b.smoothFree
  | _, .toReal a => a.smoothFree
  | _, .vofFn f => (List.finRange _).all fun j => (f j).smoothFree
  | _, .vconst a => a.smoothFree
  | _, .vuna op a => a.smoothFree && op.smoothFree
  | _, .vbin op a b => a.smoothFree && b.smoothFree && op.smoothFree
  | _, .comp a k => a.smoothFree && k.smoothFree
  | _, .call (args := args) _ xs =>
    ((List.finRange _).all fun i => (xs i).smoothFree) && args.all fun τ => !τ.isDiff
  | _, .dot a b => a.smoothFree && b.smoothFree

def Stmt.smoothFree : {Γ : List Ty} → Stmt S Γ → Bool
  | _, .skip => true
  | _, .seq a b => a.smoothFree && b.smoothFree
  | _, .assign _ e => e.smoothFree
  | _, .setComp _ k e => k.smoothFree && e.smoothFree
  | _, .letMut e rest => e.smoothFree && rest.smoothFree
  | _, .ite k t e => k.smoothFree && t.smoothFree && e.smoothFree
  | _, .forRange lo hi body => lo.smoothFree && hi.smoothFree && body.smoothFree
  | _, .store _ i e => i.smoothFree && e.smoothFree

variable {shared : List Ty}

def WStmt.smoothFree : {d : Nat} → {Γ : List Ty} → WStmt S shared d Γ → Bool
  | _, _, .skip => true
  | _, _, .seq a b => a.smoothFree && b.smoothFree
  | _, _, .step s => s.smoothFree
  | _, _, .letMut e rest => e.smoothFree && rest.smoothFree
  | _, _, .forRange lo hi body => lo.smoothFree && hi.smoothFree && body.smoothFree

/-- **The program has no operation that may fail to have a derivative.** -/
def WKernel.smoothFree (k : WKernel) : Bool := k.body.smoothFree

theorem RUn.Lemmas.smoothAt_of_smoothFree {op : RUn} (h : op.smoothFree = true) (a : ℝ) : op.SmoothAt a := by
  cases op <;> trivial

theorem RBin.Lemmas.smoothAt_of_smoothFree {op : RBin} (h : op.smoothFree = true) (a b : ℝ) : op.SmoothAt a b := by
  cases op <;> trivial

theorem Expr.Lemmas.smooth_of_smoothFree (c : Ctx ℝ S) (ρ : Env ℝ Γ) {τ : Ty} (e : Expr S Γ τ)
    (h : e.smoothFree = true) : e.Smooth c ρ := by
  induction e with
  | var | param | gid | len | dim | odim | gaxis | litInt | litNat | litSci | litBool => trivial
  | load b i ih => exact ih h
  | loadv b n i ih => exact ih h
  | runa op a ih =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨ih h.1, RUn.Lemmas.smoothAt_of_smoothFree h.2 _⟩
  | rbin op a b iha ihb =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨iha h.1.1, ihb h.1.2, RBin.Lemmas.smoothAt_of_smoothFree h.2 _ _⟩
  | ineg a ih => exact ih h
  | ibin op a b iha ihb =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | rcmp op a b => simp [Expr.smoothFree] at h
  | icmp op a b iha ihb =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | not a ih => exact ih h
  | and a b iha ihb =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | select k a b ihk iha ihb =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨ihk h.1.1, fun _ => iha h.1.2, fun _ => ihb h.2⟩
  | toReal a ih => exact ih h
  | vofFn f ih =>
    simp only [Expr.smoothFree, List.all_eq_true] at h
    exact fun j => ih j (h j (List.mem_finRange j))
  | vconst a ih => exact ih h
  | vuna op a ih =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨ih h.1, fun _ => RUn.Lemmas.smoothAt_of_smoothFree h.2 _⟩
  | vbin op a b iha ihb =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨iha h.1.1, ihb h.1.2, fun _ => RBin.Lemmas.smoothAt_of_smoothFree h.2 _ _⟩
  | comp a k iha ihk =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihk h.2⟩
  | call f xs ih =>
    simp only [Expr.smoothFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun i => ih i (h.1 i (List.mem_finRange i)), fun i => h.2 _ (List.get_mem _ i)⟩
  | dot a b iha ihb =>
    simp only [Expr.smoothFree, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩

theorem Stmt.Lemmas.smooth_of_smoothFree (c : Ctx ℝ S) {Γ : List Ty} (s : Stmt S Γ) (h : s.smoothFree = true) :
    ∀ ρ : Env ℝ Γ, s.Smooth c ρ := by
  induction s with
  | skip => exact fun _ => trivial
  | seq a b iha ihb =>
    simp only [Stmt.smoothFree, Bool.and_eq_true] at h
    exact fun ρ => ⟨iha h.1 ρ, ihb h.2 _⟩
  | assign v e => exact fun ρ => Expr.Lemmas.smooth_of_smoothFree c ρ e h
  | setComp v k e =>
    simp only [Stmt.smoothFree, Bool.and_eq_true] at h
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree c ρ k h.1, Expr.Lemmas.smooth_of_smoothFree c ρ e h.2⟩
  | letMut e rest ih =>
    simp only [Stmt.smoothFree, Bool.and_eq_true] at h
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree c ρ e h.1, ih h.2 _⟩
  | ite k t e iht ihe =>
    simp only [Stmt.smoothFree, Bool.and_eq_true] at h
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree c ρ k h.1.1, fun _ => iht h.1.2 ρ, fun _ => ihe h.2 ρ⟩
  | forRange lo hi body ih =>
    simp only [Stmt.smoothFree, Bool.and_eq_true] at h
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree c ρ lo h.1.1, Expr.Lemmas.smooth_of_smoothFree c ρ hi h.1.2,
      fun _ _ => ih h.2 _⟩
  | store b i e =>
    simp only [Stmt.smoothFree, Bool.and_eq_true] at h
    exact fun ρ => ⟨Expr.Lemmas.smooth_of_smoothFree c ρ i h.1, Expr.Lemmas.smooth_of_smoothFree c ρ e h.2⟩

theorem WStmt.Lemmas.smooth_of_smoothFree (lsize : Nat) (params : Env ℝ S.params) (bufs : Bufs ℝ S.bufs) (g : Nat)
    {d : Nat} {Γ : List Ty} (w : WStmt S shared d Γ) (h : w.smoothFree = true) :
    ∀ (δ : Env ℝ (counters d)) (st : WState ℝ shared S.outs lsize Γ), w.Smooth lsize params bufs g δ st := by
  induction w with
  | skip => exact fun _ _ => trivial
  | seq a b iha ihb =>
    simp only [WStmt.smoothFree, Bool.and_eq_true] at h
    exact fun δ st => ⟨iha h.1 δ st, ihb h.2 δ _⟩
  | step s => exact fun δ st lid => Stmt.Lemmas.smooth_of_smoothFree _ s h _
  | letMut e rest ih =>
    simp only [WStmt.smoothFree, Bool.and_eq_true] at h
    exact fun δ st => ⟨fun lid => Expr.Lemmas.smooth_of_smoothFree _ _ e h.1, ih h.2 δ _⟩
  | forRange lo hi body ih =>
    simp only [WStmt.smoothFree, Bool.and_eq_true] at h
    exact fun δ st => ⟨Expr.Lemmas.smooth_of_smoothFree _ _ lo h.1.1, Expr.Lemmas.smooth_of_smoothFree _ _ hi h.1.2,
      fun _ _ => ih h.2 _ _⟩

/-- **A program without the operations that may fail to have a derivative is smooth at every input.** -/
theorem WKernel.Lemmas.smooth_of_smoothFree (k : WKernel) (h : k.smoothFree = true) (params : Env ℝ k.sig.params)
    (bufs : Bufs ℝ k.sig.bufs) (gdims : List Nat) : k.Smooth params bufs gdims :=
  fun g _ => WStmt.Lemmas.smooth_of_smoothFree (S := k.asig) _ _ _ g k.body h _ _

end KernelLang
