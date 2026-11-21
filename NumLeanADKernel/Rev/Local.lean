import NumLeanADKernel.Fwd.ProgCorrect
import NumLean.Kernel.Run.Internal.GroupState

/-!
# Programs that read some buffers only at the work item's own index

The first access pattern of reverse mode: **own index**. The index of a work item is `gid * l + lid`: `gid` is the
position of its group in the grid of groups, `l` the number of work items of a group and `lid` its position in
its group (`Expr.isOwn`, `Ctx.own`); a program with one work item per group may write `gid` for it. `Kernel.localAt k act` is a check of the program: it has no shared array,
every load of a buffer that `act` marks (by position) is at the index of the work item, no such buffer is read
in a uniform expression (a loop bound of the group), and every store is at the index of the work item.

Then what the work item `i` stores depends on the marked buffers only through their element `i`
(`Kernel.Lemmas.mem_stores_localAt`): two launches whose marked buffers agree at `i`, and whose other inputs are
the same, issue the same stores to the destination `i`. Nothing here is about derivatives; it holds in every
model.
-/

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {S : Sig} {Γ : List Ty}

/-! ### The check -/

/-- The expression is `gid * l + lid`, the index of the work item `lid` of the group `gid` of groups of `l` work
items: `lid` is the first parameter of a step (`wsig`). When a group has one work item (`l = 1`, the programs of
per-element kernels), `gid` alone is the index of the work item. -/
def Expr.isOwn (l : Nat) : {τ : Ty} → Expr S Γ τ → Bool
  | _, .ibin .add (.ibin .mul .gid (.litInt m)) (.param v) => m == (l : Int) && v.idx == 0
  | _, .gid => l == 1
  | _, _ => false

/-- Every load of a buffer that `act` marks is at the index of the work item (`own`), or there is none
(`own = false`). `l` is the number of work items of a group. -/
def Expr.localAt (act : Nat → Bool) (l : Nat) (own : Bool) : {τ : Ty} → Expr S Γ τ → Bool
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _
  | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => true
  | _, .load b i => i.localAt act l own && (!act b.idx || (own && i.isOwn l))
  | _, .loadv b _ i => i.localAt act l own && !act b.idx
  | _, .runa _ a => a.localAt act l own
  | _, .rbin _ a b => a.localAt act l own && b.localAt act l own
  | _, .ineg a => a.localAt act l own
  | _, .ibin _ a b => a.localAt act l own && b.localAt act l own
  | _, .rcmp _ a b => a.localAt act l own && b.localAt act l own
  | _, .icmp _ a b => a.localAt act l own && b.localAt act l own
  | _, .not a => a.localAt act l own
  | _, .and a b => a.localAt act l own && b.localAt act l own
  | _, .or a b => a.localAt act l own && b.localAt act l own
  | _, .select k a b => k.localAt act l own && a.localAt act l own && b.localAt act l own
  | _, .toReal a => a.localAt act l own
  | _, .vofFn f => (List.finRange _).all fun j => (f j).localAt act l own
  | _, .vconst a => a.localAt act l own
  | _, .vuna _ a => a.localAt act l own
  | _, .vbin _ a b => a.localAt act l own && b.localAt act l own
  | _, .comp a k => a.localAt act l own && k.localAt act l own
  | _, .call _ xs => (List.finRange _).all fun i => (xs i).localAt act l own
  | _, .dot a b => a.localAt act l own && b.localAt act l own

/-- The expressions of the statement read the marked buffers at the index of the work item only, and every store
is at it. -/
def Stmt.localAt (act : Nat → Bool) (l : Nat) : {Γ : List Ty} → Stmt S Γ → Bool
  | _, .skip => true
  | _, .seq a b => a.localAt act l && b.localAt act l
  | _, .assign _ e => e.localAt act l true
  | _, .setComp _ k e => k.localAt act l true && e.localAt act l true
  | _, .letMut e rest => e.localAt act l true && rest.localAt act l
  | _, .ite k t e => k.localAt act l true && t.localAt act l && e.localAt act l
  | _, .forRange lo hi body => lo.localAt act l true && hi.localAt act l true && body.localAt act l
  | _, .store _ i e => i.isOwn l && e.localAt act l true

variable {shared : List Ty}

/-- The same for the synchronised part; a uniform expression (a bound of a loop of the group) reads no marked
buffer. For programs without shared arrays (the positions of `act` are those of the buffers). -/
def Prog.localAt (act : Nat → Bool) (l : Nat) : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Bool
  | _, _, .skip => true
  | _, _, .seq a b => a.localAt act l && b.localAt act l
  | _, _, .step s => s.localAt act l
  | _, _, .letMut e rest => e.localAt act l true && rest.localAt act l
  | _, _, .forRange lo hi body => lo.localAt act l false && hi.localAt act l false && body.localAt act l

/-- **The program reads the buffers that `act` marks at the work item's own index only, and stores at it**; it
has no shared array. -/
def Kernel.localAt (k : Kernel) (act : Nat → Bool) : Bool :=
  k.shared.isEmpty && k.body.localAt act k.lsize

/-! ### Two contexts that agree where the program looks -/

/-- The first parameter when it is an integer (in `wsig`: the position of the work item in its group); `0`
otherwise. -/
def Env.headInt : {Γ : List Ty} → Env R Γ → Int
  | .int :: _, ρ => ρ.1
  | _, _ => 0

/-- **The index of the work item** of a context of a step, in groups of `l` work items: `gid * l + lid`. -/
def Ctx.own (l : Nat) (c : Ctx R S) : Int := (c.gid : Int) * (l : Int) + Env.headInt c.params

/-- The contexts have the same parameters, index and extents, buffers of the same sizes and extents, the same
buffers where `act` does not mark, and (`own`) the marked buffers agree at the index of the work item. -/
structure CtxAgree (act : Nat → Bool) (l : Nat) (own : Bool) (c₁ c₂ : Ctx R S) : Prop where
  params : c₁.params = c₂.params
  gid : c₁.gid = c₂.gid
  odims : c₁.odims = c₂.odims
  size : ∀ {τ : Ty} (b : Var S.bufs τ), (c₁.bufs.get b).size = (c₂.bufs.get b).size
  dims : ∀ {τ : Ty} (b : Var S.bufs τ), (c₁.bufs.get b).dims = (c₂.bufs.get b).dims
  inact : ∀ {τ : Ty} (b : Var S.bufs τ), act b.idx = false →
    ∀ i : Int, (c₁.bufs.get b).read i = (c₂.bufs.get b).read i
  /-- The only work item of a group of one has the local index `0`. -/
  lid : own = true → l = 1 → Env.headInt c₁.params = 0
  own : own = true → ∀ {τ : Ty} (b : Var S.bufs τ),
    (c₁.bufs.get b).read (c₁.own l) = (c₂.bufs.get b).read (c₁.own l)

variable {act : Nat → Bool} {l : Nat} {own : Bool} {c₁ c₂ : Ctx R S}

/-- The two contexts have the same index of the work item. -/
theorem CtxAgree.own_eq (h : CtxAgree act l own c₁ c₂) : c₁.own l = c₂.own l := by
  simp only [Ctx.own, h.gid, h.params]

omit [ROps R] in
/-- The first variable of a context, when it is an integer. -/
theorem Env.get_of_idx_zero : ∀ {Γ : List Ty} (v : Var Γ .int) (ρ : Env R Γ), v.idx = 0 → ρ.get v = Env.headInt ρ
  | _, .here, _, _ => rfl
  | _, .there _, _, h => by simp [Var.idx] at h

/-- An expression that is the index of the work item evaluates to it; in a group of one work item, whose local
index is `0`. -/
theorem Expr.eval_of_isOwn (c : Ctx R S) (ρ : Env R Γ) (e : Expr S Γ .int) (h : e.isOwn l = true)
    (hlid : l = 1 → Env.headInt c.params = 0) : e.eval c ρ = c.own l := by
  unfold Expr.isOwn at h
  split at h
  · rename_i m v _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    show (c.gid : Int) * m + c.params.get v = c.own l
    rw [h.1, Env.get_of_idx_zero v c.params h.2]
    rfl
  · have h1 : l = 1 := by simpa using h
    show (c.gid : Int) = (c.gid : Int) * (l : Int) + Env.headInt c.params
    rw [hlid h1, h1]
    simp
  · cases h

theorem Expr.eval_localAt (h : CtxAgree act l own c₁ c₂) (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ)
    (he : e.localAt act l own = true) : e.eval c₁ ρ = e.eval c₂ ρ := by
  induction e with
  | var | litInt | litNat | litSci | litBool => rfl
  | param v => simp only [Expr.eval, h.params]
  | gid => simp only [Expr.eval, h.gid]
  | len b => simp only [Expr.eval, h.size b]
  | dim b k => simp only [Expr.eval, h.dims b]
  | odim k => simp only [Expr.eval, h.odims]
  | gaxis r k => simp only [Expr.eval, h.odims, h.gid]
  | load b i ih =>
    simp only [Expr.localAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at he
    simp only [Expr.eval, ih he.1]
    rcases he.2 with hb | hg
    · exact h.inact b hb _
    · rw [Expr.eval_of_isOwn c₂ ρ i hg.2 (h.params ▸ h.lid hg.1), ← h.own_eq]
      exact h.own hg.1 b
  | loadv b n i ih =>
    simp only [Expr.localAt, Bool.and_eq_true, Bool.not_eq_true'] at he
    simp only [Expr.eval, ih he.1, h.inact b he.2]
  | runa op a ih => simp only [Expr.localAt] at he; simp only [Expr.eval, ih he]
  | rbin op a b iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihb he.2]
  | ineg a ih => simp only [Expr.localAt] at he; simp only [Expr.eval, ih he]
  | ibin op a b iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihb he.2]
  | rcmp op a b iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihb he.2]
  | icmp op a b iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihb he.2]
  | not a ih => simp only [Expr.localAt] at he; simp only [Expr.eval, ih he]
  | and a b iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihb he.2]
  | or a b iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihb he.2]
  | select k a b ihk iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he
    simp only [Expr.eval, ihk he.1.1, iha he.1.2, ihb he.2]
  | toReal a ih => simp only [Expr.localAt] at he; simp only [Expr.eval, ih he]
  | vofFn f ih =>
    simp only [Expr.localAt, List.all_eq_true] at he
    have e : (fun j => (f j).eval c₁ ρ) = fun j => (f j).eval c₂ ρ :=
      funext fun j => ih j (he j (List.mem_finRange j))
    simp only [Expr.eval, e]
  | vconst a ih => simp only [Expr.localAt] at he; simp only [Expr.eval, ih he]
  | vuna op a ih => simp only [Expr.localAt] at he; simp only [Expr.eval, ih he]
  | vbin op a b iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihb he.2]
  | @comp r s a k iha ihk =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihk he.2]
  | call f xs ih =>
    simp only [Expr.localAt, List.all_eq_true] at he
    have e : (fun i => (xs i).eval c₁ ρ) = fun i => (xs i).eval c₂ ρ :=
      funext fun i => ih i (he i (List.mem_finRange i))
    simp only [Expr.eval, e]
  | dot a b iha ihb =>
    simp only [Expr.localAt, Bool.and_eq_true] at he; simp only [Expr.eval, iha he.1, ihb he.2]

/-- **A statement that looks at the marked buffers at the index of the work item only leaves the same variables
and issues the same stores** in two contexts that agree there. -/
theorem Stmt.eval_localAt (h : CtxAgree act l true c₁ c₂) {Γ : List Ty} (s : Stmt S Γ) (hs : s.localAt act l = true) :
    ∀ ρ : Env R Γ, s.eval c₁ ρ = s.eval c₂ ρ ∧ s.writes c₁ ρ = s.writes c₂ ρ := by
  induction s with
  | skip => exact fun _ => ⟨rfl, rfl⟩
  | seq a b iha ihb =>
    intro ρ
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    obtain ⟨e1, w1⟩ := iha hs.1 ρ
    obtain ⟨e2, w2⟩ := ihb hs.2 (a.eval c₂ ρ)
    refine ⟨?_, ?_⟩ <;> simp only [Stmt.eval, Stmt.writes, e1, w1, e2, w2]
  | assign v e =>
    intro ρ
    simp only [Stmt.localAt] at hs
    refine ⟨?_, rfl⟩
    simp only [Stmt.eval, Expr.eval_localAt h ρ e hs]
  | setComp v k e =>
    intro ρ
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    refine ⟨?_, rfl⟩
    simp only [Stmt.eval, Expr.eval_localAt h ρ k hs.1, Expr.eval_localAt h ρ e hs.2]
  | letMut e rest ih =>
    intro ρ
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    obtain ⟨e1, w1⟩ := ih hs.2 (e.eval c₂ ρ, ρ)
    refine ⟨?_, ?_⟩ <;> simp only [Stmt.eval, Stmt.writes, Expr.eval_localAt h ρ e hs.1, e1, w1]
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    refine ⟨?_, ?_⟩ <;>
      simp only [Stmt.eval, Stmt.writes, Expr.eval_localAt h ρ k hs.1.1, (iht hs.1.2 ρ).1, (iht hs.1.2 ρ).2,
        (ihe hs.2 ρ).1, (ihe hs.2 ρ).2]
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    have el := Expr.eval_localAt h ρ lo hs.1.1
    have eh := Expr.eval_localAt h ρ hi hs.1.2
    have hf : (fun (i : Int) (ρ' : Env R _) => (body.eval c₁ (i, ρ')).2) = fun i ρ' => (body.eval c₂ (i, ρ')).2 :=
      funext fun i => funext fun ρ' => by rw [(ih hs.2 (i, ρ')).1]
    have hg : (fun (i : Int) (st : Env R _ × List (Write R S.outs)) =>
          ((body.eval c₁ (i, st.1)).2, st.2 ++ body.writes c₁ (i, st.1))) =
        fun i st => ((body.eval c₂ (i, st.1)).2, st.2 ++ body.writes c₂ (i, st.1)) :=
      funext fun i => funext fun st => by rw [(ih hs.2 (i, st.1)).1, (ih hs.2 (i, st.1)).2]
    refine ⟨?_, ?_⟩
    · show forLoop (lo.eval c₁ ρ) (hi.eval c₁ ρ - lo.eval c₁ ρ).toNat (fun i ρ' => (body.eval c₁ (i, ρ')).2) ρ =
        forLoop (lo.eval c₂ ρ) (hi.eval c₂ ρ - lo.eval c₂ ρ).toNat (fun i ρ' => (body.eval c₂ (i, ρ')).2) ρ
      rw [el, eh, hf]
    · show (forLoop (lo.eval c₁ ρ) (hi.eval c₁ ρ - lo.eval c₁ ρ).toNat
          (fun i (st : Env R _ × List (Write R S.outs)) =>
            ((body.eval c₁ (i, st.1)).2, st.2 ++ body.writes c₁ (i, st.1))) (ρ, [])).2 =
        (forLoop (lo.eval c₂ ρ) (hi.eval c₂ ρ - lo.eval c₂ ρ).toNat
          (fun i (st : Env R _ × List (Write R S.outs)) =>
            ((body.eval c₂ (i, st.1)).2, st.2 ++ body.writes c₂ (i, st.1))) (ρ, [])).2
      rw [el, eh, hg]
  | store b i e =>
    intro ρ
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    refine ⟨rfl, ?_⟩
    simp only [Stmt.writes, Expr.eval_of_isOwn c₁ ρ i hs.1 (h.lid rfl),
      Expr.eval_of_isOwn c₂ ρ i hs.1 (h.params ▸ h.lid rfl), h.own_eq, Expr.eval_localAt h ρ e hs.2]

/-- Every store of such a statement is at the index of the work item. -/
theorem Stmt.idx_of_localAt (c : Ctx R S) (hlid : l = 1 → Env.headInt c.params = 0) {Γ : List Ty} (s : Stmt S Γ)
    (hs : s.localAt act l = true) :
    ∀ ρ : Env R Γ, ∀ w ∈ s.writes c ρ, w.idx = c.own l := by
  induction s with
  | skip => intro ρ w hw; cases hw
  | seq a b iha ihb =>
    intro ρ w hw
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    rcases List.mem_append.mp hw with h | h
    · exact iha hs.1 ρ w h
    · exact ihb hs.2 _ w h
  | assign v e => intro ρ w hw; cases hw
  | setComp v k e => intro ρ w hw; cases hw
  | letMut e rest ih =>
    intro ρ w hw
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    exact ih hs.2 _ w hw
  | ite k t e iht ihe =>
    intro ρ w hw
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    simp only [Stmt.writes] at hw
    cases hk : k.eval c ρ with
    | true => rw [hk] at hw; exact iht hs.1.2 ρ w hw
    | false => rw [hk] at hw; exact ihe hs.2 ρ w hw
  | forRange lo hi body ih =>
    intro ρ w hw
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    have key : ∀ n : Nat, ∀ w ∈ (forLoop (lo.eval c ρ) n
        (fun i (st : Env R _ × List (Write R S.outs)) =>
          ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])).2, w.idx = c.own l := by
      intro n
      induction n with
      | zero => intro w hw; cases hw
      | succ n ihn =>
        intro w hw
        simp only [Lemmas.forLoop_succ] at hw
        rcases List.mem_append.mp hw with h | h
        · exact ihn w h
        · exact ih hs.2 _ w h
    exact key _ w hw
  | store b i e =>
    intro ρ w hw
    simp only [Stmt.localAt, Bool.and_eq_true] at hs
    simp only [Stmt.writes, List.mem_singleton] at hw
    rw [hw]
    exact Expr.eval_of_isOwn c ρ i hs.1 hlid

/-! ### The group -/

omit [ROps R] in
/-- A store to an output, among the stores of a step, is one of them: with its index. -/
theorem Write.mem_toOuts {ws : List (Write R (shared ++ S.outs))} {x : Write R S.outs}
    (h : x ∈ Write.toOuts (S := S) ws) : ∃ y ∈ ws, y.idx = x.idx := by
  unfold Write.toOuts at h
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.mp h
  refine ⟨y, hy, ?_⟩
  split at e
  · cases e
  · cases e; rfl

variable {lsize : Nat} {gdims : List Nat} {params : Env R S.params} {B₁ B₂ : Bufs R S.bufs} {g i₀ : Nat}

/-- What the work item `i₀` sees in two launches whose marked buffers agree at `i₀`. -/
theorem CtxAgree.wctx (hsize : ∀ {τ : Ty} (b : Var S.bufs τ), (B₁.get b).size = (B₂.get b).size)
    (hdims : ∀ {τ : Ty} (b : Var S.bufs τ), (B₁.get b).dims = (B₂.get b).dims)
    (hin : ∀ {τ : Ty} (b : Var S.bufs τ), act b.idx = false → ∀ i : Int, (B₁.get b).read i = (B₂.get b).read i)
    (hown : ∀ {τ : Ty} (b : Var S.bufs τ), (B₁.get b).read (i₀ : Int) = (B₂.get b).read (i₀ : Int))
    {d : Nat} (δ : Env R (counters d)) (sh₁ sh₂ : Bufs R ([] : List Ty)) (lid : Nat) (hlt : lid < lsize)
    (hl : g * lsize + lid = i₀) :
    CtxAgree (S := wsig S [] d) act lsize true (NumLean.KernelLang.wctx gdims params B₁ g δ sh₁ lid)
      (NumLean.KernelLang.wctx gdims params B₂ g δ sh₂ lid) where
  params := rfl
  gid := rfl
  odims := rfl
  size b := hsize b
  dims b := hdims b
  inact b hb i := hin b hb i
  lid := fun _ h1 => by
    show (lid : Int) = 0
    have : lid = 0 := by omega
    rw [this]
    rfl
  own := fun _ {τ} b => by
    have e : (g : Int) * (lsize : Int) + (lid : Int) = (i₀ : Int) := by exact_mod_cast hl
    show (B₁.get b).read ((g : Int) * (lsize : Int) + (lid : Int)) =
      (B₂.get b).read ((g : Int) * (lsize : Int) + (lid : Int))
    rw [e]
    exact hown b

set_option linter.getElemSetElemLhs false

/-- **The group of a program that looks at the marked buffers at the index of the work item only**: in two
launches whose marked buffers agree at `i₀`, the work item `i₀` has the same private variables, and every store to
the destination `i₀` of the first launch is a store of the second. -/
theorem Prog.Lemmas.eval_localAt
    (hsize : ∀ {τ : Ty} (b : Var S.bufs τ), (B₁.get b).size = (B₂.get b).size)
    (hdims : ∀ {τ : Ty} (b : Var S.bufs τ), (B₁.get b).dims = (B₂.get b).dims)
    (hin : ∀ {τ : Ty} (b : Var S.bufs τ), act b.idx = false → ∀ i : Int, (B₁.get b).read i = (B₂.get b).read i)
    (hown : ∀ {τ : Ty} (b : Var S.bufs τ), (B₁.get b).read (i₀ : Int) = (B₂.get b).read (i₀ : Int))
    {d : Nat} {Γ : List Ty} (w : Prog S [] d Γ) (hw : w.localAt act lsize = true) :
    ∀ (δ : Env R (counters d)) (st₁ st₂ : GroupState R [] S.outs lsize Γ),
      (∀ lid : Fin lsize, g * lsize + lid.val = i₀ → st₁.pv[lid] = st₂.pv[lid]) →
      (∀ x ∈ st₁.out, x.idx = (i₀ : Int) → x ∈ st₂.out) →
      (∀ lid : Fin lsize, g * lsize + lid.val = i₀ →
        (w.eval lsize gdims params B₁ g δ st₁).pv[lid] = (w.eval lsize gdims params B₂ g δ st₂).pv[lid]) ∧
      (∀ x ∈ (w.eval lsize gdims params B₁ g δ st₁).out, x.idx = (i₀ : Int) →
        x ∈ (w.eval lsize gdims params B₂ g δ st₂).out) := by
  induction w with
  | skip => exact fun _ _ _ hpv hout => ⟨hpv, hout⟩
  | seq a b iha ihb =>
    intro δ st₁ st₂ hpv hout
    simp only [Prog.localAt, Bool.and_eq_true] at hw
    obtain ⟨h1, h2⟩ := iha hw.1 δ st₁ st₂ hpv hout
    exact ihb hw.2 δ _ _ h1 h2
  | @step d Γ s =>
    intro δ st₁ st₂ hpv hout
    simp only [Prog.localAt] at hw
    have hctx := fun (lid : Fin lsize) (hl : g * lsize + lid.val = i₀) =>
      CtxAgree.wctx (gdims := gdims) (params := params) hsize hdims hin hown δ st₁.sh st₂.sh lid.val lid.isLt hl
    refine ⟨fun lid hl => ?_, fun x hx hi => ?_⟩
    · rw [Prog.Lemmas.pv_step, Prog.Lemmas.pv_step, hpv lid hl]
      exact (Stmt.eval_localAt (hctx lid hl) s hw _).1
    · rw [Prog.Lemmas.out_eval_step] at hx
      rw [Prog.Lemmas.out_eval_step]
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_append_left _ (hout x h1 hi)
      · obtain ⟨lid, _, hx'⟩ := List.mem_flatMap.mp h2
        obtain ⟨y, hy, hyi⟩ := Write.mem_toOuts hx'
        have hg := Stmt.idx_of_localAt (NumLean.KernelLang.wctx gdims params B₁ g δ st₁.sh lid.val)
          (fun h1 => by
            show (lid.val : Int) = 0
            have : lid.val = 0 := by have := lid.isLt; omega
            rw [this]
            rfl) s hw _ y hy
        have hl : g * lsize + lid.val = i₀ := by
          have e : (g : Int) * (lsize : Int) + (lid.val : Int) = (i₀ : Int) := hg.symm.trans (hyi.trans hi)
          exact_mod_cast e
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨lid, List.mem_finRange lid, ?_⟩)
        rw [← hpv lid hl, ← (Stmt.eval_localAt (hctx lid hl) s hw _).2]
        exact hx'
  | @letMut d Γ τ e rest ih =>
    intro δ st₁ st₂ hpv hout
    simp only [Prog.localAt, Bool.and_eq_true] at hw
    have hctx := fun (lid : Fin lsize) (hl : g * lsize + lid.val = i₀) =>
      CtxAgree.wctx (gdims := gdims) (params := params) hsize hdims hin hown δ st₁.sh st₂.sh lid.val lid.isLt hl
    have h3 := ih hw.2 δ
      { st₁ with pv := Vector.ofFn fun lid : Fin lsize =>
        (e.eval (wctx gdims params B₁ g δ st₁.sh lid.val) st₁.pv[lid], st₁.pv[lid]) }
      { st₂ with pv := Vector.ofFn fun lid : Fin lsize =>
        (e.eval (wctx gdims params B₂ g δ st₂.sh lid.val) st₂.pv[lid], st₂.pv[lid]) }
      (fun lid hl => by
        have hp := hpv lid hl
        simp only [Fin.getElem_fin] at hp
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        rw [← hp, Expr.eval_localAt (hctx lid hl) _ e hw.1]) hout
    refine ⟨fun lid hl => ?_, fun x hx hi => h3.2 x hx hi⟩
    have := h3.1 lid hl
    simp only [Prog.Lemmas.eval_letMut, Fin.getElem_fin, Vector.getElem_map]
    simp only [Fin.getElem_fin] at this
    rw [this]
  | @forRange d Γ lo hi body ih =>
    intro δ st₁ st₂ hpv hout
    simp only [Prog.localAt, Bool.and_eq_true] at hw
    have hu : CtxAgree act lsize false (uctx gdims params B₁ g δ) (uctx gdims params B₂ g δ) :=
      ⟨rfl, rfl, rfl, fun b => hsize b, fun b => hdims b, fun b hb i => hin b hb i, (fun h => nomatch h),
        (fun h => nomatch h)⟩
    have el := Expr.eval_localAt hu () lo hw.1.1
    have eh := Expr.eval_localAt hu () hi hw.1.2
    have key : ∀ n : Nat,
        (∀ lid : Fin lsize, g * lsize + lid.val = i₀ →
          (forLoop (lo.eval (uctx gdims params B₁ g δ) ()) n
            (fun i st => body.eval lsize gdims params B₁ g (i, δ) st) st₁).pv[lid] =
          (forLoop (lo.eval (uctx gdims params B₁ g δ) ()) n
            (fun i st => body.eval lsize gdims params B₂ g (i, δ) st) st₂).pv[lid]) ∧
        (∀ x ∈ (forLoop (lo.eval (uctx gdims params B₁ g δ) ()) n
            (fun i st => body.eval lsize gdims params B₁ g (i, δ) st) st₁).out, x.idx = (i₀ : Int) →
          x ∈ (forLoop (lo.eval (uctx gdims params B₁ g δ) ()) n
            (fun i st => body.eval lsize gdims params B₂ g (i, δ) st) st₂).out) := by
      intro n
      induction n with
      | zero => exact ⟨hpv, hout⟩
      | succ n ihn =>
        simp only [Lemmas.forLoop_succ]
        exact ih hw.2 (_, δ) _ _ ihn.1 ihn.2
    have e2 : (Prog.forRange lo hi body).eval lsize gdims params B₂ g δ st₂ =
        forLoop (lo.eval (uctx gdims params B₁ g δ) ())
          (hi.eval (uctx gdims params B₁ g δ) () - lo.eval (uctx gdims params B₁ g δ) ()).toNat
          (fun i st => body.eval lsize gdims params B₂ g (i, δ) st) st₂ := by
      show forLoop (lo.eval (uctx gdims params B₂ g δ) ())
        (hi.eval (uctx gdims params B₂ g δ) () - lo.eval (uctx gdims params B₂ g δ) ()).toNat _ st₂ = _
      rw [el, eh]
    rw [e2]
    exact key _

/-! ### The launch -/

/-- **What a launch stores to the destination `i₀` depends on the marked buffers only at `i₀`**: every store of
the first launch to `i₀` is a store of the second, when the marked buffers agree at `i₀` and the other inputs
are the same. -/
theorem Kernel.Lemmas.mem_stores_localAt (k : Kernel) (act : Nat → Bool) (hl : k.localAt act = true)
    (params : Env R k.sig.params) (B₁ B₂ : Bufs R k.sig.bufs) (gdims : List Nat) (i₀ : Nat)
    (hsize : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).size = (B₂.get b).size)
    (hdims : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).dims = (B₂.get b).dims)
    (hin : ∀ {τ : Ty} (b : Var k.sig.bufs τ), act b.idx = false →
      ∀ i : Int, (B₁.get b).read i = (B₂.get b).read i)
    (hown : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).read (i₀ : Int) = (B₂.get b).read (i₀ : Int)) :
    ∀ x ∈ k.stores params B₁ gdims, x.idx = (i₀ : Int) → x ∈ k.stores params B₂ gdims := by
  obtain ⟨sig, shared, ssize, laxes, body⟩ := k
  simp only [Kernel.localAt, Bool.and_eq_true, List.isEmpty_iff] at hl
  obtain ⟨hs, hb⟩ := hl
  subst hs
  intro x hx hi
  unfold Kernel.stores at hx ⊢
  obtain ⟨g, hg, hx'⟩ := List.mem_flatMap.mp hx
  refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
  exact (Prog.Lemmas.eval_localAt (S := sig)
    (lsize := axesSize laxes) (g := g) hsize hdims hin hown body hb () _ _ (fun _ _ => rfl)
    (fun x hx => absurd hx List.not_mem_nil)).2 x hx' hi

/-! ### Buffers that agree at an index, entry by entry of the tuple -/

/-- The buffers have the same sizes and extents, are the same where `act` does not mark, and agree at the index
`i₀` everywhere. The hypothesis of `Kernel.Lemmas.mem_stores_localAt`, as one proposition that is built along
the tuple of the buffers. -/
structure Bufs.AgreeAt {Γ : List Ty} (act : Nat → Bool) (i₀ : Nat) (B₁ B₂ : Bufs R Γ) : Prop where
  size : ∀ {τ : Ty} (b : Var Γ τ), (B₁.get b).size = (B₂.get b).size
  dims : ∀ {τ : Ty} (b : Var Γ τ), (B₁.get b).dims = (B₂.get b).dims
  inact : ∀ {τ : Ty} (b : Var Γ τ), act b.idx = false → ∀ i : Int, (B₁.get b).read i = (B₂.get b).read i
  own : ∀ {τ : Ty} (b : Var Γ τ), (B₁.get b).read (i₀ : Int) = (B₂.get b).read (i₀ : Int)

theorem Bufs.AgreeAt.nil (act : Nat → Bool) (i₀ : Nat) : Bufs.AgreeAt (R := R) (Rt := Rt) (Γ := []) act i₀ () () where
  size b := by cases b
  dims b := by cases b
  inact b := by cases b
  own b := by cases b

/-- The same buffer in front. -/
theorem Bufs.AgreeAt.cons_same {Γ : List Ty} {act : Nat → Bool} {i₀ : Nat} {B₁ B₂ : Bufs R Γ}
    (h : Bufs.AgreeAt (fun i => act (i + 1)) i₀ B₁ B₂) {τ : Ty} (bv : BufView R τ) :
    Bufs.AgreeAt (Γ := τ :: Γ) act i₀ (bv, B₁) (bv, B₂) where
  size b := by cases b with | here => rfl | there b => exact h.size b
  dims b := by cases b with | here => rfl | there b => exact h.dims b
  inact b hb i := by cases b with | here => rfl | there b => exact h.inact b hb i
  own b := by cases b with | here => rfl | there b => exact h.own b

/-- Two marked buffers in front, of the same size and extents, that agree at `i₀`. -/
theorem Bufs.AgreeAt.cons_at {Γ : List Ty} {act : Nat → Bool} {i₀ : Nat} {B₁ B₂ : Bufs R Γ}
    (h : Bufs.AgreeAt (fun i => act (i + 1)) i₀ B₁ B₂) {τ : Ty} (bv₁ bv₂ : BufView R τ) (ha : act 0 = true)
    (hs : bv₁.size = bv₂.size) (hd : bv₁.dims = bv₂.dims) (hr : bv₁.read (i₀ : Int) = bv₂.read (i₀ : Int)) :
    Bufs.AgreeAt (Γ := τ :: Γ) act i₀ (bv₁, B₁) (bv₂, B₂) where
  size b := by cases b with | here => exact hs | there b => exact h.size b
  dims b := by cases b with | here => exact hd | there b => exact h.dims b
  inact b hb i := by
    cases b with
    | here => rw [show (Var.here : Var (τ :: Γ) τ).idx = 0 from rfl, ha] at hb; cases hb
    | there b => exact h.inact b hb i
  own b := by cases b with | here => exact hr | there b => exact h.own b

/-- `Bufs.AgreeAt.nil` for a list of flags. -/
theorem Bufs.AgreeAt.nilL (i₀ : Nat) : Bufs.AgreeAt (R := R) (Rt := Rt) (Γ := []) (maskOf []) i₀ () () :=
  Bufs.AgreeAt.nil _ _

/-- `Bufs.AgreeAt.cons_same` for a list of flags. -/
theorem Bufs.AgreeAt.cons_sameL {Γ : List Ty} {L : List Bool} {i₀ : Nat} {B₁ B₂ : Bufs R Γ}
    (h : Bufs.AgreeAt (maskOf L) i₀ B₁ B₂) (a : Bool) {τ : Ty} (bv : BufView R τ) :
    Bufs.AgreeAt (Γ := τ :: Γ) (maskOf (a :: L)) i₀ (bv, B₁) (bv, B₂) :=
  Bufs.AgreeAt.cons_same (act := maskOf (a :: L)) h bv

/-- `Bufs.AgreeAt.cons_at` for a list of flags. -/
theorem Bufs.AgreeAt.cons_atL {Γ : List Ty} {L : List Bool} {i₀ : Nat} {B₁ B₂ : Bufs R Γ}
    (h : Bufs.AgreeAt (maskOf L) i₀ B₁ B₂) {τ : Ty} (bv₁ bv₂ : BufView R τ)
    (hs : bv₁.size = bv₂.size) (hd : bv₁.dims = bv₂.dims) (hr : bv₁.read (i₀ : Int) = bv₂.read (i₀ : Int)) :
    Bufs.AgreeAt (Γ := τ :: Γ) (maskOf (true :: L)) i₀ (bv₁, B₁) (bv₂, B₂) :=
  Bufs.AgreeAt.cons_at (act := maskOf (true :: L)) h bv₁ bv₂ rfl hs hd hr

end NumLean.KernelLang
