import NumLeanADKernel.Fwd.Tangent
import NumLeanADKernel.Fwd.Smooth

/-!
# The tangent of an expression is its derivative

For a family of contexts and environments that the derivative program's context and environment follow
(`CtxRel`, `VMap.Rel`):

* `Expr.prim_eval`: the renamed expression has the value of the expression at the point;
* `Expr.tan_correct`: under `Expr.Smooth`, the value of the tangent expression is the tangent of the family of
  values of the expression (`TyRel`).
-/

open Filter Topology

namespace KernelLang

open NumLean NumLean.Tensor

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ dp : P}
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
variable {S S' : Sig} {Γ Γ' : List Ty}

/-! ### The operations -/

/-- The value of the tangent of a unary operation. -/
noncomputable def RUn.tanVal (op : RUn) (a da : ℝ) : ℝ :=
  match op with
  | .neg => -da
  | .abs => if a < 0 then -da else da
  | .sqrt => da / (2 * Real.sqrt a)
  | .exp => da * Real.exp a
  | .log => da / a
  | .sin => da * Real.cos a
  | .cos => -(da * Real.sin a)

/-- The value of the tangent of a binary operation. -/
noncomputable def RBin.tanVal (op : RBin) (a b da db : ℝ) : ℝ :=
  match op with
  | .add => da + db
  | .sub => da - db
  | .mul => da * b + a * db
  | .div => (da * b - a * db) / (b * b)
  | .min => if a ≤ b then da else db
  | .max => if a ≤ b then db else da

theorem Lemmas.real_exp (x : ℝ) : ROps.exp x = Real.exp x := rfl
theorem Lemmas.real_sin (x : ℝ) : ROps.sin x = Real.sin x := rfl
theorem Lemmas.real_cos (x : ℝ) : ROps.cos x = Real.cos x := rfl
theorem Lemmas.real_sqrt (x : ℝ) : ROps.sqrt x = Real.sqrt x := rfl
theorem Lemmas.real_log (x : ℝ) : ROps.log x = Real.log x := rfl
theorem Lemmas.real_abs (x : ℝ) : ROps.abs x = |x| := rfl
theorem Lemmas.real_min (x y : ℝ) : ROps.min x y = min x y := rfl
theorem Lemmas.real_max (x y : ℝ) : ROps.max x y = max x y := rfl

theorem Lemmas.evalReal_lt (x y : ℝ) : Cmp.evalReal .lt x y = true ↔ x < y := by
  simp [Cmp.evalReal]

theorem RUn.eval_tan (c : Ctx ℝ S) (ρ : Env ℝ Γ) (op : RUn) (a da : Expr S Γ .real) :
    (op.tan a da).eval c ρ = op.tanVal (a.eval c ρ) (da.eval c ρ) := by
  cases op with
  | abs =>
    simp only [RUn.tan, RUn.tanVal, Expr.eval, RUn.eval]
    by_cases h : a.eval c ρ < 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        (Lemmas.evalReal_lt (a.eval c ρ) (litNatVal 0)).mpr h]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        Bool.eq_false_iff.mpr (mt (Lemmas.evalReal_lt (a.eval c ρ) (litNatVal 0)).mp h)]; rfl
  | _ =>
    simp [RUn.tan, RUn.tanVal, Expr.eval, RUn.eval, RBin.eval, litNatVal, Lemmas.real_exp,
      Lemmas.real_sin, Lemmas.real_cos, Lemmas.real_sqrt]

theorem RBin.eval_tan (c : Ctx ℝ S) (ρ : Env ℝ Γ) (op : RBin) (a b da db : Expr S Γ .real) :
    (op.tan a b da db).eval c ρ = op.tanVal (a.eval c ρ) (b.eval c ρ) (da.eval c ρ) (db.eval c ρ) := by
  cases op <;> simp [RBin.tan, RBin.tanVal, Expr.eval, RBin.eval, Cmp.evalReal]

theorem RUn.hasTan (op : RUn) {f : P → ℝ} {df : ℝ} (hf : HasTan p₀ dp f df) (hs : op.SmoothAt (f p₀)) :
    HasTan p₀ dp (fun p => op.eval (f p)) (op.tanVal (f p₀) df) := by
  cases op with
  | neg => exact hf.neg
  | abs =>
    have hs : f p₀ ≠ 0 := hs
    rcases lt_or_gt_of_ne hs with h | h
    · have ev : ∀ᶠ p in 𝓝 p₀, f p < 0 := hf.continuousAt.eventually_lt continuousAt_const h
      have : HasTan p₀ dp (fun p => RUn.eval .abs (f p)) (-df) :=
        HasTan.congr (ev.mono fun p hp => abs_of_neg hp) hf.neg
      simpa [RUn.tanVal, h] using this
    · have ev : ∀ᶠ p in 𝓝 p₀, 0 < f p := continuousAt_const.eventually_lt hf.continuousAt h
      have : HasTan p₀ dp (fun p => RUn.eval .abs (f p)) df :=
        HasTan.congr (ev.mono fun p hp => abs_of_pos hp) hf
      simpa [RUn.tanVal, not_lt.mpr h.le] using this
  | sqrt =>
    have : HasTan p₀ dp (fun p => RUn.eval .sqrt (f p)) _ := hf.comp (Real.hasDerivAt_sqrt (show f p₀ ≠ 0 from hs))
    simpa [RUn.tanVal, div_eq_mul_inv] using this
  | exp => exact hf.comp (Real.hasDerivAt_exp _)
  | log =>
    have : HasTan p₀ dp (fun p => RUn.eval .log (f p)) _ := hf.comp (Real.hasDerivAt_log (show f p₀ ≠ 0 from hs))
    simpa [RUn.tanVal, div_eq_mul_inv] using this
  | sin => exact hf.comp (Real.hasDerivAt_sin _)
  | cos =>
    have : HasTan p₀ dp (fun p => RUn.eval .cos (f p)) _ := hf.comp (Real.hasDerivAt_cos (f p₀))
    simpa [RUn.tanVal] using this

theorem RBin.hasTan (op : RBin) {f g : P → ℝ} {df dg : ℝ} (hf : HasTan p₀ dp f df) (hg : HasTan p₀ dp g dg)
    (hs : op.SmoothAt (f p₀) (g p₀)) :
    HasTan p₀ dp (fun p => op.eval (f p) (g p)) (op.tanVal (f p₀) (g p₀) df dg) := by
  cases op with
  | add => exact hf.add hg
  | sub => exact hf.sub hg
  | mul => exact hf.mul hg
  | div => exact hf.div hg hs
  | min =>
    have hs : f p₀ ≠ g p₀ := hs
    rcases lt_or_gt_of_ne hs with h | h
    · have ev := hf.eventually_lt hg h
      have : HasTan p₀ dp (fun p => RBin.eval .min (f p) (g p)) df :=
        HasTan.congr (ev.mono fun p hp => min_eq_left hp.le) hf
      simpa [RBin.tanVal, h.le] using this
    · have ev := hg.eventually_lt hf h
      have : HasTan p₀ dp (fun p => RBin.eval .min (f p) (g p)) dg :=
        HasTan.congr (ev.mono fun p hp => min_eq_right hp.le) hg
      simpa [RBin.tanVal, not_le.mpr h] using this
  | max =>
    have hs : f p₀ ≠ g p₀ := hs
    rcases lt_or_gt_of_ne hs with h | h
    · have ev := hf.eventually_lt hg h
      have : HasTan p₀ dp (fun p => RBin.eval .max (f p) (g p)) dg :=
        HasTan.congr (ev.mono fun p hp => max_eq_right hp.le) hg
      simpa [RBin.tanVal, h.le] using this
    · have ev := hg.eventually_lt hf h
      have : HasTan p₀ dp (fun p => RBin.eval .max (f p) (g p)) df :=
        HasTan.congr (ev.mono fun p hp => max_eq_left hp.le) hf
      simpa [RBin.tanVal, not_le.mpr h] using this

/-- A comparison of two families of reals that differ at the point is constant near it. -/
theorem Cmp.eventually_const (op : Cmp) {f g : P → ℝ} {df dg : ℝ} (hf : HasTan p₀ dp f df)
    (hg : HasTan p₀ dp g dg) (hs : f p₀ ≠ g p₀) :
    ∀ᶠ p in 𝓝 p₀, op.evalReal (f p) (g p) = op.evalReal (f p₀) (g p₀) := by
  rcases lt_or_gt_of_ne hs with h | h
  · refine (hf.eventually_lt hg h).mono fun p hp => ?_
    cases op <;> simp [Cmp.evalReal, hp, h, hp.le, h.le, hp.ne, h.ne]
  · refine (hg.eventually_lt hf h).mono fun p hp => ?_
    cases op <;> simp [Cmp.evalReal, not_lt.mpr hp.le, not_lt.mpr h.le, not_le.mpr hp, not_le.mpr h, hp.ne', h.ne']

/-! ### Reads -/

namespace VMap

variable {m : VMap Γ Γ'} {B : P → Bufs ℝ Γ} {B' : Bufs ℝ Γ'}

theorem BufsRel.read_prim (h : m.BufsRel p₀ dp B B') {τ : Ty} (b : Var Γ τ) (i : Int) :
    (B'.get (m.prim b)).read i = ((B p₀).get b).read i := by
  simp only [BufView.read, (h.size b).self_of_nhds]
  by_cases hin : 0 ≤ i ∧ i.toNat < (B'.get (m.prim b)).size
  · simp only [hin, and_self, ite_true, h.prim b _ hin.2]
  · simp only [hin, ite_false]

/-- A read at an index that is constant near the point. -/
theorem BufsRel.read_tan (h : m.BufsRel p₀ dp B B') {τ : Ty} (b : Var Γ τ) {i : P → Int}
    (hi : ∀ᶠ p in 𝓝 p₀, i p = i p₀) :
    TyRel p₀ dp τ (fun p => ((B p).get b).read (i p))
      (match m.tan b with
        | some db => (B'.get db).read (i p₀)
        | none => τ.zero) := by
  by_cases hin : 0 ≤ i p₀ ∧ (i p₀).toNat < (B'.get (m.prim b)).size
  · have ev : (fun p => ((B p).get b).read (i p)) =ᶠ[𝓝 p₀] fun p => ((B p).get b).get (i p₀).toNat :=
      (hi.and (h.size b)).mono fun p hp => by simp only [BufView.read, hp.1, hp.2, hin, and_self, ite_true]
    refine TyRel.congr ev ?_
    have := h.tan b (i p₀).toNat hin.2
    unfold tanBuf at this
    cases hb : m.tan b with
    | none => simpa [hb] using this
    | some db =>
      simp only [hb] at this ⊢
      simpa only [BufView.read, h.tsize b db hb, hin, and_self, ite_true] using this
  · have ev : (fun p => ((B p).get b).read (i p)) =ᶠ[𝓝 p₀] fun _ => τ.zero :=
      (hi.and (h.size b)).mono fun p hp => by simp only [BufView.read, hp.1, hp.2, hin, ite_false]
    refine TyRel.congr ev ?_
    cases hb : m.tan b with
    | none => exact TyRel.const _
    | some db =>
      simp only [BufView.read, h.tsize b db hb, hin, ite_false]
      exact TyRel.const _

end VMap

/-! ### Expressions -/

theorem Expr.eval_zeroOr (c : Ctx ℝ S) (ρ : Env ℝ Γ) {τ : Ty} (hτ : τ.isDiff = true) (e : Expr S Γ τ) :
    (Expr.zeroOr τ e).eval c ρ = τ.zero := by
  cases τ with
  | real => rfl
  | arr s =>
    apply Lemmas.SmallTensor.ext_flat
    intro k
    show (SmallTensor.const (0 : ℝ) : SmallTensor ℝ s).getFlat k = (0 : SmallTensor ℝ s).getFlat k
    simp [SmallTensor.getFlat]
  | _ => simp [Ty.isDiff] at hτ

/-- A tangent that is zero, as the value of `zeroOr`. -/
theorem TyRel.zeroOr {τ : Ty} {f : P → τ.denote ℝ} (h : TyRel p₀ dp τ f τ.zero) (c : Ctx ℝ S) (ρ : Env ℝ Γ)
    (e : Expr S Γ τ) : TyRel p₀ dp τ f ((Expr.zeroOr τ e).eval c ρ) := by
  by_cases hτ : τ.isDiff = true
  · rw [Expr.eval_zeroOr c ρ hτ]; exact h
  · have hτ : τ.isDiff = false := by simpa using hτ
    exact TyRel.of_eventually_const' hτ (TyRel.eventually_const hτ h)

variable {σ : SMap S S'} {m : VMap Γ Γ'} {c : P → Ctx ℝ S} {c' : Ctx ℝ S'} {ρ : P → Env ℝ Γ} {ρ' : Env ℝ Γ'}

/-- **The renamed expression has the value of the expression at the point.** -/
theorem Expr.prim_eval (hc : CtxRel p₀ dp σ c c') {ρ₀ : Env ℝ Γ}
    (hρ : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (m.prim v) = ρ₀.get v) {τ : Ty} (e : Expr S Γ τ) :
    (e.prim σ m).eval c' ρ' = e.eval (c p₀) ρ₀ := by
  induction e with
  | var v => exact hρ v
  | param v => exact hc.params.prim v
  | gid => simp only [Expr.prim, Expr.eval, hc.gid p₀]
  | len b => simp only [Expr.prim, Expr.eval, (hc.bufs.size b).self_of_nhds]
  | dim b k => simp only [Expr.prim, Expr.eval, (hc.bufs.dims b).self_of_nhds]
  | odim k => simp only [Expr.prim, Expr.eval, hc.odims p₀]
  | gaxis r k => simp only [Expr.prim, Expr.eval, hc.odims p₀, hc.gid p₀]
  | load b i ih => simp only [Expr.prim, Expr.eval, ih, hc.bufs.read_prim]
  | loadv b n i ih => simp only [Expr.prim, Expr.eval, ih, hc.bufs.read_prim]
  | litInt | litNat | litSci | litBool => rfl
  | runa op a ih => simp only [Expr.prim, Expr.eval, ih]
  | rbin op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | ineg a ih => simp only [Expr.prim, Expr.eval, ih]
  | ibin op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | rcmp op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | icmp op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | not a ih => simp only [Expr.prim, Expr.eval, ih]
  | and a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | or a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | select k a b ihk iha ihb => simp only [Expr.prim, Expr.eval, ihk, iha, ihb]
  | toReal a ih => simp only [Expr.prim, Expr.eval, ih]
  | vofFn f ih => simp only [Expr.prim, Expr.eval, ih]
  | vconst a ih => simp only [Expr.prim, Expr.eval, ih]
  | vuna op a ih => simp only [Expr.prim, Expr.eval, ih]
  | vbin op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | @comp r s a k iha ihk => simp only [Expr.prim, Expr.eval, iha, ihk]
  | call f xs ih => simp only [Expr.prim, Expr.eval, ih]
  | dot a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]

/-! ### Sums -/

theorem Lemmas.getFlat_const {r : Rank} {s : Shape r} (x : ℝ) (k : Fin s.numel) :
    (SmallTensor.const x : SmallTensor ℝ s).getFlat k = x := by
  simp [SmallTensor.getFlat]

theorem Lemmas.hasTan_sumUnr : ∀ (n : Nat) (F : Fin (n + 1) → P → ℝ) (dF : Fin (n + 1) → ℝ),
    (∀ k, HasTan p₀ dp (F k) (dF k)) → HasTan p₀ dp (fun p => sumUnr n fun k => F k p) (sumUnr n dF)
  | 0, _, _, h => h 0
  | n + 1, F, dF, h =>
    (Lemmas.hasTan_sumUnr n (fun k => F k.castSucc) (fun k => dF k.castSucc) fun k => h k.castSucc).add
      (h (Fin.last _))

theorem Lemmas.hasTan_foldl : ∀ (n : Nat) (F : Fin n → P → ℝ) (dF : Fin n → ℝ) (a : P → ℝ) (da : ℝ),
    (∀ k, HasTan p₀ dp (F k) (dF k)) → HasTan p₀ dp a da →
    HasTan p₀ dp (fun p => Fin.foldl n (fun acc i => acc + F i p) (a p)) (Fin.foldl n (fun acc i => acc + dF i) da)
  | 0, _, _, _, _, _, ha => by simpa using ha
  | n + 1, F, dF, a, da, h, ha => by
    simp only [Fin.foldl_succ_last]
    exact (Lemmas.hasTan_foldl n (fun k => F k.castSucc) (fun k => dF k.castSucc) a da (fun k => h k.castSucc) ha).add
      (h (Fin.last _))

theorem Lemmas.hasTan_sumFn (n : Nat) (F : Fin n → P → ℝ) (dF : Fin n → ℝ) (h : ∀ k, HasTan p₀ dp (F k) (dF k)) :
    HasTan p₀ dp (fun p => sumFn n fun k => F k p) (sumFn n dF) := by
  cases n with
  | zero => exact HasTan.const 0
  | succ n =>
    unfold sumFn
    by_cases hn : n + 1 ≤ 16
    · simp only [hn, ite_true]; exact Lemmas.hasTan_sumUnr n F dF h
    · simp only [hn, ite_false]; exact Lemmas.hasTan_foldl (n + 1) F dF (fun _ => 0) 0 h (HasTan.const 0)

theorem Lemmas.sumUnr_add : ∀ (n : Nat) (f g : Fin (n + 1) → ℝ),
    sumUnr n (fun k => f k + g k) = sumUnr n f + sumUnr n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumUnr, Lemmas.sumUnr_add n]
    ring

theorem Lemmas.foldl_add_add : ∀ (n : Nat) (f g : Fin n → ℝ) (a b : ℝ),
    Fin.foldl n (fun acc i => acc + (f i + g i)) (a + b) =
      Fin.foldl n (fun acc i => acc + f i) a + Fin.foldl n (fun acc i => acc + g i) b
  | 0, _, _, _, _ => by simp
  | n + 1, f, g, a, b => by
    simp only [Fin.foldl_succ_last, Lemmas.foldl_add_add n]
    ring

theorem Lemmas.sumFn_add (n : Nat) (f g : Fin n → ℝ) : sumFn n (fun k => f k + g k) = sumFn n f + sumFn n g := by
  cases n with
  | zero => simp [sumFn]
  | succ n =>
    unfold sumFn
    by_cases hn : n + 1 ≤ 16
    · simp only [hn, ite_true]; exact Lemmas.sumUnr_add n f g
    · simp only [hn, ite_false]
      have := Lemmas.foldl_add_add (n + 1) f g 0 0
      rwa [add_zero] at this

/-! ### The rules of the primitives -/

/-- **The derivative rule of a primitive is right**: for a call of any primitive `f` at which the proposition
`ok` of the rule holds, along families of arguments with their tangents, the value of the rule's tangent
expression is the tangent of the family of values of `f`. This is the proof that comes with a rule. -/
def PrimRule.Correct (r : PrimRule) : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (p₀ dp : P) {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps ℝ Rt] {S : Sig} {Γ : List Ty} (c : Ctx ℝ S) (ρ : Env ℝ Γ) (args : List Ty) (ret : Ty)
    (f : FnSpec args ret) (xs dxs : (i : Fin args.length) → Expr S Γ (args.get i)) (fb : Expr S Γ ret)
    (X : (i : Fin args.length) → P → (args.get i).denote ℝ),
    (∀ i, (xs i).eval c ρ = X i p₀) → (∀ i, TyRel p₀ dp (args.get i) (X i) ((dxs i).eval c ρ)) →
    r.ok args ret f (Env.ofFn args fun i => X i p₀) →
    TyRel p₀ dp ret (fun p => f.spec (Env.ofFn args fun i => X i p)) ((r.tan args ret xs dxs fb).eval c ρ)

/-! ### The theorem -/

/-- **The tangent expression computes the tangent**: along a family of runs that the derivative program follows,
and when the evaluation at the point meets no point without a derivative, the value of `e.tan` is the tangent of
the family of values of `e`. -/
theorem Expr.tan_correct (hr : ∀ r ∈ σ.rules, r.Correct) (hc : CtxRel p₀ dp σ c c') (hρ : m.Rel p₀ dp ρ ρ')
    {τ : Ty} (e : Expr S Γ τ) (hs : e.Smooth σ.rules (c p₀) (ρ p₀)) :
    TyRel p₀ dp τ (fun p => e.eval (c p) (ρ p)) ((e.tan σ m).eval c' ρ') := by
  induction e with
  | var v =>
    have := hρ.tan v
    unfold VMap.tanVal at this
    simp only [Expr.tan]
    cases h : m.tan v with
    | some dv => rw [h] at this; exact this
    | none => rw [h] at this; exact this.zeroOr c' ρ' _
  | param v =>
    have := hc.params.tan v
    unfold VMap.tanVal at this
    simp only [Expr.tan]
    cases h : σ.params.tan v with
    | some dv => rw [h] at this; exact this
    | none => rw [h] at this; exact this.zeroOr c' ρ' _
  | gid => exact .of_eventually_const' rfl (.of_forall fun p => by simp only [Expr.eval, hc.gid p, hc.gid p₀])
  | len b =>
    exact .of_eventually_const' rfl
      ((hc.bufs.size b).mono fun p hp => by simp only [Expr.eval, hp, (hc.bufs.size b).self_of_nhds])
  | dim b k =>
    exact .of_eventually_const' rfl
      ((hc.bufs.dims b).mono fun p hp => by simp only [Expr.eval, hp, (hc.bufs.dims b).self_of_nhds])
  | odim k => exact .of_eventually_const' rfl (.of_forall fun p => by simp only [Expr.eval, hc.odims p, hc.odims p₀])
  | gaxis r k =>
    exact .of_eventually_const' rfl
      (.of_forall fun p => by simp only [Expr.eval, hc.odims p, hc.odims p₀, hc.gid p, hc.gid p₀])
  | load b i ih =>
    have hi := TyRel.eventually_const rfl (ih hs)
    have := hc.bufs.read_tan b hi
    simp only [Expr.tan]
    cases h : σ.bufs.tan b with
    | some db => rw [h] at this; simpa only [Expr.eval, Expr.prim_eval hc hρ.prim] using this
    | none => rw [h] at this; exact this.zeroOr c' ρ' _
  | loadv b n i ih =>
    have hi := TyRel.eventually_const rfl (ih hs)
    intro k
    have := hc.bufs.read_tan b (i := fun p => (n : Int) * i.eval (c p) (ρ p) + (k.val : Int))
      (hi.mono fun p hp => by simp only [hp])
    simp only [Expr.tan, Expr.eval, SmallTensor.Lemmas.getFlat_ofFlat]
    cases h : σ.bufs.tan b with
    | some db =>
      rw [h] at this
      simp only [Expr.eval, Expr.prim_eval hc hρ.prim, SmallTensor.Lemmas.getFlat_ofFlat]
      exact this
    | none =>
      rw [h] at this
      simp only [Expr.eval, Lemmas.getFlat_const]
      exact this
  | litInt n => exact .of_eventually_const' rfl (.of_forall fun _ => rfl)
  | litNat n => exact HasTan.const _
  | litSci a s e => exact HasTan.const _
  | litBool b => exact .of_eventually_const' rfl (.of_forall fun _ => rfl)
  | runa op a ih =>
    have ha : HasTan p₀ dp (fun p => a.eval (c p) (ρ p)) ((a.tan σ m).eval c' ρ') := ih hs.1
    have := op.hasTan ha hs.2
    show HasTan p₀ dp _ ((op.tan (a.prim σ m) (a.tan σ m)).eval c' ρ')
    rw [RUn.eval_tan, Expr.prim_eval hc hρ.prim]
    exact this
  | rbin op a b iha ihb =>
    have ha : HasTan p₀ dp (fun p => a.eval (c p) (ρ p)) ((a.tan σ m).eval c' ρ') := iha hs.1
    have hb : HasTan p₀ dp (fun p => b.eval (c p) (ρ p)) ((b.tan σ m).eval c' ρ') := ihb hs.2.1
    have := op.hasTan ha hb hs.2.2
    show HasTan p₀ dp _ ((op.tan (a.prim σ m) (b.prim σ m) (a.tan σ m) (b.tan σ m)).eval c' ρ')
    rw [RBin.eval_tan, Expr.prim_eval hc hρ.prim, Expr.prim_eval hc hρ.prim]
    exact this
  | ineg a ih =>
    have ha := TyRel.eventually_const rfl (ih hs)
    exact .of_eventually_const' rfl (ha.mono fun p hp => by simp only [Expr.eval, hp])
  | ibin op a b iha ihb =>
    have ha := TyRel.eventually_const rfl (iha hs.1)
    have hb := TyRel.eventually_const rfl (ihb hs.2)
    exact .of_eventually_const' rfl ((ha.and hb).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2])
  | rcmp op a b iha ihb =>
    exact .of_eventually_const' rfl (op.eventually_const (iha hs.1) (ihb hs.2.1) hs.2.2)
  | icmp op a b iha ihb =>
    have ha := TyRel.eventually_const rfl (iha hs.1)
    have hb := TyRel.eventually_const rfl (ihb hs.2)
    exact .of_eventually_const' rfl ((ha.and hb).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2])
  | not a ih =>
    have ha := TyRel.eventually_const rfl (ih hs)
    exact .of_eventually_const' rfl (ha.mono fun p hp => by simp only [Expr.eval, hp])
  | and a b iha ihb =>
    have ha := TyRel.eventually_const rfl (iha hs.1)
    have hb := TyRel.eventually_const rfl (ihb hs.2)
    exact .of_eventually_const' rfl ((ha.and hb).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2])
  | or a b iha ihb =>
    have ha := TyRel.eventually_const rfl (iha hs.1)
    have hb := TyRel.eventually_const rfl (ihb hs.2)
    exact .of_eventually_const' rfl ((ha.and hb).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2])
  | select k a b ihk iha ihb =>
    have hk := TyRel.eventually_const rfl (ihk hs.1)
    simp only [Expr.tan, Expr.eval, Expr.prim_eval hc hρ.prim]
    cases hkv : k.eval (c p₀) (ρ p₀) with
    | true =>
      exact TyRel.congr (hk.mono fun p hp => by simp only [hp, hkv, Bool.cond_true]) (iha (hs.2.1 hkv))
    | false =>
      exact TyRel.congr (hk.mono fun p hp => by simp only [hp, hkv, Bool.cond_false]) (ihb (hs.2.2 hkv))
  | toReal a ih =>
    have ha := TyRel.eventually_const rfl (ih hs)
    exact HasTan.of_eventually_const (ha.mono fun p hp => by simp only [Expr.eval, hp])
  | vofFn f ih =>
    intro k
    simp only [Expr.tan, Expr.eval, SmallTensor.Lemmas.getFlat_ofFlat]
    exact ih k (hs k)
  | vconst a ih =>
    intro k
    simp only [Expr.tan, Expr.eval, Lemmas.getFlat_const]
    exact ih hs
  | vuna op a ih =>
    intro k
    have ha := ih hs.1 k
    have := op.hasTan ha (hs.2 k)
    simp only [Expr.eval, Lemmas.getFlat_vmap]
    cases op <;>
      simpa only [Expr.tan, Expr.eval, Lemmas.getFlat_vmap, SmallTensor.Lemmas.getFlat_ofFlat, RUn.eval_tan,
        Expr.prim_eval hc hρ.prim, Lemmas.vcomp_natCast _ _ k.isLt, Fin.eta, RUn.tanVal, RUn.eval] using this
  | vbin op a b iha ihb =>
    intro k
    have ha := iha hs.1 k
    have hb := ihb hs.2.1 k
    have := op.hasTan ha hb (hs.2.2 k)
    simp only [Expr.eval, Lemmas.getFlat_vzip]
    cases op <;>
      simpa only [Expr.tan, Expr.eval, Lemmas.getFlat_vzip, SmallTensor.Lemmas.getFlat_ofFlat, RBin.eval_tan,
        Expr.prim_eval hc hρ.prim, Lemmas.vcomp_natCast _ _ k.isLt, Fin.eta, RBin.tanVal, RBin.eval] using this
  | @comp r s a k iha ihk =>
    have hk := TyRel.eventually_const rfl (ihk hs.2)
    show HasTan p₀ dp _ _
    simp only [Expr.tan, Expr.eval, Expr.prim_eval hc hρ.prim]
    by_cases hin : 0 ≤ k.eval (c p₀) (ρ p₀) ∧ (k.eval (c p₀) (ρ p₀)).toNat < s.numel
    · refine HasTan.congr (g := fun p => (a.eval (c p) (ρ p)).getFlat ⟨_, hin.2⟩)
        (hk.mono fun p hp => by simp only [vcomp, hp, hin, and_self, dite_true]) ?_
      simpa only [vcomp, hin, and_self, dite_true] using iha hs.1 ⟨_, hin.2⟩
    · refine HasTan.congr (g := fun _ => 0) (hk.mono fun p hp => by simp only [vcomp, hp, hin, dite_false]) ?_
      simpa only [vcomp, hin, dite_false] using HasTan.const 0
  | call f xs ih =>
    obtain ⟨hs1, hs2⟩ := hs
    cases hfind : PrimRule.find σ.rules f.name with
    | none =>
      rw [hfind] at hs2
      have hx : ∀ i, ∀ᶠ p in 𝓝 p₀, (xs i).eval (c p) (ρ p) = (xs i).eval (c p₀) (ρ p₀) :=
        fun i => TyRel.eventually_const (hs2 i) (ih i (hs1 i))
      have ev : ∀ᶠ p in 𝓝 p₀, (Expr.call f xs).eval (c p) (ρ p) = (Expr.call f xs).eval (c p₀) (ρ p₀) :=
        (eventually_all.mpr hx).mono fun p hp => by
          simp only [Expr.eval]
          rw [show (fun i => (xs i).eval (c p) (ρ p)) = fun i => (xs i).eval (c p₀) (ρ p₀) from funext hp]
      simp only [Expr.tan, hfind]
      exact (TyRel.of_eventually_const ev).zeroOr c' ρ' _
    | some r =>
      rw [hfind] at hs2
      simp only [Expr.tan, hfind]
      exact hr r (List.mem_of_find?_eq_some hfind) P p₀ dp c' ρ' _ _ f _ _ _
        (fun i p => (xs i).eval (c p) (ρ p)) (fun i => Expr.prim_eval hc hρ.prim (xs i))
        (fun i => ih i (hs1 i)) hs2
  | dot a b iha ihb =>
    have h := Lemmas.hasTan_sumFn _ _ _ fun k => (iha hs.1 k).mul (ihb hs.2 k)
    show HasTan p₀ dp _ _
    simp only [Expr.tan, Expr.eval, RBin.eval, vdot, Expr.prim_eval hc hρ.prim]
    rw [← Lemmas.sumFn_add]
    exact h

end KernelLang
