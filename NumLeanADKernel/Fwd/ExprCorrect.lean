/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.Tangent
public import NumLeanADKernel.Fwd.Smooth
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.Run.SharedLemmas

/-!
# The tangent of an expression is its derivative

For a family of contexts and environments that the derivative program's context and environment follow
(`CtxRel`, `VMap.Rel`):

* `Expr.prim_eval`: the renamed expression has the value of the expression at the point;
* `Expr.tan_correct`: under `Expr.Smooth`, the value of the tangent expression is the tangent of the family of
  values of the expression (`TyRel`).
-/

@[expose] public section

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

attribute [local instance] nnfOfOps

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace R P] {p₀ dp : P}
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {S S' : Sig} {Γ Γ' : List Ty}

/-! ### The operations -/

/-- The value of the tangent of a unary operation. -/
def RUn.tanVal (op : RUn) (a da : R) : R :=
  match op with
  | .neg => -da
  | .abs => bif Cmp.evalReal .lt a (litNatVal 0) then -da else da
  | .sqrt => da / (litNatVal 2 * ROps.sqrt a)
  | .exp => da * ROps.exp a
  | .log => da / a
  | .sin => da * ROps.cos a
  | .cos => -(da * ROps.sin a)
  | .npow n => litNatVal n * RUn.eval (.npow (n - 1)) a * da

/-- The value of the tangent of a binary operation. -/
def RBin.tanVal (op : RBin) (a b da db : R) : R :=
  match op with
  | .add => da + db
  | .sub => da - db
  | .mul => da * b + a * db
  | .div => (da * b - a * db) / (b * b)
  | .min => bif Cmp.evalReal .le a b then da else db
  | .max => bif Cmp.evalReal .le a b then db else da

omit [ToReal R] [LawfulROps R] in
theorem RUn.eval_tan (c : Ctx R S) (ρ : Env R Γ) (op : RUn) (a da : Expr S Γ .real) :
    (op.tan a da).eval c ρ = op.tanVal (a.eval c ρ) (da.eval c ρ) := by
  cases op <;> rfl

omit [ToReal R] [LawfulROps R] in
theorem RBin.eval_tan (c : Ctx R S) (ρ : Env R Γ) (op : RBin) (a b da db : Expr S Γ .real) :
    (op.tan a b da db).eval c ρ = op.tanVal (a.eval c ρ) (b.eval c ρ) (da.eval c ρ) (db.eval c ρ) := by
  cases op <;> rfl

/-! The order of a lawful real scalar is the order of its real numbers. -/

theorem Lemmas.le_iff_toReal (a b : R) : a ≤ b ↔ toReal a ≤ toReal b := by
  show RCOps.le (R := R) (K := R) a b ↔ _
  rw [LawfulRCOps.le_iff_re_im (K := R), LawfulROps.re_eq, LawfulROps.re_eq, LawfulROps.im_eq_zero,
    LawfulROps.im_eq_zero]
  simp

theorem Lemmas.lt_iff_toReal (a b : R) : a < b ↔ toReal a < toReal b := by
  have h : a < b ↔ a ≤ b ∧ ¬b ≤ a := LawfulRCOps.lt_iff_le_not_ge (K := R) a b
  have h1 := Lemmas.le_iff_toReal a b
  have h2 := Lemmas.le_iff_toReal b a
  constructor
  · intro hab
    obtain ⟨x, y⟩ := h.mp hab
    exact lt_of_le_not_ge (h1.mp x) fun c => y (h2.mpr c)
  · intro hab
    exact h.mpr ⟨h1.mpr hab.le, fun c => absurd (h2.mp c) (not_le.mpr hab)⟩

theorem Lemmas.toReal_zero : toReal (0 : R) = 0 := LawfulRCOps.toReal_zero (K := R)

theorem Lemmas.evalReal_lt (x y : R) : Cmp.evalReal .lt x y = true ↔ toReal x < toReal y := by
  show decide (x < y) = true ↔ _
  rw [decide_eq_true_iff]
  exact Lemmas.lt_iff_toReal x y

theorem Lemmas.evalReal_le (x y : R) : Cmp.evalReal .le x y = true ↔ toReal x ≤ toReal y := by
  show decide (x ≤ y) = true ↔ _
  rw [decide_eq_true_iff]
  exact Lemmas.le_iff_toReal x y

theorem Lemmas.toReal_ne {x y : R} (h : x ≠ y) : toReal x ≠ toReal y :=
  fun e => h (LawfulROps.toReal_injective e)

/-- The literal `n` in the model is the cast of `n`. -/
theorem Lemmas.litNatVal_eq_cast (n : Nat) : (litNatVal n : R) = (n : R) := by
  match n with
  | 0 => exact Nat.cast_zero.symm
  | 1 => exact Nat.cast_one.symm
  | _ + 2 => rfl

theorem RUn.hasTan (op : RUn) {f : P → R} {df : R} (hf : HasTan p₀ dp f df) (hs : op.SmoothAt (f p₀)) :
    HasTan p₀ dp (fun p => op.eval (f p)) (op.tanVal (f p₀) df) := by
  cases op with
  | neg => exact hf.neg
  | abs =>
    have hs : toReal (f p₀) ≠ 0 := by
      have := Lemmas.toReal_ne (show f p₀ ≠ 0 from hs)
      rwa [Lemmas.toReal_zero] at this
    have hc := Lemmas.continuous_toReal.continuousAt.comp hf.continuousAt
    rcases lt_or_gt_of_ne hs with h | h
    · have ev : ∀ᶠ p in 𝓝 p₀, toReal (f p) < 0 := hc.eventually_lt continuousAt_const h
      have : HasTan p₀ dp (fun p => RUn.eval .abs (f p)) (-df) :=
        HasTan.congr (ev.mono fun p hp => LawfulROps.toReal_injective (by
          show toReal (ROps.abs (f p)) = toReal (-f p)
          rw [LawfulROps.toReal_abs, LawfulRCOps.toReal_neg (K := R), abs_of_neg hp])) hf.neg
      have e : Cmp.evalReal .lt (f p₀) (litNatVal 0) = true :=
        (Lemmas.evalReal_lt _ _).mpr (by rw [show (litNatVal 0 : R) = 0 from rfl, Lemmas.toReal_zero]; exact h)
      simpa only [RUn.tanVal, e, Bool.cond_true] using this
    · have ev : ∀ᶠ p in 𝓝 p₀, 0 < toReal (f p) := continuousAt_const.eventually_lt hc h
      have : HasTan p₀ dp (fun p => RUn.eval .abs (f p)) df :=
        HasTan.congr (ev.mono fun p hp => LawfulROps.toReal_injective (by
          show toReal (ROps.abs (f p)) = toReal (f p)
          rw [LawfulROps.toReal_abs, abs_of_pos hp])) hf
      have e : Cmp.evalReal .lt (f p₀) (litNatVal 0) = false :=
        Bool.eq_false_iff.mpr fun e => by
          have := (Lemmas.evalReal_lt _ _).mp e
          rw [show (litNatVal 0 : R) = 0 from rfl, Lemmas.toReal_zero] at this
          exact absurd this (not_lt.mpr h.le)
      simpa only [RUn.tanVal, e, Bool.cond_false] using this
  | sqrt =>
    have hs : toReal (f p₀) ≠ 0 := by
      have := Lemmas.toReal_ne (show f p₀ ≠ 0 from hs)
      rwa [Lemmas.toReal_zero] at this
    have : HasTan p₀ dp (fun p => RUn.eval .sqrt (f p)) _ := hf.comp (NumLeanAD.Scalar.hasDerivAt_sqrt (f p₀) hs)
    have e : df / (litNatVal 2 * ROps.sqrt (f p₀)) = df * (1 / (2 * ROps.sqrt (f p₀))) := by
      rw [show (litNatVal 2 : R) = ((2 : Nat) : R) from rfl, Nat.cast_ofNat, mul_one_div]
    show HasTan p₀ dp _ (df / (litNatVal 2 * ROps.sqrt (f p₀)))
    rw [e]
    exact this
  | exp => exact hf.comp (NumLeanAD.Scalar.hasDerivAt_exp (f p₀))
  | log =>
    have hs : toReal (f p₀) ≠ 0 := by
      have := Lemmas.toReal_ne (show f p₀ ≠ 0 from hs)
      rwa [Lemmas.toReal_zero] at this
    have : HasTan p₀ dp (fun p => RUn.eval .log (f p)) _ := hf.comp (NumLeanAD.Scalar.hasDerivAt_log (f p₀) hs)
    show HasTan p₀ dp _ (df / f p₀)
    rw [div_eq_mul_inv]
    exact this
  | sin => exact hf.comp (NumLeanAD.Scalar.hasDerivAt_sin (f p₀))
  | cos =>
    have : HasTan p₀ dp (fun p => RUn.eval .cos (f p)) _ := hf.comp (NumLeanAD.Scalar.hasDerivAt_cos (f p₀))
    show HasTan p₀ dp _ (-(df * ROps.sin (f p₀)))
    rw [← mul_neg]
    exact this
  | npow n =>
    have : HasTan p₀ dp (fun p => RUn.eval (.npow n) (f p)) _ := hf.comp (hasDerivAt_pow n (f p₀))
    show HasTan p₀ dp _ (litNatVal n * RUn.eval (.npow (n - 1)) (f p₀) * df)
    rw [Lemmas.litNatVal_eq_cast, mul_comm]
    exact this

theorem RBin.hasTan (op : RBin) {f g : P → R} {df dg : R} (hf : HasTan p₀ dp f df) (hg : HasTan p₀ dp g dg)
    (hs : op.SmoothAt (f p₀) (g p₀)) :
    HasTan p₀ dp (fun p => op.eval (f p) (g p)) (op.tanVal (f p₀) (g p₀) df dg) := by
  cases op with
  | add => exact hf.add hg
  | sub => exact hf.sub hg
  | mul => exact hf.mul hg
  | div => exact hf.div hg hs
  | min =>
    have hs := Lemmas.toReal_ne (show f p₀ ≠ g p₀ from hs)
    rcases lt_or_gt_of_ne hs with h | h
    · have : HasTan p₀ dp (fun p => RBin.eval .min (f p) (g p)) df :=
        HasTan.congr ((hf.eventually_lt hg h).mono fun p hp => LawfulROps.toReal_injective (by
          show toReal (ROps.min (f p) (g p)) = toReal (f p)
          rw [LawfulROps.toReal_min, min_eq_left hp.le])) hf
      have e : Cmp.evalReal .le (f p₀) (g p₀) = true := (Lemmas.evalReal_le _ _).mpr h.le
      simpa only [RBin.tanVal, e, Bool.cond_true] using this
    · have : HasTan p₀ dp (fun p => RBin.eval .min (f p) (g p)) dg :=
        HasTan.congr ((hg.eventually_lt hf h).mono fun p hp => LawfulROps.toReal_injective (by
          show toReal (ROps.min (f p) (g p)) = toReal (g p)
          rw [LawfulROps.toReal_min, min_eq_right hp.le])) hg
      have e : Cmp.evalReal .le (f p₀) (g p₀) = false :=
        Bool.eq_false_iff.mpr fun e => absurd ((Lemmas.evalReal_le _ _).mp e) (not_le.mpr h)
      simpa only [RBin.tanVal, e, Bool.cond_false] using this
  | max =>
    have hs := Lemmas.toReal_ne (show f p₀ ≠ g p₀ from hs)
    rcases lt_or_gt_of_ne hs with h | h
    · have : HasTan p₀ dp (fun p => RBin.eval .max (f p) (g p)) dg :=
        HasTan.congr ((hf.eventually_lt hg h).mono fun p hp => LawfulROps.toReal_injective (by
          show toReal (ROps.max (f p) (g p)) = toReal (g p)
          rw [LawfulROps.toReal_max, max_eq_right hp.le])) hg
      have e : Cmp.evalReal .le (f p₀) (g p₀) = true := (Lemmas.evalReal_le _ _).mpr h.le
      simpa only [RBin.tanVal, e, Bool.cond_true] using this
    · have : HasTan p₀ dp (fun p => RBin.eval .max (f p) (g p)) df :=
        HasTan.congr ((hg.eventually_lt hf h).mono fun p hp => LawfulROps.toReal_injective (by
          show toReal (ROps.max (f p) (g p)) = toReal (f p)
          rw [LawfulROps.toReal_max, max_eq_left hp.le])) hf
      have e : Cmp.evalReal .le (f p₀) (g p₀) = false :=
        Bool.eq_false_iff.mpr fun e => absurd ((Lemmas.evalReal_le _ _).mp e) (not_le.mpr h)
      simpa only [RBin.tanVal, e, Bool.cond_false] using this

/-- **The tangent of a binary operation, with its condition asked for by the activity of the operands**
(`RBin.asks`): a quotient by a family that is constant near the point needs no condition, since a quotient by zero
is zero. -/
theorem RBin.hasTan' (op : RBin) {aa ba : Bool} {f g : P → R} {df dg : R} (hf : HasTan p₀ dp f df)
    (hg : HasTan p₀ dp g dg) (hgc : ba = false → ∀ᶠ p in 𝓝 p₀, g p = g p₀) (hact : (aa || ba) = true)
    (hs : op.asks aa ba = true → op.SmoothAt (f p₀) (g p₀)) :
    HasTan p₀ dp (fun p => op.eval (f p) (g p)) (op.tanVal (f p₀) (g p₀) df dg) := by
  cases op with
  | add => exact RBin.hasTan .add hf hg (hs hact)
  | sub => exact RBin.hasTan .sub hf hg (hs hact)
  | mul => exact RBin.hasTan .mul hf hg (hs hact)
  | min => exact RBin.hasTan .min hf hg (hs hact)
  | max => exact RBin.hasTan .max hf hg (hs hact)
  | div =>
    cases ba with
    | true => exact RBin.hasTan .div hf hg (hs rfl)
    | false =>
      have hc := hgc rfl
      obtain rfl := hg.eq_zero_of_eventually_const hc
      by_cases h0 : g p₀ = 0
      · have : HasTan p₀ dp (fun p => RBin.eval .div (f p) (g p)) 0 :=
          HasTan.congr (g := fun _ => 0)
            (hc.mono fun p hp => by show f p / g p = 0; rw [hp, h0, div_zero]) (HasTan.const 0)
        simpa only [RBin.tanVal, h0, mul_zero, sub_self, zero_div] using this
      · exact RBin.hasTan .div hf hg h0

/-- A comparison `<` or `≤` of two families of reals that differ at the point is constant near it. -/
theorem Cmp.eventually_const (op : Cmp) {f g : P → R} {df dg : R} (hf : HasTan p₀ dp f df)
    (hg : HasTan p₀ dp g dg) (hs : op.SmoothAt (f p₀) (g p₀)) :
    ∀ᶠ p in 𝓝 p₀, op.evalReal (f p) (g p) = op.evalReal (f p₀) (g p₀) := by
  cases op with
  | eq => exact hs.elim
  | ne => exact hs.elim
  | lt =>
    have hs := Lemmas.toReal_ne (show f p₀ ≠ g p₀ from hs)
    rcases lt_or_gt_of_ne hs with h | h
    · refine (hf.eventually_lt hg h).mono fun p hp => ?_
      rw [(Lemmas.evalReal_lt _ _).mpr hp, (Lemmas.evalReal_lt _ _).mpr h]
    · refine (hg.eventually_lt hf h).mono fun p hp => ?_
      rw [Bool.eq_false_iff.mpr fun e => absurd ((Lemmas.evalReal_lt _ _).mp e) (not_lt.mpr hp.le),
        Bool.eq_false_iff.mpr fun e => absurd ((Lemmas.evalReal_lt _ _).mp e) (not_lt.mpr h.le)]
  | le =>
    have hs := Lemmas.toReal_ne (show f p₀ ≠ g p₀ from hs)
    rcases lt_or_gt_of_ne hs with h | h
    · refine (hf.eventually_lt hg h).mono fun p hp => ?_
      rw [(Lemmas.evalReal_le _ _).mpr hp.le, (Lemmas.evalReal_le _ _).mpr h.le]
    · refine (hg.eventually_lt hf h).mono fun p hp => ?_
      rw [Bool.eq_false_iff.mpr fun e => absurd ((Lemmas.evalReal_le _ _).mp e) (not_le.mpr hp),
        Bool.eq_false_iff.mpr fun e => absurd ((Lemmas.evalReal_le _ _).mp e) (not_le.mpr h)]

/-! ### Reads -/

namespace VMap

variable {m : VMap Γ Γ'} {B : P → Bufs R Γ} {B' : Bufs R Γ'}

theorem BufsRel.read_prim (h : m.BufsRel p₀ dp B B') {τ : Ty} (b : Var Γ τ) (i : Int) :
    (B'.get (m.prim b)).read i = ((B p₀).get b).read i := by
  simp only [BufView.read, (h.size b).self_of_nhds]
  by_cases hin : 0 ≤ i ∧ i.toNat < (B'.get (m.prim b)).size
  · simp only [hin, and_self, ite_true, h.prim b _ hin.2]
  · simp only [hin, ite_false]

/-- A read at an index that is constant near the point: the tangent is read from the tangent buffer; a buffer
without one is constant near the point, and so is the read. -/
theorem BufsRel.read_tan (h : m.BufsRel p₀ dp B B') {τ : Ty} (b : Var Γ τ) {i : P → Int}
    (hi : ∀ᶠ p in 𝓝 p₀, i p = i p₀) :
    match m.tan b with
    | some db => TyRel p₀ dp τ (fun p => ((B p).get b).read (i p)) ((B'.get db).read (i p₀))
    | none => ∀ᶠ p in 𝓝 p₀, ((B p).get b).read (i p) = ((B p₀).get b).read (i p₀) := by
  by_cases hin : 0 ≤ i p₀ ∧ (i p₀).toNat < (B'.get (m.prim b)).size
  · have ev : (fun p => ((B p).get b).read (i p)) =ᶠ[𝓝 p₀] fun p => ((B p).get b).get (i p₀).toNat :=
      (hi.and (h.size b)).mono fun p hp => by simp only [BufView.read, hp.1, hp.2, hin, and_self, ite_true]
    have := h.tan b (i p₀).toNat hin.2
    unfold TanBufRel at this
    cases hb : m.tan b with
    | none =>
      rw [hb] at this
      filter_upwards [ev, this] with p hp1 hp2
      rw [hp1, hp2]
      exact ev.self_of_nhds.symm
    | some db =>
      rw [hb] at this
      refine TyRel.congr ev ?_
      simpa only [BufView.read, h.tsize b db hb, hin, and_self, ite_true] using this
  · have ev : (fun p => ((B p).get b).read (i p)) =ᶠ[𝓝 p₀] fun _ => τ.zero :=
      (hi.and (h.size b)).mono fun p hp => by simp only [BufView.read, hp.1, hp.2, hin, ite_false]
    cases hb : m.tan b with
    | none =>
      filter_upwards [ev] with p hp
      rw [hp]
      exact ev.self_of_nhds.symm
    | some db =>
      refine TyRel.congr ev ?_
      simp only [BufView.read, h.tsize b db hb, hin, ite_false]
      exact TyRel.const _

end VMap

/-! ### Expressions -/

omit [ToReal R] [LawfulROps R] in
theorem Expr.eval_zeroOr (c : Ctx R S) (ρ : Env R Γ) {τ : Ty} (hτ : τ.isDiff = true) (e : Expr S Γ τ) :
    (Expr.zeroOr τ e).eval c ρ = τ.zero := by
  cases τ with
  | real => rfl
  | arr s =>
    apply Lemmas.SmallTensor.ext_flat
    intro k
    show (SmallTensor.const (0 : R) : SmallTensor R s).getFlat k = (0 : SmallTensor R s).getFlat k
    simp [SmallTensor.getFlat]
  | _ => simp [Ty.isDiff] at hτ

/-- A tangent that is zero, as the value of `zeroOr`. -/
theorem TyRel.zeroOr {τ : Ty} {f : P → τ.denote R} (h : TyRel p₀ dp τ f τ.zero) (c : Ctx R S) (ρ : Env R Γ)
    (e : Expr S Γ τ) : TyRel p₀ dp τ f ((Expr.zeroOr τ e).eval c ρ) := by
  by_cases hτ : τ.isDiff = true
  · rw [Expr.eval_zeroOr c ρ hτ]; exact h
  · have hτ : τ.isDiff = false := by simpa using hτ
    exact TyRel.of_eventually_const' hτ (TyRel.eventually_const hτ h)

variable {σ : SMap S S'} {m : VMap Γ Γ'} {c : P → Ctx R S} {c' : Ctx R S'} {ρ : P → Env R Γ} {ρ' : Env R Γ'}

/-- **The renamed expression has the value of the expression at the point.** -/
theorem Expr.prim_eval (hc : CtxRel p₀ dp σ c c') {ρ₀ : Env R Γ}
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

theorem Lemmas.hasTan_sumUnr : ∀ (n : Nat) (F : Fin (n + 1) → P → R) (dF : Fin (n + 1) → R),
    (∀ k, HasTan p₀ dp (F k) (dF k)) → HasTan p₀ dp (fun p => sumUnr n fun k => F k p) (sumUnr n dF)
  | 0, _, _, h => h 0
  | n + 1, F, dF, h =>
    (Lemmas.hasTan_sumUnr n (fun k => F k.castSucc) (fun k => dF k.castSucc) fun k => h k.castSucc).add
      (h (Fin.last _))

theorem Lemmas.hasTan_foldl : ∀ (n : Nat) (F : Fin n → P → R) (dF : Fin n → R) (a : P → R) (da : R),
    (∀ k, HasTan p₀ dp (F k) (dF k)) → HasTan p₀ dp a da →
    HasTan p₀ dp (fun p => Fin.foldl n (fun acc i => acc + F i p) (a p)) (Fin.foldl n (fun acc i => acc + dF i) da)
  | 0, _, _, _, _, _, ha => by simpa using ha
  | n + 1, F, dF, a, da, h, ha => by
    simp only [Fin.foldl_succ_last]
    exact (Lemmas.hasTan_foldl n (fun k => F k.castSucc) (fun k => dF k.castSucc) a da (fun k => h k.castSucc) ha).add
      (h (Fin.last _))

theorem Lemmas.hasTan_sumFn (n : Nat) (F : Fin n → P → R) (dF : Fin n → R) (h : ∀ k, HasTan p₀ dp (F k) (dF k)) :
    HasTan p₀ dp (fun p => sumFn n fun k => F k p) (sumFn n dF) := by
  cases n with
  | zero => exact HasTan.const 0
  | succ n =>
    unfold sumFn
    by_cases hn : n + 1 ≤ 16
    · simp only [hn, ite_true]; exact Lemmas.hasTan_sumUnr n F dF h
    · simp only [hn, ite_false]; exact Lemmas.hasTan_foldl (n + 1) F dF (fun _ => 0) 0 h (HasTan.const 0)

theorem Lemmas.sumUnr_add : ∀ (n : Nat) (f g : Fin (n + 1) → R),
    sumUnr n (fun k => f k + g k) = sumUnr n f + sumUnr n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumUnr, Lemmas.sumUnr_add n]
    ring

theorem Lemmas.foldl_add_add : ∀ (n : Nat) (f g : Fin n → R) (a b : R),
    Fin.foldl n (fun acc i => acc + (f i + g i)) (a + b) =
      Fin.foldl n (fun acc i => acc + f i) a + Fin.foldl n (fun acc i => acc + g i) b
  | 0, _, _, _, _ => by simp
  | n + 1, f, g, a, b => by
    simp only [Fin.foldl_succ_last, Lemmas.foldl_add_add n]
    ring

theorem Lemmas.sumFn_add (n : Nat) (f g : Fin n → R) : sumFn n (fun k => f k + g k) = sumFn n f + sumFn n g := by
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
expression is the tangent of the family of values of `f`, in every model `R` with the lawful classes. This is the
proof that comes with a rule. -/
def PrimRule.Correct (r : PrimRule) : Prop :=
  ∀ (R : Type) [ROps R] [ToReal R] [LawfulROps R] (P : Type) [NormedAddCommGroup P] [NormedSpace R P] (p₀ dp : P)
    {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (args : List Ty) (ret : Ty)
    (f : Prim args ret) (xs dxs : (i : Fin args.length) → Expr S Γ (args.get i)) (fb : Expr S Γ ret)
    (X : (i : Fin args.length) → P → (args.get i).denote R),
    (∀ i, (xs i).eval c ρ = X i p₀) → (∀ i, TyRel p₀ dp (args.get i) (X i) ((dxs i).eval c ρ)) →
    r.ok args ret f (Env.ofFn args fun i => X i p₀) →
    TyRel p₀ dp ret (fun p => f.spec (Env.ofFn args fun i => X i p)) ((r.tan args ret xs dxs fb).eval c ρ)

/-! ### The theorem -/

/-- **The tangent expression computes the tangent, and an expression that is not active is constant near the
point**: along a family of runs that the derivative program follows, and when the evaluation at the point meets
no point without a derivative at an active operand. The two are proved together: a comparison of values that are
not active keeps its value because they are constant, and the tangent of an operation on such values is zero. -/
theorem Expr.tan_correct' (hr : ∀ r ∈ σ.rules, r.Correct) (hc : CtxRel p₀ dp σ c c') (hρ : m.Rel p₀ dp ρ ρ')
    {τ : Ty} (e : Expr S Γ τ) (hs : e.Smooth σ m (c p₀) (ρ p₀)) :
    TyRel p₀ dp τ (fun p => e.eval (c p) (ρ p)) ((e.tan σ m).eval c' ρ') ∧
    (e.active σ m = false → ∀ᶠ p in 𝓝 p₀, e.eval (c p) (ρ p) = e.eval (c p₀) (ρ p₀)) := by
  -- a value of a type without a derivative: constant near the point
  have disc : ∀ {τ : Ty} {f : P → τ.denote R} {dv : τ.denote R} {b : Bool}, τ.isDiff = false →
      (∀ᶠ p in 𝓝 p₀, f p = f p₀) →
      TyRel p₀ dp τ f dv ∧ (b = false → ∀ᶠ p in 𝓝 p₀, f p = f p₀) :=
    fun hτ h => ⟨TyRel.of_eventually_const' hτ h, fun _ => h⟩
  induction e with
  | var v =>
    have := hρ.tan v
    unfold VMap.TanRel at this
    simp only [Expr.tan, Expr.active]
    cases h : m.tan v with
    | some dv => rw [h] at this; exact ⟨this, fun h' => by simp at h'⟩
    | none => rw [h] at this; exact ⟨(TyRel.of_eventually_const this).zeroOr c' ρ' _, fun _ => this⟩
  | param v =>
    have := hc.params.tan v
    unfold VMap.TanRel at this
    simp only [Expr.tan, Expr.active]
    cases h : σ.params.tan v with
    | some dv => rw [h] at this; exact ⟨this, fun h' => by simp at h'⟩
    | none => rw [h] at this; exact ⟨(TyRel.of_eventually_const this).zeroOr c' ρ' _, fun _ => this⟩
  | gid => exact disc rfl (.of_forall fun p => by simp only [Expr.eval, hc.gid p, hc.gid p₀])
  | len b =>
    exact disc rfl ((hc.bufs.size b).mono fun p hp => by simp only [Expr.eval, hp, (hc.bufs.size b).self_of_nhds])
  | dim b k =>
    exact disc rfl ((hc.bufs.dims b).mono fun p hp => by simp only [Expr.eval, hp, (hc.bufs.dims b).self_of_nhds])
  | odim k => exact disc rfl (.of_forall fun p => by simp only [Expr.eval, hc.odims p, hc.odims p₀])
  | gaxis r k =>
    exact disc rfl (.of_forall fun p => by simp only [Expr.eval, hc.odims p, hc.odims p₀, hc.gid p, hc.gid p₀])
  | load b i ih =>
    have hi := TyRel.eventually_const rfl (ih hs).1
    have := hc.bufs.read_tan b hi
    simp only [Expr.tan, Expr.active]
    cases h : σ.bufs.tan b with
    | some db =>
      rw [h] at this
      exact ⟨by simpa only [Expr.eval, Expr.prim_eval hc hρ.prim] using this, fun h' => by simp at h'⟩
    | none => rw [h] at this; exact ⟨(TyRel.of_eventually_const this).zeroOr c' ρ' _, fun _ => this⟩
  | loadv b n i ih =>
    have hi := TyRel.eventually_const rfl (ih hs).1
    have hk := fun k : Fin n => hc.bufs.read_tan b (i := fun p => (n : Int) * i.eval (c p) (ρ p) + (k.val : Int))
      (hi.mono fun p hp => by simp only [hp])
    simp only [Expr.tan, Expr.active]
    cases h : σ.bufs.tan b with
    | some db =>
      refine ⟨fun k => ?_, fun h' => by simp at h'⟩
      have := hk k
      rw [h] at this
      simp only [Expr.eval, Expr.prim_eval hc hρ.prim, SmallTensor.Lemmas.getFlat_ofFlat]
      exact this
    | none =>
      have ev : ∀ᶠ p in 𝓝 p₀, (Expr.loadv b n i).eval (c p) (ρ p) = (Expr.loadv b n i).eval (c p₀) (ρ p₀) :=
        (eventually_all.mpr fun k => by have := hk k; rw [h] at this; exact this).mono fun p hp => by
          simp only [Expr.eval]
          congr 1
          funext k
          exact hp k
      exact ⟨(TyRel.of_eventually_const ev).zeroOr c' ρ' (.vconst (.litNat 0)), fun _ => ev⟩
  | litInt n => exact disc rfl (.of_forall fun _ => rfl)
  | litNat n => exact ⟨HasTan.const _, fun _ => .of_forall fun _ => rfl⟩
  | litSci a s e => exact ⟨HasTan.const _, fun _ => .of_forall fun _ => rfl⟩
  | litBool b => exact disc rfl (.of_forall fun _ => rfl)
  | runa op a ih =>
    cases hact : a.active σ m with
    | true =>
      have ha : HasTan p₀ dp (fun p => a.eval (c p) (ρ p)) ((a.tan σ m).eval c' ρ') := (ih hs.1).1
      have := op.hasTan ha (hs.2 hact)
      refine ⟨?_, fun h' => by simp [Expr.active, hact] at h'⟩
      simp only [Expr.tan, hact]
      show HasTan p₀ dp _ ((op.tan (a.prim σ m) (a.tan σ m)).eval c' ρ')
      rw [RUn.eval_tan, Expr.prim_eval hc hρ.prim]
      exact this
    | false =>
      have ev : ∀ᶠ p in 𝓝 p₀, (Expr.runa op a).eval (c p) (ρ p) = (Expr.runa op a).eval (c p₀) (ρ p₀) :=
        ((ih hs.1).2 hact).mono fun p hp => by simp only [Expr.eval, hp]
      refine ⟨?_, fun _ => ev⟩
      simp only [Expr.tan, hact]
      exact HasTan.of_eventually_const ev
  | rbin op a b iha ihb =>
    cases hact : (a.active σ m || b.active σ m) with
    | true =>
      have ha : HasTan p₀ dp (fun p => a.eval (c p) (ρ p)) ((a.tan σ m).eval c' ρ') := (iha hs.1).1
      have hb : HasTan p₀ dp (fun p => b.eval (c p) (ρ p)) ((b.tan σ m).eval c' ρ') := (ihb hs.2.1).1
      have := op.hasTan' ha hb (fun hb' => (ihb hs.2.1).2 hb') hact hs.2.2
      refine ⟨?_, fun h' => by simp [Expr.active, hact] at h'⟩
      simp only [Expr.tan, hact]
      show HasTan p₀ dp _ ((op.tan (a.prim σ m) (b.prim σ m) (a.tan σ m) (b.tan σ m)).eval c' ρ')
      rw [RBin.eval_tan, Expr.prim_eval hc hρ.prim, Expr.prim_eval hc hρ.prim]
      exact this
    | false =>
      obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp hact
      have ev : ∀ᶠ p in 𝓝 p₀, (Expr.rbin op a b).eval (c p) (ρ p) = (Expr.rbin op a b).eval (c p₀) (ρ p₀) :=
        (((iha hs.1).2 ha).and ((ihb hs.2.1).2 hb)).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2]
      refine ⟨?_, fun _ => ev⟩
      simp only [Expr.tan, hact]
      exact HasTan.of_eventually_const ev
  | ineg a ih =>
    have ha := TyRel.eventually_const rfl (ih hs).1
    exact disc rfl (ha.mono fun p hp => by simp only [Expr.eval, hp])
  | ibin op a b iha ihb =>
    have ha := TyRel.eventually_const rfl (iha hs.1).1
    have hb := TyRel.eventually_const rfl (ihb hs.2).1
    exact disc rfl ((ha.and hb).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2])
  | rcmp op a b iha ihb =>
    cases hact : (a.active σ m || b.active σ m) with
    | true => exact disc rfl (op.eventually_const (iha hs.1).1 (ihb hs.2.1).1 (hs.2.2 hact))
    | false =>
      obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp hact
      exact disc rfl ((((iha hs.1).2 ha).and ((ihb hs.2.1).2 hb)).mono fun p hp => by
        simp only [Expr.eval, hp.1, hp.2])
  | icmp op a b iha ihb =>
    have ha := TyRel.eventually_const rfl (iha hs.1).1
    have hb := TyRel.eventually_const rfl (ihb hs.2).1
    exact disc rfl ((ha.and hb).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2])
  | not a ih =>
    have ha := TyRel.eventually_const rfl (ih hs).1
    exact disc rfl (ha.mono fun p hp => by simp only [Expr.eval, hp])
  | and a b iha ihb =>
    have ha := TyRel.eventually_const rfl (iha hs.1).1
    have hb := TyRel.eventually_const rfl (ihb hs.2).1
    exact disc rfl ((ha.and hb).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2])
  | or a b iha ihb =>
    have ha := TyRel.eventually_const rfl (iha hs.1).1
    have hb := TyRel.eventually_const rfl (ihb hs.2).1
    exact disc rfl ((ha.and hb).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2])
  | select k a b ihk iha ihb =>
    have hk := TyRel.eventually_const rfl (ihk hs.1).1
    simp only [Expr.tan, Expr.eval, Expr.prim_eval hc hρ.prim, Expr.active, Bool.or_eq_false_iff]
    cases hkv : k.eval (c p₀) (ρ p₀) with
    | true =>
      have ev : (fun p => bif k.eval (c p) (ρ p) then a.eval (c p) (ρ p) else b.eval (c p) (ρ p)) =ᶠ[𝓝 p₀]
          fun p => a.eval (c p) (ρ p) := hk.mono fun p hp => by simp only [hp, hkv, Bool.cond_true]
      refine ⟨TyRel.congr ev (iha (hs.2.1 hkv)).1, fun h => ?_⟩
      filter_upwards [ev, (iha (hs.2.1 hkv)).2 h.1] with p hp1 hp2
      rw [hp1, hp2]
      rfl
    | false =>
      have ev : (fun p => bif k.eval (c p) (ρ p) then a.eval (c p) (ρ p) else b.eval (c p) (ρ p)) =ᶠ[𝓝 p₀]
          fun p => b.eval (c p) (ρ p) := hk.mono fun p hp => by simp only [hp, hkv, Bool.cond_false]
      refine ⟨TyRel.congr ev (ihb (hs.2.2 hkv)).1, fun h => ?_⟩
      filter_upwards [ev, (ihb (hs.2.2 hkv)).2 h.2] with p hp1 hp2
      rw [hp1, hp2]
      rfl
  | toReal a ih =>
    have ha := TyRel.eventually_const rfl (ih hs).1
    have ev : ∀ᶠ p in 𝓝 p₀, (Expr.toReal a).eval (c p) (ρ p) = (Expr.toReal a).eval (c p₀) (ρ p₀) :=
      ha.mono fun p hp => by simp only [Expr.eval, hp]
    exact ⟨HasTan.of_eventually_const ev, fun _ => ev⟩
  | vofFn f ih =>
    refine ⟨fun k => ?_, fun h => ?_⟩
    · simp only [Expr.tan, Expr.eval, SmallTensor.Lemmas.getFlat_ofFlat]
      exact (ih k (hs k)).1
    · simp only [Expr.active, List.any_eq_false, List.mem_finRange, forall_const, Bool.not_eq_true] at h
      refine (eventually_all.mpr fun j => (ih j (hs j)).2 (h j)).mono fun p hp => ?_
      simp only [Expr.eval]
      congr 1
      funext j
      exact hp j
  | vconst a ih =>
    refine ⟨fun k => ?_, fun h => ?_⟩
    · simp only [Expr.tan, Expr.eval, Lemmas.getFlat_const]
      exact (ih hs).1
    · exact ((ih hs).2 h).mono fun p hp => by simp only [Expr.eval, hp]
  | vuna op a ih =>
    cases hact : a.active σ m with
    | true =>
      refine ⟨fun k => ?_, fun h' => by simp [Expr.active, hact] at h'⟩
      have ha := (ih hs.1).1 k
      have := op.hasTan ha (hs.2 hact k)
      simp only [Expr.eval, Lemmas.getFlat_vmap]
      cases op <;>
        simpa only [Expr.tan, hact, Expr.eval, Lemmas.getFlat_vmap, SmallTensor.Lemmas.getFlat_ofFlat,
          RUn.eval_tan, Expr.prim_eval hc hρ.prim, Lemmas.vcomp_natCast _ _ k.isLt, Fin.eta, RUn.tanVal,
          RUn.eval] using this
    | false =>
      have ev : ∀ᶠ p in 𝓝 p₀, (Expr.vuna op a).eval (c p) (ρ p) = (Expr.vuna op a).eval (c p₀) (ρ p₀) :=
        ((ih hs.1).2 hact).mono fun p hp => by simp only [Expr.eval, hp]
      refine ⟨?_, fun _ => ev⟩
      simp only [Expr.tan, hact]
      exact (TyRel.of_eventually_const ev).zeroOr c' ρ' (.vconst (.litNat 0))
  | vbin op a b iha ihb =>
    cases hact : (a.active σ m || b.active σ m) with
    | true =>
      refine ⟨fun k => ?_, fun h' => by simp [Expr.active, hact] at h'⟩
      have ha := (iha hs.1).1 k
      have hb := (ihb hs.2.1).1 k
      have := op.hasTan' ha hb (fun hb' => ((ihb hs.2.1).2 hb').mono fun p hp => congrArg (·.getFlat k) hp) hact
        (fun h => hs.2.2 h k)
      simp only [Expr.eval, Lemmas.getFlat_vzip]
      cases op <;>
        simpa only [Expr.tan, hact, Expr.eval, Lemmas.getFlat_vzip, SmallTensor.Lemmas.getFlat_ofFlat,
          RBin.eval_tan, Expr.prim_eval hc hρ.prim, Lemmas.vcomp_natCast _ _ k.isLt, Fin.eta, RBin.tanVal,
          RBin.eval] using this
    | false =>
      obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp hact
      have ev : ∀ᶠ p in 𝓝 p₀, (Expr.vbin op a b).eval (c p) (ρ p) = (Expr.vbin op a b).eval (c p₀) (ρ p₀) :=
        (((iha hs.1).2 ha).and ((ihb hs.2.1).2 hb)).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2]
      refine ⟨?_, fun _ => ev⟩
      simp only [Expr.tan, hact]
      exact (TyRel.of_eventually_const ev).zeroOr c' ρ' (.vconst (.litNat 0))
  | @comp r s a k iha ihk =>
    have hk := TyRel.eventually_const rfl (ihk hs.2).1
    refine ⟨?_, fun h => ?_⟩
    · show HasTan p₀ dp _ _
      simp only [Expr.tan, Expr.eval, Expr.prim_eval hc hρ.prim]
      by_cases hin : 0 ≤ k.eval (c p₀) (ρ p₀) ∧ (k.eval (c p₀) (ρ p₀)).toNat < s.numel
      · refine HasTan.congr (g := fun p => (a.eval (c p) (ρ p)).getFlat ⟨_, hin.2⟩)
          (hk.mono fun p hp => by simp only [vcomp, hp, hin, and_self, dite_true]) ?_
        simpa only [vcomp, hin, and_self, dite_true] using (iha hs.1).1 ⟨_, hin.2⟩
      · refine HasTan.congr (g := fun _ => 0) (hk.mono fun p hp => by simp only [vcomp, hp, hin, dite_false]) ?_
        simpa only [vcomp, hin, dite_false] using HasTan.const 0
    · exact (hk.and ((iha hs.1).2 h)).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2]
  | @call args ret f xs ih =>
    obtain ⟨hs1, hs2⟩ := hs
    cases hact : ((List.finRange _).any fun i => (args.get i).isDiff && (xs i).active σ m) with
    | false =>
      have hall : ∀ i, ((args.get i).isDiff && (xs i).active σ m) = false := by
        simpa only [List.any_eq_false, List.mem_finRange, forall_const, Bool.not_eq_true] using hact
      have hx : ∀ i, ∀ᶠ p in 𝓝 p₀, (xs i).eval (c p) (ρ p) = (xs i).eval (c p₀) (ρ p₀) := fun i => by
        rcases Bool.and_eq_false_iff.mp (hall i) with h | h
        · exact TyRel.eventually_const h (ih i (hs1 i)).1
        · exact (ih i (hs1 i)).2 h
      have ev : ∀ᶠ p in 𝓝 p₀, (Expr.call f xs).eval (c p) (ρ p) = (Expr.call f xs).eval (c p₀) (ρ p₀) :=
        (eventually_all.mpr hx).mono fun p hp => by
          simp only [Expr.eval]
          rw [show (fun i => (xs i).eval (c p) (ρ p)) = fun i => (xs i).eval (c p₀) (ρ p₀) from funext hp]
      refine ⟨?_, fun _ => ev⟩
      simp only [Expr.tan, hact]
      exact (TyRel.of_eventually_const ev).zeroOr c' ρ' _
    | true =>
      have hs2 := hs2 hact
      refine ⟨?_, fun h' => by simp only [Expr.active, hact] at h'; cases h'⟩
      cases hfind : PrimRule.find σ.rules f.name with
      | none => rw [hfind] at hs2; exact hs2.elim
      | some r =>
        rw [hfind] at hs2
        simp only [Expr.tan, hact, hfind]
        exact hr r (List.mem_of_find?_eq_some hfind) R P p₀ dp c' ρ' _ _ f _ _ _
          (fun i p => (xs i).eval (c p) (ρ p)) (fun i => Expr.prim_eval hc hρ.prim (xs i))
          (fun i => (ih i (hs1 i)).1) hs2
  | dot a b iha ihb =>
    refine ⟨?_, fun h => ?_⟩
    · have h := Lemmas.hasTan_sumFn _ _ _ fun k => ((iha hs.1).1 k).mul ((ihb hs.2).1 k)
      show HasTan p₀ dp _ _
      simp only [Expr.tan, Expr.eval, RBin.eval, vdot, Expr.prim_eval hc hρ.prim]
      rw [← Lemmas.sumFn_add]
      exact h
    · obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp h
      exact (((iha hs.1).2 ha).and ((ihb hs.2).2 hb)).mono fun p hp => by simp only [Expr.eval, hp.1, hp.2]

/-- **The tangent expression computes the tangent.** -/
theorem Expr.tan_correct (hr : ∀ r ∈ σ.rules, r.Correct) (hc : CtxRel p₀ dp σ c c') (hρ : m.Rel p₀ dp ρ ρ')
    {τ : Ty} (e : Expr S Γ τ) (hs : e.Smooth σ m (c p₀) (ρ p₀)) :
    TyRel p₀ dp τ (fun p => e.eval (c p) (ρ p)) ((e.tan σ m).eval c' ρ') :=
  (Expr.tan_correct' hr hc hρ e hs).1

/-- **An expression that is not active is constant near the point.** -/
theorem Expr.eventually_const_of_inactive (hr : ∀ r ∈ σ.rules, r.Correct) (hc : CtxRel p₀ dp σ c c')
    (hρ : m.Rel p₀ dp ρ ρ') {τ : Ty} (e : Expr S Γ τ) (hs : e.Smooth σ m (c p₀) (ρ p₀))
    (ha : e.active σ m = false) : ∀ᶠ p in 𝓝 p₀, e.eval (c p) (ρ p) = e.eval (c p₀) (ρ p₀) :=
  (Expr.tan_correct' hr hc hρ e hs).2 ha

end NumLean.KernelLang
