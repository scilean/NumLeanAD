/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasVecFwdFDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The lambda-calculus and arithmetic rules of vectorized forward mode

`id`, `const`, `comp`, `let`; `Prod.mk`, `Prod.fst`, `Prod.snd`; `+`, `-`, `-·`, `•` of a scalar
function and a vector function, `*` of scalars. The rules of forward mode with the tangent a
batch: every linear step acts on the whole batch (`dy + dz` adds two batches, `y • dz + dY ⊗ z`
scales a batch and spreads one), proved column by column (`VecTangent.col`).
-/

@[expose] public section

namespace NumLeanAD

open VecTangent

variable
  {K : Type*} [RCLike K] {I : Type*}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {XI : Type*} [BatchOps XI] [SMul K XI] [VecTangent K I X XI]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {YI : Type*} [BatchOps YI] [SMul K YI] [VecTangent K I Y YI]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z]
  {ZI : Type*} [BatchOps ZI] [SMul K ZI] [VecTangent K I Z ZI]

namespace HasVecFwdFDeriv

@[data_synth]
theorem id_rule : HasVecFwdFDeriv K I (fun x : X => x) (fun x dX => (x, (dX : XI))) :=
  hasVecFwdFDeriv_from_hasFDerivAt (df := fun _ => ContinuousLinearMap.id K X)
    (fun x => hasFDerivAt_id x) (fun _ _ => rfl) (fun _ _ _ => rfl)

@[data_synth]
theorem const_rule (c : Y) :
    HasVecFwdFDeriv K I (fun _ : X => c) (fun _ (_ : XI) => (c, (0 : YI))) :=
  hasVecFwdFDeriv_from_hasFDerivAt (df := fun _ => 0)
    (fun x => hasFDerivAt_const c x) (fun _ _ => rfl) (fun _ _ i => by simp)

@[data_synth]
theorem comp_rule {g : X → Y} {f : Y → Z} {g' : X → XI → Y × YI} {f' : Y → YI → Z × ZI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I
      (fun x => f (g x))
      (fun x dX =>
        let' (y, dY) := g' x dX
        let' (z, dZ) := f' y dY
        (z, dZ)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (df := fun x => (df (g x)).comp (dg x))
    (fun x => (hfd (g x)).comp x (hgd x)) (fun x dX => ?_) (fun x dX i => ?_)
  · show (f' (g' x dX).1 (g' x dX).2).1 = f (g x)
    rw [hfv, hgv]
  · show col K (f' (g' x dX).1 (g' x dX).2).2 i = df (g x) (dg x (col K dX i))
    rw [← hfc, hgc, hgv]

@[data_synth]
theorem let_rule {g : X → Y} {f : Y → X → Z} {f' g'}
    (hg : HasVecFwdFDeriv K I g g')
    (hf : HasVecFwdFDeriv K I (fun yx : Y × X => f yx.1 yx.2) (XI := YI × XI) (YI := ZI) f') :
    HasVecFwdFDeriv K I
      (fun x =>
        let y := g x
        f y x)
      (fun x dX =>
        let' (y, dY) := g' x dX
        let' (z, dZ) := f' (y, x) (dY, dX)
        (z, dZ)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt
    (df := fun x => (df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X)))
    (fun x => (hfd (g x, x)).comp x (f := fun x => (g x, x)) ((hgd x).prodMk (hasFDerivAt_id x)))
    (fun x dX => ?_) (fun x dX i => ?_)
  · show (f' ((g' x dX).1, x) ((g' x dX).2, dX)).1 = f (g x) x
    rw [hfv, hgv]
  · show col K (f' ((g' x dX).1, x) ((g' x dX).2, dX)).2 i
      = df (g x, x) ((dg x).prod (ContinuousLinearMap.id K X) (col K dX i))
    rw [← hfc, hgv, col_prod]
    show df (g x, x) (col K (g' x dX).2 i, col K dX i) = _
    rw [← hgc]
    rfl

end HasVecFwdFDeriv

@[data_synth]
theorem Prod.mk.arg_a0a1.HasVecFwdFDeriv_comp_rule
    {f : X → Y} {g : X → Z} {f' : X → XI → Y × YI} {g' : X → XI → Z × ZI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I
      (fun x => (f x, g x))
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        ((y, z), (dY, dZ))) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (df := fun x => (df x).prod (dg x))
    (fun x => (hfd x).prodMk (hgd x)) (fun x dX => ?_) (fun x dX i => ?_)
  · show ((f' x dX).1, (g' x dX).1) = (f x, g x)
    rw [hfv, hgv]
  · show (col K (f' x dX).2 i, col K (g' x dX).2 i) = (df x (col K dX i), dg x (col K dX i))
    rw [← hfc, ← hgc]

@[data_synth]
theorem Prod.fst.arg_self.HasVecFwdFDeriv_proj_rule :
    HasVecFwdFDeriv K I
      (fun xy : X × Y => xy.1)
      (fun xy (dXY : XI × YI) => (xy.1, dXY.1)) :=
  hasVecFwdFDeriv_from_hasFDerivAt (df := fun _ => ContinuousLinearMap.fst K X Y)
    (fun _ => hasFDerivAt_fst) (fun _ _ => rfl) (fun _ _ _ => rfl)

@[data_synth]
theorem Prod.snd.arg_self.HasVecFwdFDeriv_proj_rule :
    HasVecFwdFDeriv K I
      (fun xy : X × Y => xy.2)
      (fun xy (dXY : XI × YI) => (xy.2, dXY.2)) :=
  hasVecFwdFDeriv_from_hasFDerivAt (df := fun _ => ContinuousLinearMap.snd K X Y)
    (fun _ => hasFDerivAt_snd) (fun _ _ => rfl) (fun _ _ _ => rfl)

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasVecFwdFDeriv_comp_rule
    {f g : X → Y} {f' g' : X → XI → Y × YI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I
      (fun x => f x + g x)
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y + z, dY + dZ)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (df := fun x => df x + dg x)
    (fun x => (hfd x).add (hgd x)) (fun x dX => ?_) (fun x dX i => ?_)
  · show (f' x dX).1 + (g' x dX).1 = f x + g x
    rw [hfv, hgv]
  · show col K ((f' x dX).2 + (g' x dX).2) i = df x (col K dX i) + dg x (col K dX i)
    rw [col_add, ← hfc, ← hgc]

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasVecFwdFDeriv_comp_rule
    {f g : X → Y} {f' g' : X → XI → Y × YI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I
      (fun x => f x - g x)
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y - z, dY - dZ)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (df := fun x => df x - dg x)
    (fun x => (hfd x).sub (hgd x)) (fun x dX => ?_) (fun x dX i => ?_)
  · show (f' x dX).1 - (g' x dX).1 = f x - g x
    rw [hfv, hgv]
  · show col K ((f' x dX).2 - (g' x dX).2) i = df x (col K dX i) - dg x (col K dX i)
    rw [col_sub, ← hfc, ← hgc]

@[data_synth]
theorem Neg.neg.arg_a0.HasVecFwdFDeriv_comp_rule
    {f : X → Y} {f' : X → XI → Y × YI} (hf : HasVecFwdFDeriv K I f f') :
    HasVecFwdFDeriv K I
      (fun x => -f x)
      (fun x dX =>
        let' (y, dY) := f' x dX
        (-y, -dY)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  refine hasVecFwdFDeriv_from_hasFDerivAt (df := fun x => -df x)
    (fun x => (hfd x).neg) (fun x dX => ?_) (fun x dX i => ?_)
  · show -(f' x dX).1 = -f x
    rw [hfv]
  · show col K (-(f' x dX).2) i = -df x (col K dX i)
    rw [col_neg, ← hfc]

variable {KI : Type*} [BatchOps KI] [SMul K KI] [VecTangent K I K KI]

/-- `f x • g x`: the batch `y • dZ` plus `dY` spread along `z` (`VecSpread.spread`, column `i` the
scalar `col K dY i` times `z`), the batch analogue of `dy • z`. -/
@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasVecFwdFDeriv_comp_rule [VecSpread K I KI Y YI]
    {f : X → K} {g : X → Y} {f' : X → XI → K × KI} {g' : X → XI → Y × YI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I
      (fun x => f x • g x)
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y • z, y • dZ + VecSpread.spread (K := K) (I := I) dY z)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt
    (df := fun x => f x • dg x + (df x).smulRight (g x))
    (fun x => (hfd x).smul (hgd x)) (fun x dX => ?_) (fun x dX i => ?_)
  · show (f' x dX).1 • (g' x dX).1 = f x • g x
    rw [hfv, hgv]
  · show col K ((f' x dX).1 • (g' x dX).2 + VecSpread.spread (K := K) (I := I) (f' x dX).2 (g' x dX).1) i
      = f x • dg x (col K dX i) + df x (col K dX i) • g x
    rw [col_add, col_smul, VecSpread.col_spread, ← hgc, ← hfc, hfv, hgv]

/-- `f x * g x` of scalars: `y • dZ + z • dY`. -/
@[data_synth]
theorem HMul.hMul.arg_a0a1.HasVecFwdFDeriv_comp_rule
    {f g : X → K} {f' g' : X → XI → K × KI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I
      (fun x => f x * g x)
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y * z, y • dZ + z • dY)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt
    (df := fun x => f x • dg x + g x • df x)
    (fun x => (hfd x).mul (hgd x)) (fun x dX => ?_) (fun x dX i => ?_)
  · show (f' x dX).1 * (g' x dX).1 = f x * g x
    rw [hfv, hgv]
  · show col K ((f' x dX).1 • (g' x dX).2 + (g' x dX).1 • (f' x dX).2) i
      = f x • dg x (col K dX i) + g x • df x (col K dX i)
    rw [col_add, col_smul, col_smul, ← hgc, ← hfc, hfv, hgv]

/-- `h (f x)` for a scalar function `h` with the derivative `c x` at `f x`: the batch scaled,
`c x • dY`; the rules of `⁻¹`, `^` and the division by a constant. -/
theorem HasVecFwdFDeriv.comp_scalar {f : X → K} {f' : X → XI → K × KI}
    (hf : HasVecFwdFDeriv K I f f') (h : K → K) (c : X → K) (hh : ∀ x, HasDerivAt h (c x) (f x)) :
    HasVecFwdFDeriv K I (fun x => h (f x))
      (fun x dX =>
        let' (y, dY) := f' x dX
        (h y, c x • dY)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  refine hasVecFwdFDeriv_from_hasFDerivAt (df := fun x => c x • df x)
    (fun x => (hh x).comp_hasFDerivAt x (hfd x)) (fun x dX => ?_) (fun x dX i => ?_)
  · show h (f' x dX).1 = h (f x)
    rw [hfv]
  · show col K (c x • (f' x dX).2) i = (c x • df x) (col K dX i)
    rw [col_smul, ← hfc]
    rfl

@[data_synth]
theorem Inv.inv.arg_a0.HasVecFwdFDeriv_rule {g : X → K} {g' : X → XI → K × KI}
    (hg : HasVecFwdFDeriv K I g g') (hg' : ∀ x, g x ≠ 0) :
    HasVecFwdFDeriv K I (fun x => (g x)⁻¹)
      (fun x dX =>
        let' (z, dZ) := g' x dX
        (z⁻¹, (-(z ^ 2)⁻¹) • dZ)) := by
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (HasVecFwdFDeriv.comp_scalar hg Inv.inv (fun x => -(g x ^ 2)⁻¹)
      fun x => hasDerivAt_inv (hg' x)) ?_
  funext x dX
  simp only [hg.1]

@[data_synth]
theorem HPow.hPow.arg_a0.HasVecFwdFDeriv_rule {f : X → K} {f' : X → XI → K × KI} (n : ℕ)
    (hf : HasVecFwdFDeriv K I f f') :
    HasVecFwdFDeriv K I (fun x => f x ^ n)
      (fun x dX =>
        let' (y, dY) := f' x dX
        (y ^ n, ((n : K) * y ^ (n - 1)) • dY)) := by
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (HasVecFwdFDeriv.comp_scalar hf (fun y => y ^ n) (fun x => (n : K) * f x ^ (n - 1))
      fun x => hasDerivAt_pow n (f x)) ?_
  funext x dX
  simp only [hf.1]

/-- The square: `2 * y` in place of the general rule's `↑2 * y ^ (2 - 1)`. -/
@[data_synth 1100]
theorem HPow.hPow.arg_a0.HasVecFwdFDeriv_sq_rule {f : X → K} {f' : X → XI → K × KI}
    (hf : HasVecFwdFDeriv K I f f') :
    HasVecFwdFDeriv K I (fun x => f x ^ 2)
      (fun x dX =>
        let' (y, dY) := f' x dX
        (y ^ 2, (2 * y) • dY)) := by
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using HPow.hPow.arg_a0.HasVecFwdFDeriv_rule 2 hf

@[data_synth]
theorem HDiv.hDiv.arg_a0.HasVecFwdFDeriv_comp_rule {f : X → K} (c : K)
    {f' : X → XI → K × KI} (hf : HasVecFwdFDeriv K I f f') :
    HasVecFwdFDeriv K I (fun x => f x / c)
      (fun x dX =>
        let' (y, dY) := f' x dX
        (y / c, c⁻¹ • dY)) := by
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (HasVecFwdFDeriv.comp_scalar hf (fun y => y / c) (fun _ => c⁻¹)
      fun x => by simpa only [one_div] using (hasDerivAt_id' (f x)).div_const c) ?_
  funext x dX
  simp only [hf.1]

/-- `f x / g x`: `z⁻¹ • dY - (y / z ^ 2) • dZ`. -/
@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasVecFwdFDeriv_comp_rule {f g : X → K} {f' g' : X → XI → K × KI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') (hg' : ∀ x, g x ≠ 0) :
    HasVecFwdFDeriv K I (fun x => f x / g x)
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y / z, z⁻¹ • dY - (y / z ^ 2) • dZ)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  have e : (fun x => f x / g x) = f * fun x => (g x)⁻¹ := funext fun x => div_eq_mul_inv _ _
  refine hasVecFwdFDeriv_from_hasFDerivAt
    (df := fun x => f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
      + (g x)⁻¹ • df x)
    (fun x => ?_) (fun x dX => ?_) (fun x dX i => ?_)
  · rw [e]
    exact (hfd x).mul ((hasFDerivAt_inv (hg' x)).comp x (hgd x))
  · show (f' x dX).1 / (g' x dX).1 = f x / g x
    rw [hfv, hgv]
  · show col K ((g' x dX).1⁻¹ • (f' x dX).2 - ((f' x dX).1 / (g' x dX).1 ^ 2) • (g' x dX).2) i = _
    rw [col_sub, col_smul, col_smul, ← hfc, ← hgc, hfv, hgv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
    have hz := hg' x
    field_simp
    ring

/-- `if c then f x else g x` with `c` independent of `x`: the branch taken (`Rules/NumLean/Ite.lean`
for the other relations). -/
@[data_synth]
theorem ite.arg_te.HasVecFwdFDeriv_rule (c : Prop) [Decidable c] (f g : X → Y)
    {f' g' : X → XI → Y × YI} (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I (fun x => if c then f x else g x)
      (fun x dX => if c then f' x dX else g' x dX) := by
  split <;> assumption

/-- `if h : c then f h x else g h x`: the branches under the proof binder. -/
@[data_synth]
theorem dite.arg_te.HasVecFwdFDeriv_rule (c : Prop) [Decidable c] (f : c → X → Y) (g : ¬c → X → Y)
    {f' : c → X → XI → Y × YI} {g' : ¬c → X → XI → Y × YI}
    (hf : ∀ h, HasVecFwdFDeriv K I (f h) (f' h)) (hg : ∀ h, HasVecFwdFDeriv K I (g h) (g' h)) :
    HasVecFwdFDeriv K I (fun x => if h : c then f h x else g h x)
      (fun x dX => if h : c then f' h x dX else g' h x dX) := by
  split
  · exact hf _
  · exact hg _

end NumLeanAD
