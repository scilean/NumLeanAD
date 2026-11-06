module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import NumLeanAD.Meta.Notation.LetPrime
public import NumLeanAD.Analysis.IsContinuousLinearMap
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
public import NumLeanAD.Meta.Tactic.DataSynth.Rule

@[expose] public section

namespace NumLeanAD

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z]

variable (K) in
@[data_synth out f' in f]
structure HasFwdFDeriv (f : X → Y) (f' : X → X → Y×Y) where
  val : ∀ x dx, (f' x dx).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
      (∀ x, HasFDerivAt f (df x) x)
      ∧
      (∀ x dx, df x dx = (f' x dx).2)


----------------------------------------------------------------------------------------------------
-- API for constructing and deconstructing HasFwdFDeriv -----------------------------------
----------------------------------------------------------------------------------------------------

theorem hasFwdFDeriv_from_hasFDerivAt {f : X → Y}
    {df : X → X →L[K] Y} (deriv : ∀ x, HasFDerivAt (𝕜:=K) f (df x) x)
    {f' : X → X → Y×Y} (simp : ∀ x dx, f' x dx = (f x, df x dx)) :
    HasFwdFDeriv K f f' := by
  constructor
  case val =>
    simp[simp]
  case deriv =>
    apply Exists.intro df
    simp_all

theorem hasFwdFDeriv_from_hasFwdFDeriv {f : X → Y}
    {f'} (deriv : HasFwdFDeriv K f f')
    {f''} (simp : f'' = f') :
    HasFwdFDeriv K f f'' := by rw[simp]; exact deriv

variable (K) in
/-- The value and the directional derivative: `fwdFDeriv K f x dx = (f x, fderiv K f x dx)`. -/
noncomputable
def fwdFDeriv (f : X → Y) (x dx : X) : Y×Y := (f x, fderiv K f x dx)

theorem fwdFDeriv_from_hasFwdFDeriv {f : X → Y} {f'}
    (hf : HasFwdFDeriv K f f') : fwdFDeriv K f = f' := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  funext x dx
  rw [fwdFDeriv, (hfd x).fderiv, hfd', ← hfv x dx]


----------------------------------------------------------------------------------------------------
-- Lambda Theorems ---------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------

namespace HasFwdFDeriv

@[data_synth]
theorem id_rule : HasFwdFDeriv K (fun x : X => x) (λ x dx => (x, dx)) := by
  apply hasFwdFDeriv_from_hasFDerivAt
  case deriv =>
    intro x
    apply hasFDerivAt_id
  case simp => simp

@[data_synth]
theorem const_rule (c : Y) : HasFwdFDeriv K (fun _ : X => c) (λ _ _ => (c, 0)) := by
  apply hasFwdFDeriv_from_hasFDerivAt
  case deriv =>
    intro x
    apply hasFDerivAt_const
  case simp => simp

@[data_synth]
theorem comp_rule {g : X → Y} {f : Y → Z} {g' : X → X → Y×Y} {f' : Y → Y → Z×Z}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f (g x))
      (fun x dx =>
        let' (y, dy) := g' x dx;
        let' (z, dz) := f' y dy;
        (z, dz)) := by
  obtain ⟨hfv,df,hfd,hfd'⟩ := hf
  obtain ⟨hgv,dg,hgd,hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt
  case deriv =>
    intro x
    exact (hfd (g x)).comp x (hgd x)
  case simp =>
    intros
    simp_all

@[data_synth]
theorem let_rule {g : X → Y} {f : Y → X → Z} {f' g'}
    (hg : HasFwdFDeriv K g g') (hf : HasFwdFDeriv K (fun yx : Y×X => f yx.1 yx.2) f') :
    HasFwdFDeriv K
      (fun x =>
        let y := g x
        f y x)
      (fun x dx =>
        let' (y, dy) := g' x dx
        let' (z, dz) := f' (y,x) (dy,dx)
        (z, dz)) := by
  obtain ⟨hfv,df,hfd,hfd'⟩ := hf
  obtain ⟨hgv,dg,hgd,hgd'⟩ := hg
  have hg' : HasFwdFDeriv K
    (fun x => (g x, x))
    (fun x dx => let' (y,dy) := g' x dx; ((y,x),(dy,dx))) := by
    apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => (dg x).prod (ContinuousLinearMap.id K X))
    · intro x
      exact (hgd x).prodMk (hasFDerivAt_id x)
    · intro x dx
      simp only [hgv, ← hgd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  obtain ⟨hgv',dg',hgd',hgd''⟩ := hg'
  apply hasFwdFDeriv_from_hasFDerivAt
  case deriv =>
    intro x
    exact (hfd (g x,x)).comp x (f:=fun x => (g x, x)) (hgd' x)
  case simp =>
    intros
    simp_all

/-- The eta-expanded `fun x i => f x i` is the shape the compiler recognizes. -/
@[data_synth]
theorem pi_rule {n : ℕ} {f : X → Fin n → Y} {f' : Fin n → X → X → Y×Y}
    (hf : ∀ i, HasFwdFDeriv K (f · i) (f' i)) :
    HasFwdFDeriv K (fun x i => f x i)
      (fun x dx =>
        Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Y) (fun _ => Y) (fun i => f' i x dx)) := by
  have hv : ∀ i x dx, (f' i x dx).1 = f x i := fun i => (hf i).val
  choose df hdf hdf' using fun i => (hf i).deriv
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => ContinuousLinearMap.pi fun i => df i x)
  · intro x
    refine hasFDerivAt_pi'.2 fun i => ?_
    rw [ContinuousLinearMap.proj_pi]
    exact hdf i x
  · intro x dx
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, hv, ← hdf']
    rfl

set_option linter.unusedVariables false in
@[data_synth]
theorem proj_rule
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂]
    (f : X → Y) (g : X₁ → Y) (p₁ : X → X₁) (p₂ : X → X₂) (q : X₁ → X₂ → X) {g'}
    (hg : HasFwdFDeriv K g g') (hf : f = fun x => g (p₁ x) := by rfl)
    (hp₁ : IsContinuousLinearMap K p₁ := by fun_prop) /- (hdec : Decomposition p₁ p₂ q) -/ :
    HasFwdFDeriv K f
      (fun x dx =>
        let x₁ := p₁ x
        let dx₁ := p₁ dx
        let ydy := g' x₁ dx₁
        ydy) := by
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  let P : X →L[K] X₁ := ⟨IsLinearMap.mk' p₁ hp₁.linear, hp₁.cont⟩
  subst hf
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => (dg (p₁ x)).comp P)
  · intro x
    exact (hgd (p₁ x)).comp x P.hasFDerivAt
  · intro x dx
    exact Prod.ext (hgv _ _) (hgd' _ _).symm

end HasFwdFDeriv
end NumLeanAD
open NumLeanAD

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W]

@[data_synth]
theorem Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule
    {f : X → Y} {g : X → Z} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => (f x, g x))
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        ((y, z), (dy, dz))) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => (df x).prod (dg x))
  · intro x
    exact (hfd x).prodMk (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.prod_apply]

@[data_synth]
theorem Prod.fst.arg_self.HasFwdFDeriv_proj_rule :
    HasFwdFDeriv K
      (fun xy : X×Y => xy.1)
      (fun x dx => (x.1,dx.1)) := by
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun _ => ContinuousLinearMap.fst K X Y)
  · intro x
    exact hasFDerivAt_fst
  · intro x dx
    rfl

@[data_synth]
theorem Prod.snd.arg_self.HasFwdFDeriv_proj_rule :
    HasFwdFDeriv K
      (fun xy : X×Y => xy.2)
      (fun x dx => (x.2,dx.2)) := by
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun _ => ContinuousLinearMap.snd K X Y)
  · intro x
    exact hasFDerivAt_snd
  · intro x dx
    rfl

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule
    {f : X → Y} {g : X → Y} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f x + g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y + z, dy + dz)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => df x + dg x)
  · intro x
    exact (hfd x).add (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply]

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasFwdFDeriv_comp_rule
    {f : X → Y} {g : X → Y} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f x - g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y - z, dy - dz)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => df x - dg x)
  · intro x
    exact (hfd x).sub (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', sub_apply]

@[data_synth]
theorem Neg.neg.arg_a0.HasFwdFDeriv_comp_rule
    {f : X → Y} {f'}
    (hf : HasFwdFDeriv K f f') :
    HasFwdFDeriv K
      (fun x => - f x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        (- y, - dy)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => -df x)
  · intro x
    exact (hfd x).neg
  · intro x dx
    simp only [hfv, ← hfd', neg_apply]

@[data_synth]
theorem Neg.neg.arg_a0.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv K
      (fun x : X => - x)
      (fun x dx => (- x, - dx)) := by
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun _ => -ContinuousLinearMap.id K X)
  · intro x
    exact (hasFDerivAt_id x).neg
  · intro x dx
    rfl

@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasFwdFDeriv_comp_rule
    {f : X → K} {g : X → Y} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f x • g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y • z, y • dz + dy • z)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => f x • dg x + (df x).smulRight (g x))
  · intro x
    exact (hfd x).smul (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply]

@[data_synth]
theorem HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule
    {f g : X → K} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f x * g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y * z, y * dz + z * dy)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => f x • dg x + g x • df x)
  · intro x
    exact (hfd x).mul (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply,
      smul_apply, smul_eq_mul]

@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule
    {f g : X → K} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g')
    (hg' : ∀ x, g x ≠ 0) :
    HasFwdFDeriv K
      (fun x => f x / g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y / z, (z * dy - y * dz) / z^2)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have e : (fun x => f x / g x) = f * fun x => (g x)⁻¹ := funext fun x => div_eq_mul_inv _ _
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
      + (g x)⁻¹ • df x)
  · intro x
    rw [e]
    exact (hfd x).mul ((hasFDerivAt_inv (hg' x)).comp x (hgd x))
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    refine Prod.ext rfl ?_
    have hz := hg' x
    field_simp
    ring

@[data_synth]
theorem HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule
    {f : X → K} (c : K) {f'}
    (hf : HasFwdFDeriv K f f')  :
    HasFwdFDeriv K
      (fun x => f x / c)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        (y / c, dy / c)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  have e : (fun x => f x / c) = fun x => f x * c⁻¹ := funext fun x => div_eq_mul_inv _ _
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => c⁻¹ • df x)
  · intro x
    rw [e]
    exact (hfd x).mul_const c⁻¹
  · intro x dx
    simp only [hfv, ← hfd', smul_apply, smul_eq_mul, div_eq_inv_mul]

@[data_synth]
theorem Real.exp.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.exp x) (fun x dx => let y := Real.exp x; (y, dx * y)) := by
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x))
  · intro x
    exact (Real.hasDerivAt_exp x).hasFDerivAt
  · intro x dx
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]

@[data_synth]
theorem Real.sin.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.sin x) (fun x dx => (Real.sin x, dx * Real.cos x)) := by
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos x))
  · intro x
    exact (Real.hasDerivAt_sin x).hasFDerivAt
  · intro x dx
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]

@[data_synth]
theorem Real.cos.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.cos x) (fun x dx => (Real.cos x, -(dx * Real.sin x))) := by
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin x))
  · intro x
    exact (Real.hasDerivAt_cos x).hasFDerivAt
  · intro x dx
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      mul_neg]

@[data_synth]
theorem Finset.sum.arg_f.HasFwdFDeriv_rule {n : ℕ}
    {f : X → Fin n → Y} {f' : Fin n → X → X → Y×Y}
    (hf : ∀ i, HasFwdFDeriv K (f · i) (f' i)) :
    HasFwdFDeriv K
      (fun x => ∑ i, f x i)
      (fun x dx => ∑ i, let ydy := f' i x dx; ydy) := by
  have hv : ∀ i x dx, (f' i x dx).1 = f x i := fun i => (hf i).val
  choose df hdf hdf' using fun i => (hf i).deriv
  have e : (fun x => ∑ i, f x i) = ∑ i, (f · i) := by
    funext x
    simp only [Finset.sum_apply]
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => ∑ i, df i x)
  · intro x
    rw [e]
    exact HasFDerivAt.sum fun i _ => hdf i x
  · intro x dx
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, hv]
    · simp only [Prod.snd_sum, ← hdf', _root_.sum_apply]

@[data_synth]
theorem Fin.foldl.arg_initf.HasFwdFDeriv_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A]
    (init : X → A) {init'} (hinit : HasFwdFDeriv K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X×A → X×A → A×A}
    (hf : ∀ i, HasFwdFDeriv K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasFwdFDeriv K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x dx =>
        let' (a₀, da₀) := init' x dx;
        let' (a, da) := Fin.foldl n (fun ada i =>
          let' (a, da) := ada;
          f' i (x, a) (dx, da)) (a₀, da₀);
        (a, da)) := by
  -- `Fin.foldl (n+1) f a = Fin.foldl n (f · ·.succ) (f a 0)` by definition, on the values and on
  -- the witness alike, so the step `n + 1` is the step `n` from the initial value `f x (init x) 0`
  induction n generalizing init init' with
  | zero => exact hinit
  | succ n ih =>
    exact ih (fun x => f x (init x) 0)
      (HasFwdFDeriv.comp_rule (hf 0)
        (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule HasFwdFDeriv.id_rule hinit))
      (fun x a i => f x a i.succ) (fun i => hf i.succ)
