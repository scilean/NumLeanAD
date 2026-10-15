module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import NumLeanAD.Notation.LetPrime
public import NumLeanAD.Analysis.IsContinuousLinearMap
meta import NumLeanAD.Tactic.DataSynth.Attr
public import NumLeanAD.Tactic.DataSynth.Rule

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
  sorry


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
    (fun x dx => let' (y,dy) := g' x dx; ((y,x),(dy,dx))) := sorry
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
  sorry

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
  sorry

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
  sorry

@[data_synth]
theorem Prod.fst.arg_self.HasFwdFDeriv_proj_rule :
    HasFwdFDeriv K
      (fun xy : X×Y => xy.1)
      (fun x dx => (x.1,dx.1)) := by
  sorry

@[data_synth]
theorem Prod.snd.arg_self.HasFwdFDeriv_proj_rule :
    HasFwdFDeriv K
      (fun xy : X×Y => xy.2)
      (fun x dx => (x.2,dx.2)) := by
  sorry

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
  sorry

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
  sorry

@[data_synth]
theorem Neg.neg.arg_a0.HasFwdFDeriv_comp_rule
    {f : X → Y} {f'}
    (hf : HasFwdFDeriv K f f') :
    HasFwdFDeriv K
      (fun x => - f x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        (- y, - dy)) := by
  sorry

@[data_synth]
theorem Neg.neg.arg_a0.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv K
      (fun x : X => - x)
      (fun x dx => (- x, - dx)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

@[data_synth]
theorem HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule
    {f : X → K} (c : K) {f'}
    (hf : HasFwdFDeriv K f f')  :
    HasFwdFDeriv K
      (fun x => f x / c)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        (y / c, dy / c)) := by
  have ⟨_,_,_,_⟩ := hf
  -- HasFDerivAt seems to miss this variant
  -- so the proof is not immediate
  sorry

@[data_synth]
theorem Real.exp.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.exp x) (fun x dx => let y := Real.exp x; (y, dx * y)) := by
  sorry

@[data_synth]
theorem Real.sin.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.sin x) (fun x dx => (Real.sin x, dx * Real.cos x)) := by
  sorry

@[data_synth]
theorem Real.cos.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.cos x) (fun x dx => (Real.cos x, -(dx * Real.sin x))) := by
  sorry

@[data_synth]
theorem Finset.sum.arg_f.HasFwdFDeriv_rule {n : ℕ}
    {f : X → Fin n → Y} {f' : Fin n → X → X → Y×Y}
    (hf : ∀ i, HasFwdFDeriv K (f · i) (f' i)) :
    HasFwdFDeriv K
      (fun x => ∑ i, f x i)
      (fun x dx => ∑ i, let ydy := f' i x dx; ydy) := by
  sorry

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
  sorry
