module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import NumLeanAD.Mathlib.AdjointSpace.Adjoint
public import NumLeanAD.Notation.LetPrime
public import NumLeanAD.Analysis.IsContinuousLinearMap
meta import NumLeanAD.Tactic.DataSynth.Attr
public import NumLeanAD.Tactic.DataSynth.Rule

@[expose] public section

namespace NumLeanAD

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [AdjointSpace K Z]

variable (K)
@[data_synth out f' in f]
structure HasRevFDeriv (f : X → Y) (f' : X → Y×(Y→X)) where
  val : ∀ x, (f' x).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
      (∀ x, HasFDerivAt f (df x) x)
      ∧
      (∀ x, HasAdjoint K (df x) (f' x).2)

@[data_synth out f' in f]
structure HasRevFDerivUpdate (f : X → Y) (f' : X → Y×(Y→X→X)) where
  val : ∀ x, (f' x).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
    (∀ x, HasFDerivAt f (df x) x)
    ∧
    ∃ df' : X → Y →L[K] X,
      (∀ x, HasAdjoint K (df x) (df' x))
      ∧
      (∀ x dy dx, (f' x).2 dy dx = dx + df' x dy)
variable {K}

variable (K) in
/-- The value and the pullback: `revFDeriv K f x = (f x, (fderiv K f x)†)`. -/
noncomputable
def revFDeriv (f : X → Y) (x : X) : Y×(Y→X) := (f x, adjoint K (fun dx => fderiv K f x dx))


----------------------------------------------------------------------------------------------------
-- API for constructing and deconstructing HasRevFDeriv(Update)  -----------------------------------
----------------------------------------------------------------------------------------------------

theorem hasRevFDeriv_from_hasRevFDeriv {f : X → Y}
    {f'} (deriv : HasRevFDeriv K f f')
    {f''} (simp : f'' = f') :
    HasRevFDeriv K f f'' := by rw[simp]; exact deriv

theorem hasRevFDerivUpdate_from_hasRevFDerivUpdate {f : X → Y}
    {f'} (deriv : HasRevFDerivUpdate K f f')
    {f''} (simp : f'' = f') :
    HasRevFDerivUpdate K f f'' := by rw[simp]; exact deriv

theorem revFDeriv_from_hasRevFDeriv {f : X → Y} {f'}
    (hf : HasRevFDeriv K f f') : revFDeriv K f = f' := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem HasRevFDeriv.toHasRevFDerivUpdate {f : X → Y} {f' : X → Y×(Y→X)}
    (h : HasRevFDeriv K f f') :
    HasRevFDerivUpdate K f
      (fun x =>
        let' (y,df') := f' x
        (y, fun dy dx => dx + df' dy)) := sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem HasRevFDerivUpdate.toHasRevFDeriv {f : X → Y} {f' : X → Y×(Y→X→X)}
    (h : HasRevFDerivUpdate K f f') :
    HasRevFDeriv K f
      (fun x =>
        let' (y,df') := f' x
        (y, fun dy => df' dy 0)) := sorry


----------------------------------------------------------------------------------------------------
-- Lambda Theorems ---------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------

namespace HasRevFDeriv

@[data_synth]
theorem id_rule : HasRevFDeriv K (fun x : X => x) (fun x => (x,fun dy => dy)) := sorry

@[data_synth]
theorem const_rule (y : Y) : HasRevFDeriv K (fun _ : X => y) (fun _ => (y, fun _ => 0)) := sorry

@[data_synth]
theorem comp_rule (g : X → Y) (f : Y → Z) {g' f'}
    (hg : HasRevFDeriv K g g') (hf : HasRevFDeriv K f f') :
    HasRevFDeriv K
      (fun x => f (g x))
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' y
        (z, fun dz =>
          let dy := df' dz
          let dx := dg' dy
          dx)) := sorry

@[data_synth]
theorem let_rule (g : X → Y) (f : Y → X → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDeriv K (fun yx : Y×X => f yx.1 yx.2) f') :
    HasRevFDeriv K
      (fun x =>
        let y := g x
        f y x)
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' (y,x)
        (z, fun dz =>
          let' (dy, dx) := df' dz
          let dx := dg' dy dx
          dx)) := sorry

set_option linter.unusedVariables false in
/-- The eta-expanded `fun x i => f x i` is the shape the compiler recognizes. -/
@[data_synth]
theorem pi_rule {n : ℕ} (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDeriv K (fun x i => f x i)
      (fun x =>
        (fun i => f x i, fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy i
            let dx := df' dyi dx
            dx) (0 : X))) := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem proj_rule
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]
    (f : X → Y) (g : X₁ → Y) (p₁ : X → X₁) (p₂ : X → X₂) (q : X₁ → X₂ → X) {g'}
    (hg : HasRevFDeriv K g g') (hf : f = fun x => g (p₁ x) := by rfl)
    (hp₁ : IsContinuousLinearMap K p₁ := by fun_prop) /- (hdec : Decomposition p₁ p₂ q) -/ :
    HasRevFDeriv K f
      (fun x =>
        let x₁ := p₁ x
        let' (y,dg') := g' x₁
        (y, fun dy =>
          let dx₁ := dg' dy
          let dx := q dx₁ 0
          dx)) := by
  rcases hg with ⟨_,dg,hdg,_⟩
  sorry

end HasRevFDeriv


namespace HasRevFDerivUpdate

@[data_synth]
theorem id_rule : HasRevFDerivUpdate K (fun x : X => x) (fun x => (x, fun dx dx' => dx' + dx)) :=
  sorry

@[data_synth]
theorem const_rule {y : Y} :
    HasRevFDerivUpdate K (fun _ : X => (y : Y)) (fun _ => (y, fun _ dx => dx)) := sorry

@[data_synth]
theorem comp_rule (g : X → Y) (f : Y → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDeriv K f f') :
    HasRevFDerivUpdate K
      (fun x => f (g x))
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' y
        (z, fun dz dx =>
          let dy := df' dz
          let dx := dg' dy dx
          dx)) := sorry

@[data_synth]
theorem let_rule (g : X → Y) (f : Y → X → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDerivUpdate K (fun yx : Y×X => f yx.1 yx.2) f') :
    HasRevFDerivUpdate K
      (fun x =>
        let y := g x
        f y x)
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' (y,x)
        (z, fun dz dx =>
          let' (dy,dx) := df' dz (0,dx)
          let dx := dg' dy dx
          dx)) := sorry

set_option linter.unusedVariables false in
/-- The eta-expanded `fun x i => f x i` is the shape the compiler recognizes. -/
@[data_synth]
theorem pi_rule {n : ℕ} (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDerivUpdate K (fun x i => f x i)
      (fun x =>
        (fun i => f x i, fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy i
            let dx := df' dyi dx
            dx) dx)) := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem proj_rule
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]
    (f : X → Y) (g : X₁ → Y) (p₁ : X → X₁) (p₂ : X → X₂) (q : X₁ → X₂ → X) {g'}
    (hg : HasRevFDerivUpdate K g g') (hf : f = fun x => g (p₁ x) := by rfl)
    (hp₁ : IsContinuousLinearMap K p₁ := by fun_prop) :
    HasRevFDerivUpdate K f
      (fun x =>
        let x₁ := p₁ x
        let' (y,dg') := g' x₁
        (y, fun dy dx =>
          let dx₁ := p₁ dx
          let dx₂ := p₂ dx
          let dx₁ := dg' dy dx₁
          let dx := q dx₁ dx₂
          dx)) := sorry

end HasRevFDerivUpdate

end NumLeanAD
open NumLeanAD ComplexConjugate

macro "⟪" x:term ", " y:term "⟫[" K:term "]" : term => `(@Inner.inner $K _ _ $x $y)
open ComplexConjugate

set_option linter.unusedVariables false

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [AdjointSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [AdjointSpace K W]

@[data_synth]
theorem Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule (f : X → Y) (g : X → Z) {f' g'}
  (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
  HasRevFDeriv K
    (fun x => (f x, g x))
    (fun x =>
      let' (y, df') := f' x
      let' (z, dg') := g' x
      ((y,z), fun dyz =>
        let' (dy,dz) := dyz
        let dx := df' dy
        let dx := dg' dz dx
        dx)) := by
  sorry

@[data_synth]
theorem Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule (f : X → Y) (g : X → Z) {f' g'}
  (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
  HasRevFDerivUpdate K
    (fun x => (f x, g x))
    (fun x =>
      let' (y, df') := f' x
      let' (z, dg') := g' x
      ((y,z), fun dyz dx =>
        let' (dy,dz) := dyz
        let dx := df' dy dx
        let dx := dg' dz dx
        dx)) := by
  sorry

@[data_synth]
theorem Prod.fst.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun xy : X×Y => xy.1) (fun xy => (xy.1, fun dx => (dx,0))) := by
  sorry

@[data_synth]
theorem Prod.fst.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K
      (fun xy : X×Y => xy.1)
      (fun xy => (xy.1, fun dx dxy => let' (dx',dy') := dxy; (dx'+dx,dy'))) := by
  sorry

@[data_synth]
theorem Prod.snd.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun xy : X×Y => xy.2) (fun xy => (xy.2, fun dy => (0,dy))) := by
  sorry

@[data_synth]
theorem Prod.snd.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K
      (fun xy : X×Y => xy.2)
      (fun xy => (xy.2, fun dy dxy => let' (dx',dy') := dxy; (dx',dy'+dy))) := by
  sorry

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasRevFDeriv_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDeriv K (fun x => f x + g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y + z, fun dy =>
                  let dx := df dy
                  let dx := dg dy dx
                  dx)) := by
  sorry

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x + g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y + z, fun dy dx =>
                  let dx := df dy dx
                  let dx := dg dy dx
                  dx)) := by
  sorry

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasRevFDeriv_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDeriv K (fun x => f x - g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y - z, fun dy =>
                  let dx := df dy
                  let dx := dg (-dy) dx
                  dx)) := by
  sorry

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x - g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y - z, fun dy dx =>
                  let dx := df dy dx
                  let dx := dg (-dy) dx
                  dx)) := by
  sorry

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDeriv_rule
    (f : X → Y) (f')
    (hf : HasRevFDeriv K f f') :
    HasRevFDeriv K (fun x => -f x)
      (fun x =>
        let' (y,df) := f' x
        (-y, fun dy =>
          let dx := df (-dy)
          dx)) := by
  sorry

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDerivUpdate_rule
    (f : X → Y) (f')
    (hf : HasRevFDerivUpdate K f f') :
    HasRevFDerivUpdate K (fun x => -f x)
      (fun x =>
        let' (y,df) := f' x
        (-y, fun dy dx =>
          let dx := df (-dy) dx
          dx)) := by
  sorry

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun x : X => -x)
      (fun x =>
        let x := -x
        (x, fun dy => let dy := -dy; dy)) := by
  sorry

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K (fun x : X => -x)
      (fun x =>
        let x := -x
        (x, fun dy dx => let dx := dx - dy; dx)) := by
  sorry

@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule
    (f : X → K) (g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') :
    HasRevFDeriv K (fun x => f x • g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y • z, fun dy : Y =>
          let ds := ⟪z, dy⟫[K]
          let dx := dg (conj y•dy)
          let dx := df ds dx
          dx)) := by
  sorry

@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_rule
    (f : X → K) (g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x • g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y • z, fun dy dx =>
          let ds := ⟪z, dy⟫[K]
          let dx := dg (conj y•dy) dx
          let dx := df ds dx
          dx)) := by
  sorry

@[data_synth]
theorem HMul.hMul.arg_a0a1.HasRevFDeriv_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') :
    HasRevFDeriv K (fun x => f x * g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y * z, fun dy =>
          let dy₁ := (conj y) • dy
          let dy₂ := (conj z) • dy
          let dx := dg dy₁
          let dx := df dy₂ dx
          dx)) := by
  sorry

@[data_synth]
theorem HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x * g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y * z, fun dy dx =>
          let dy₁ := (conj y) • dy
          let dy₂ := (conj z) • dy
          let dx := dg dy₁ dx
          let dx := df dy₂ dx
          dx)) := by
  sorry

@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasRevFDeriv_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') (hg' : ∀ x, g x ≠ 0) :
    HasRevFDeriv K (fun x => f x / g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y / z, fun dy =>
          let s := ((conj z)^2)⁻¹
          let dy₁ := -s * (conj y) • dy
          let dy₂ := s * (conj z) • dy
          let dx := dg dy₁
          let dx := df dy₂ dx
          dx)) := by
  sorry

@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') (hg' : ∀ x, g x ≠ 0) :
    HasRevFDerivUpdate K (fun x => f x / g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y / z, fun dy dx =>
          let s := ((conj z)^2)⁻¹
          let dy₁ := -s * (conj y) • dy
          let dy₂ := s * (conj z) • dy
          let dx := dg dy₁ dx
          let dx := df dy₂ dx
          dx)) := by
  sorry

@[data_synth]
theorem Real.exp.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.exp x)
      (fun x => let y := Real.exp x; (y, fun dy => dy * y)) := by
  sorry

@[data_synth]
theorem Real.exp.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.exp x)
      (fun x => let y := Real.exp x; (y, fun dy dx => dx + dy * y)) := by
  sorry

@[data_synth]
theorem Real.sin.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.sin x)
      (fun x => (Real.sin x, fun dy => dy * Real.cos x)) := by
  sorry

@[data_synth]
theorem Real.sin.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.sin x)
      (fun x => (Real.sin x, fun dy dx => dx + dy * Real.cos x)) := by
  sorry

@[data_synth]
theorem Real.cos.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.cos x)
      (fun x => (Real.cos x, fun dy => -(dy * Real.sin x))) := by
  sorry

@[data_synth]
theorem Real.cos.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.cos x)
      (fun x => (Real.cos x, fun dy dx => dx - dy * Real.sin x)) := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem Finset.sum.arg_f.HasRevFDeriv_rule {n : ℕ}
    (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDeriv K (fun x => ∑ i, f x i)
      (fun x =>
        (∑ i, f x i, fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dx := df' dy dx
            dx) (0 : X))) := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem Finset.sum.arg_f.HasRevFDerivUpdate_rule {n : ℕ}
    (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDerivUpdate K (fun x => ∑ i, f x i)
      (fun x =>
        (∑ i, f x i, fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dx := df' dy dx
            dx) dx)) := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem Fin.foldl.arg_initf.HasRevFDeriv_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [AdjointSpace K A]
    (init : X → A) {init'} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasRevFDeriv K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, df) := Fin.foldl n
          (fun (adf : A × (A → X → A×X)) (i : Fin n) =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
          (a₀, fun da dx => (da, dx))
        (a, fun da =>
          let' (da, dx) := df da 0
          let dx := dinit da dx
          dx)) := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem Fin.foldl.arg_initf.HasRevFDerivUpdate_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [AdjointSpace K A]
    (init : X → A) {init'} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasRevFDerivUpdate K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, df) := Fin.foldl n
          (fun (adf : A × (A → X → A×X)) (i : Fin n) =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
          (a₀, fun da dx => (da, dx))
        (a, fun da dx =>
          let' (da, dx) := df da dx
          let dx := dinit da dx
          dx)) := by
  sorry
