module

public import NumLeanAD.AD.HasFwdFDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Vectorized forward mode: `HasVecFwdFDeriv`

Forward mode with a batch of tangents: `f' x dX` returns `f x` and the directional derivative of
`f` at `x` along every tangent of the batch `dX`. The batch of tangents of `X` indexed by `I` is a
type `XI` with the columns `VecTangent.col : XI → I → X` (`VecTangent K I X XI`): `R^[I]` for a
scalar, `R^[J, I]` for `R^[J]` (a matrix whose columns are the tangents, so that the batched
derivative of `A *ᵥ x` is one `matMul`), pairs componentwise. The relation states the derivative
column by column:

`(f' x dX).1 = f x` and `col (f' x dX).2 i = fderiv f x (col dX i)` for every `i`.

One pass computes the primal once and all the tangents together; a Jacobian `Y ⊗ X` is the pass at
the batch of the basis vectors (`ht`: 26 directions in one pass instead of 26 passes). The design
follows old SciLean's `HasVecFwdFDeriv` (over a `TensorProductType X W XW`), with a smaller class
and the column specification instead of the tensor product. `ai/notes/vectorized_ad.md`.
-/

@[expose] public section

namespace NumLeanAD

/-- `XI` is a batch of tangents of `X` indexed by `I`: `col dX i : X` is the tangent `i`. `col` is
linear and determines the batch. `XI` is an `outParam`: the engine finds the batch type of every
intermediate value's type. -/
class VecTangent (K : Type*) [RCLike K] (I : Type*) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace K X] (XI : outParam Type*)
    [outParam (NormedAddCommGroup XI)] [outParam (NormedSpace K XI)] where
  col : XI → I → X
  /-- The batch of the given tangents. -/
  ofCols : (I → X) → XI
  col_add : ∀ a b i, col (a + b) i = col a i + col b i
  col_smul : ∀ (c : K) a i, col (c • a) i = c • col a i
  col_ofCols : ∀ v i, col (ofCols v) i = v i
  ext : ∀ a b, (∀ i, col a i = col b i) → a = b

namespace VecTangent

variable {K : Type*} [RCLike K] {I : Type*}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {XI : Type*} [NormedAddCommGroup XI] [NormedSpace K XI] [VecTangent K I X XI]

@[simp] theorem col_zero (i : I) : col (K := K) (X := X) (0 : XI) i = (0 : X) := by
  have h := col_add (K := K) (X := X) (0 : XI) 0 i
  rw [add_zero] at h
  simpa using h.symm

@[simp] theorem col_neg (a : XI) (i : I) : col (K := K) (X := X) (-a) i = -col (K := K) (X := X) a i := by
  have h := col_add (K := K) (X := X) a (-a) i
  rw [add_neg_cancel, col_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

@[simp] theorem col_sub (a b : XI) (i : I) :
    col (K := K) (X := X) (a - b) i = col (K := K) (X := X) a i - col (K := K) (X := X) b i := by
  rw [sub_eq_add_neg, col_add, col_neg, ← sub_eq_add_neg]

/-- Functions `I → X` as a batch (finite `I`): the reference instance, at low priority (a type with
its own batch, a `Tensor`, uses it). -/
instance (priority := low) pi [Fintype I] : VecTangent K I X (I → X) where
  col f := f
  ofCols v := v
  col_ofCols _ _ := rfl
  col_add _ _ _ := rfl
  col_smul _ _ _ := rfl
  ext _ _ h := funext h

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {YI : Type*} [NormedAddCommGroup YI] [NormedSpace K YI] [VecTangent K I Y YI]

/-- Pairs, componentwise. -/
instance prod : VecTangent K I (X × Y) (XI × YI) where
  col a i := (col (K := K) (X := X) a.1 i, col (K := K) (X := Y) a.2 i)
  ofCols v := (ofCols (K := K) fun i => (v i).1, ofCols (K := K) fun i => (v i).2)
  col_ofCols v i := by simp only [col_ofCols]
  col_add a b i := Prod.ext (col_add a.1 b.1 i) (col_add a.2 b.2 i)
  col_smul c a i := Prod.ext (col_smul c a.1 i) (col_smul c a.2 i)
  ext a b h := Prod.ext (ext a.1 b.1 fun i => congrArg Prod.fst (h i))
    (ext a.2 b.2 fun i => congrArg Prod.snd (h i))

@[simp] theorem col_prod (a : XI × YI) (i : I) :
    col (K := K) (X := X × Y) a i = (col (K := K) (X := X) a.1 i, col (K := K) (X := Y) a.2 i) := rfl

/-- The batch `spread a z` of the tangents `col a i • z` (`a` a batch of scalar tangents, `z` a
vector): the outer product of the tangent of a scalar factor with the other factor of a product. -/
class VecSpread (K : Type*) [RCLike K] (I : Type*) (KI : Type*) [NormedAddCommGroup KI]
    [NormedSpace K KI] [VecTangent K I K KI] (Y : Type*) [NormedAddCommGroup Y] [NormedSpace K Y]
    (YI : Type*) [NormedAddCommGroup YI] [NormedSpace K YI] [VecTangent K I Y YI] where
  spread : KI → Y → YI
  col_spread : ∀ a z (i : I), col (K := K) (X := Y) (spread a z) i = col (K := K) (X := K) a i • z

instance {KI : Type*} [NormedAddCommGroup KI] [NormedSpace K KI] [VecTangent K I K KI]
    [VecSpread K I KI X XI] [VecSpread K I KI Y YI] : VecSpread K I KI (X × Y) (XI × YI) where
  spread a z := (VecSpread.spread (K := K) (I := I) a z.1, VecSpread.spread (K := K) (I := I) a z.2)
  col_spread a z i := by
    rw [col_prod]
    exact Prod.ext (VecSpread.col_spread _ _ _) (VecSpread.col_spread _ _ _)

end VecTangent

open VecTangent

variable
  {K : Type*} [RCLike K] {I : Type*}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {XI : Type*} [NormedAddCommGroup XI] [NormedSpace K XI] [VecTangent K I X XI]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {YI : Type*} [NormedAddCommGroup YI] [NormedSpace K YI] [VecTangent K I Y YI]

variable (K I) in
/-- Vectorized forward mode: `f' x dX = (f x, dY)` with `col dY i = fderiv f x (col dX i)` for
every tangent `i` of the batch. -/
@[data_synth out f' in f]
structure HasVecFwdFDeriv (f : X → Y) (f' : X → XI → Y × YI) : Prop where
  val : ∀ x dX, (f' x dX).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
      (∀ x, HasFDerivAt f (df x) x)
      ∧
      (∀ x dX (i : I), df x (col (K := K) (X := X) dX i) = col (K := K) (X := Y) (f' x dX).2 i)

theorem hasVecFwdFDeriv_from_hasFDerivAt {f : X → Y}
    {df : X → X →L[K] Y} (deriv : ∀ x, HasFDerivAt (𝕜 := K) f (df x) x)
    {f' : X → XI → Y × YI} (val : ∀ x dX, (f' x dX).1 = f x)
    (cols : ∀ x dX (i : I), col (K := K) (X := Y) (f' x dX).2 i = df x (col (K := K) (X := X) dX i)) :
    HasVecFwdFDeriv K I f f' :=
  ⟨val, df, deriv, fun x dX i => (cols x dX i).symm⟩

theorem hasVecFwdFDeriv_from_hasVecFwdFDeriv {f : X → Y}
    {f'} (deriv : HasVecFwdFDeriv K I f f')
    {f''} (simp : f'' = f') :
    HasVecFwdFDeriv K I f (XI := XI) (YI := YI) f'' := by rw [simp]; exact deriv

/-- A vectorized derivative from a forward one: the batch program `F'` computes the primal and,
in every column, the forward tangent. -/
theorem HasVecFwdFDeriv.of_fwd {f : X → Y} {f' : X → X → Y × Y} (hf : HasFwdFDeriv K f f')
    {F' : X → XI → Y × YI} (val : ∀ x dX, (F' x dX).1 = f x)
    (cols : ∀ x dX (i : I), col (K := K) (X := Y) (F' x dX).2 i = (f' x (col (K := K) (X := X) dX i)).2) :
    HasVecFwdFDeriv K I f F' := by
  obtain ⟨_, df, hfd, hfd'⟩ := hf
  exact hasVecFwdFDeriv_from_hasFDerivAt hfd val fun x dX i => by rw [cols, hfd']

variable (K I) in
/-- The value and the batch of directional derivatives: the unique `f'` of
`HasVecFwdFDeriv K I f f'` at a differentiable `f`, by `VecTangent.ext` (`0` otherwise). -/
noncomputable
def vecFwdFDeriv (f : X → Y) (x : X) (dX : XI) : Y × YI :=
  open Classical in
  if h : ∃ f' : X → XI → Y × YI, HasVecFwdFDeriv K I f f' then h.choose x dX else (f x, 0)

theorem vecFwdFDeriv_from_hasVecFwdFDeriv {f : X → Y} {f' : X → XI → Y × YI}
    (hf : HasVecFwdFDeriv K I f f') : vecFwdFDeriv K I f = f' := by
  have h : ∃ f' : X → XI → Y × YI, HasVecFwdFDeriv K I f f' := ⟨f', hf⟩
  funext x dX
  rw [vecFwdFDeriv, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hv₁, df₁, hd₁, hc₁⟩ := h.choose_spec
  obtain ⟨hv₂, df₂, hd₂, hc₂⟩ := hf
  have hdf : df₁ x = df₂ x := (hd₁ x).unique (hd₂ x)
  refine Prod.ext (by rw [hv₁, hv₂]) (VecTangent.ext (K := K) (I := I) (X := Y) _ _ fun i => ?_)
  rw [← hc₁, ← hc₂, hdf]

end NumLeanAD
