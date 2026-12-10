/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD
public import NumLeanADKernel.Fwd.Transform

/-!
# Tangents of families of values

The derivative program is run at one point, but it is the derivative of a function of the inputs. So the proof
follows a **family** of runs of the program, in a model `R` with the lawful classes (`ROps R`, `ToReal R`,
`LawfulROps R`; the field structure is NumLeanAD's `rclikeOfOps R`): the inputs are functions of a parameter
`p : P` (any normed space over `R`),
`p₀` is the point and `dp` the direction. A value of the program is then a function `P → τ.denote R`, and
`TyRel p₀ dp τ f dv` says that `dv` is its tangent:

* at `real`: `f` has a Fréchet derivative `f'` at `p₀` and `f' dp = dv` (`HasTan`);
* at a small array of reals: the same for every component;
* at the other types (`int`, `bool`, …): `f` is constant near `p₀`. No tangent is involved.

`VMap.Rel m ρ ρ'` is the relation between a family `ρ` of environments of the program and the environment `ρ'`
of the derivative program, through a map `m`: `ρ'` has the values of `ρ p₀` at the variables, and their tangents
at the tangent variables; **a variable without a tangent variable is not differentiated: its family is constant
near `p₀`**. `VMap.BufsRel` is the same for buffers.
-/

@[expose] public section

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- **The normed field of a lawful real scalar**: the one of NumLeanAD's `rclikeOfOps R`. The files of forward
mode have it as a local instance (`attribute [local instance] NumLean.KernelLang.nnfOfOps`), so that a statement is about
a scalar `R` with the lawful classes only; `RCLike R` itself cannot be an instance (its argument is an output). -/
@[instance_reducible]
noncomputable def nnfOfOps (R : Type) [ROps R] [ToReal R] [LawfulROps R] : NontriviallyNormedField R :=
  @DenselyNormedField.toNontriviallyNormedField R (NumLeanAD.rclikeOfOps R).toDenselyNormedField

attribute [local instance] nnfOfOps

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace R P]

/-- `f` has a derivative at `p₀`, and its value in the direction `dp` is `dv`. -/
def HasTan (p₀ dp : P) (f : P → R) (dv : R) : Prop :=
  ∃ f' : P →L[R] R, HasFDerivAt f f' p₀ ∧ f' dp = dv

namespace HasTan

variable {p₀ dp : P} {f g : P → R} {df dg : R}

theorem const (c : R) : HasTan p₀ dp (fun _ => c) 0 := ⟨0, hasFDerivAt_const c p₀, rfl⟩

theorem congr (h : f =ᶠ[𝓝 p₀] g) (hg : HasTan p₀ dp g dg) : HasTan p₀ dp f dg := by
  obtain ⟨g', hg, e⟩ := hg
  exact ⟨g', hg.congr_of_eventuallyEq h, e⟩

theorem of_eventually_const (h : ∀ᶠ p in 𝓝 p₀, f p = f p₀) : HasTan p₀ dp f 0 :=
  congr (g := fun _ => f p₀) h (const _)

/-- The tangent of a family that is constant near the point is zero. -/
theorem eq_zero_of_eventually_const (hf : HasTan p₀ dp f df) (h : ∀ᶠ p in 𝓝 p₀, f p = f p₀) : df = 0 := by
  obtain ⟨f', hf, rfl⟩ := hf
  have h0 : HasFDerivAt f (0 : P →L[R] R) p₀ := (hasFDerivAt_const (f p₀) p₀).congr_of_eventuallyEq h
  rw [hf.unique h0]
  rfl

theorem continuousAt (hf : HasTan p₀ dp f df) : ContinuousAt f p₀ := by
  obtain ⟨f', hf, -⟩ := hf
  exact hf.continuousAt

theorem add (hf : HasTan p₀ dp f df) (hg : HasTan p₀ dp g dg) : HasTan p₀ dp (fun p => f p + g p) (df + dg) := by
  obtain ⟨f', hf, rfl⟩ := hf
  obtain ⟨g', hg, rfl⟩ := hg
  exact ⟨f' + g', hf.add hg, rfl⟩

theorem sub (hf : HasTan p₀ dp f df) (hg : HasTan p₀ dp g dg) : HasTan p₀ dp (fun p => f p - g p) (df - dg) := by
  obtain ⟨f', hf, rfl⟩ := hf
  obtain ⟨g', hg, rfl⟩ := hg
  exact ⟨f' - g', hf.sub hg, rfl⟩

theorem neg (hf : HasTan p₀ dp f df) : HasTan p₀ dp (fun p => -f p) (-df) := by
  obtain ⟨f', hf, rfl⟩ := hf
  exact ⟨-f', hf.neg, rfl⟩

theorem mul (hf : HasTan p₀ dp f df) (hg : HasTan p₀ dp g dg) :
    HasTan p₀ dp (fun p => f p * g p) (df * g p₀ + f p₀ * dg) := by
  obtain ⟨f', hf, rfl⟩ := hf
  obtain ⟨g', hg, rfl⟩ := hg
  refine ⟨f p₀ • g' + g p₀ • f', hf.mul hg, ?_⟩
  change f p₀ * g' dp + g p₀ * f' dp = _
  ring

/-- A differentiable function of a real after `f`. -/
theorem comp {φ : R → R} {φ' : R} (hφ : HasDerivAt φ φ' (f p₀)) (hf : HasTan p₀ dp f df) :
    HasTan p₀ dp (fun p => φ (f p)) (df * φ') := by
  obtain ⟨f', hf, rfl⟩ := hf
  refine ⟨φ' • f', hφ.comp_hasFDerivAt p₀ hf, ?_⟩
  change φ' * f' dp = _
  ring

theorem div (hf : HasTan p₀ dp f df) (hg : HasTan p₀ dp g dg) (h : g p₀ ≠ 0) :
    HasTan p₀ dp (fun p => f p / g p) ((df * g p₀ - f p₀ * dg) / (g p₀ * g p₀)) := by
  have hi := comp (hasDerivAt_inv h) hg
  have := mul hf hi
  have e : df * (g p₀)⁻¹ + f p₀ * (dg * -(g p₀ ^ 2)⁻¹) = (df * g p₀ - f p₀ * dg) / (g p₀ * g p₀) := by
    field_simp
    ring
  rw [← e]
  simpa only [div_eq_mul_inv] using this

/-- The real number of a scalar depends continuously on it. -/
theorem _root_.NumLean.KernelLang.Lemmas.continuous_toReal : Continuous (toReal : R → Real) := by
  let := NumLeanAD.rclikeOfOps R
  have : (toReal : R → Real) = fun y => RCLike.re y := funext fun y => (NumLeanAD.Scalar.re_eq_toReal y).symm
  rw [this]
  exact RCLike.continuous_re

/-- Where `f < g` at the point (as real numbers), `f < g` near it. -/
theorem eventually_lt (hf : HasTan p₀ dp f df) (hg : HasTan p₀ dp g dg) (h : toReal (f p₀) < toReal (g p₀)) :
    ∀ᶠ p in 𝓝 p₀, toReal (f p) < toReal (g p) :=
  (Lemmas.continuous_toReal.continuousAt.comp hf.continuousAt).eventually_lt
    (Lemmas.continuous_toReal.continuousAt.comp hg.continuousAt) h

end HasTan

variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **`dv` is the tangent of the family `f` of values of the type `τ`** at `p₀` in the direction `dp`. For a type
without a derivative the family is constant near `p₀`. -/
def TyRel (p₀ dp : P) : (τ : Ty) → (P → τ.denote R) → τ.denote R → Prop
  | .real, f, dv => HasTan p₀ dp f dv
  | .arr s, f, dv => ∀ k : Fin s.numel, HasTan p₀ dp (fun p => (f p).getFlat k) (dv.getFlat k)
  | .int, f, _ => ∀ᶠ p in 𝓝 p₀, f p = f p₀
  | .bool, f, _ => ∀ᶠ p in 𝓝 p₀, f p = f p₀
  | .uint _, f, _ => ∀ᶠ p in 𝓝 p₀, f p = f p₀
  | .iarr _, f, _ => ∀ᶠ p in 𝓝 p₀, f p = f p₀

namespace TyRel

variable {p₀ dp : P}

/-- A family of a type without a derivative is constant near the point. -/
theorem eventually_const {τ : Ty} (hτ : τ.isDiff = false) {f : P → τ.denote R} {dv : τ.denote R}
    (h : TyRel p₀ dp τ f dv) : ∀ᶠ p in 𝓝 p₀, f p = f p₀ := by
  cases τ <;> first | exact h | simp [Ty.isDiff] at hτ

omit [ToReal R] [LawfulROps R] in
theorem getFlat_zero {r : Rank} {s : Shape r} (k : Fin s.numel) : (0 : SmallTensor R s).getFlat k = 0 := by
  simp [SmallTensor.getFlat]

/-- A family that is constant near the point has the tangent zero. -/
theorem of_eventually_const {τ : Ty} {f : P → τ.denote R} (h : ∀ᶠ p in 𝓝 p₀, f p = f p₀) :
    TyRel p₀ dp τ f τ.zero := by
  cases τ with
  | real => exact HasTan.of_eventually_const h
  | arr s =>
    intro k
    rw [show (Ty.zero (.arr s) : SmallTensor R s) = 0 from rfl, getFlat_zero]
    exact HasTan.of_eventually_const (h.mono fun p hp => by show (f p).getFlat k = _; rw [hp])
  | _ => exact h

theorem const {τ : Ty} (x : τ.denote R) : TyRel p₀ dp τ (fun _ => x) τ.zero :=
  of_eventually_const (Eventually.of_forall fun _ => rfl)

/-- For a type without a derivative, any value is a tangent. -/
theorem of_eventually_const' {τ : Ty} (hτ : τ.isDiff = false) {f : P → τ.denote R} {dv : τ.denote R}
    (h : ∀ᶠ p in 𝓝 p₀, f p = f p₀) : TyRel p₀ dp τ f dv := by
  cases τ <;> first | exact h | simp [Ty.isDiff] at hτ

theorem congr {τ : Ty} {f g : P → τ.denote R} {dv : τ.denote R} (h : f =ᶠ[𝓝 p₀] g)
    (hg : TyRel p₀ dp τ g dv) : TyRel p₀ dp τ f dv := by
  have h0 : f p₀ = g p₀ := h.self_of_nhds
  cases τ with
  | real => exact HasTan.congr h hg
  | arr s => exact fun k => HasTan.congr (h.mono fun p hp => by show (f p).getFlat k = _; rw [hp]) (hg k)
  | _ => exact (h.and hg).mono fun p hp => by rw [hp.1, hp.2, h0]

end TyRel

/-! ### Environments and buffers -/

namespace VMap

variable {Γ Γ' : List Ty}

/-- **The tangent of the family `f` of values of the variable `v`** is in the tangent variable of `v`; a variable
without a tangent variable is not differentiated, and its family is constant near the point. -/
def TanRel (p₀ dp : P) (m : VMap Γ Γ') (ρ' : Env R Γ') {τ : Ty} (v : Var Γ τ) (f : P → τ.denote R) : Prop :=
  match m.tan v with
  | some dv => TyRel p₀ dp τ f (ρ'.get dv)
  | none => ∀ᶠ p in 𝓝 p₀, f p = f p₀

/-- **The environment `ρ'` of the derivative program has the values of the family `ρ` at `p₀` and their
tangents.** A variable without a tangent variable is constant near `p₀`. -/
structure Rel (p₀ dp : P) (m : VMap Γ Γ') (ρ : P → Env R Γ) (ρ' : Env R Γ') : Prop where
  prim : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (m.prim v) = (ρ p₀).get v
  tan : ∀ {τ : Ty} (v : Var Γ τ), m.TanRel p₀ dp ρ' v (fun p => (ρ p).get v)

/-- The tangent of the family `f` of values of the element `j` of the buffer `b` is in the tangent buffer of `b`;
a buffer without a tangent buffer is not differentiated, and its elements are constant near the point. -/
def TanBufRel (p₀ dp : P) (m : VMap Γ Γ') (B' : Bufs R Γ') {τ : Ty} (b : Var Γ τ) (j : Nat)
    (f : P → τ.denote R) : Prop :=
  match m.tan b with
  | some db => TyRel p₀ dp τ f ((B'.get db).get j)
  | none => ∀ᶠ p in 𝓝 p₀, f p = f p₀

/-- **The buffers `B'` of the derivative program have the elements of the family `B` at `p₀` and their
tangents** (inside the buffers); the sizes and the extents are constant near `p₀`, a tangent buffer has the
size of its buffer, and a buffer without a tangent buffer is constant near `p₀`. -/
structure BufsRel (p₀ dp : P) (m : VMap Γ Γ') (B : P → Bufs R Γ) (B' : Bufs R Γ') : Prop where
  size : ∀ {τ : Ty} (b : Var Γ τ), ∀ᶠ p in 𝓝 p₀, ((B p).get b).size = (B'.get (m.prim b)).size
  dims : ∀ {τ : Ty} (b : Var Γ τ), ∀ᶠ p in 𝓝 p₀, ((B p).get b).dims = (B'.get (m.prim b)).dims
  prim : ∀ {τ : Ty} (b : Var Γ τ) (j : Nat), j < (B'.get (m.prim b)).size →
    (B'.get (m.prim b)).get j = ((B p₀).get b).get j
  tsize : ∀ {τ : Ty} (b : Var Γ τ) (db : Var Γ' τ), m.tan b = some db → (B'.get db).size = (B'.get (m.prim b)).size
  tan : ∀ {τ : Ty} (b : Var Γ τ) (j : Nat), j < (B'.get (m.prim b)).size →
    m.TanBufRel p₀ dp B' b j (fun p => ((B p).get b).get j)

end VMap

/-- **The context of the derivative program has the values of a family of contexts and their tangents.** -/
structure CtxRel {S S' : Sig} (p₀ dp : P) (σ : SMap S S') (c : P → Ctx R S) (c' : Ctx R S') : Prop where
  params : σ.params.Rel p₀ dp (fun p => (c p).params) c'.params
  bufs : σ.bufs.BufsRel p₀ dp (fun p => (c p).bufs) c'.bufs
  gid : ∀ p, (c p).gid = c'.gid
  odims : ∀ p, (c p).odims = c'.odims

end NumLean.KernelLang
