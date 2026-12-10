/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog

/-!
# Variable maps with tangents

Forward mode keeps every variable of the program and gives some of them a second variable, the tangent. A
`VMap Γ Γ'` says where a variable of the context `Γ` is in the context `Γ'` of the derivative program (`prim`), and
where its tangent is (`tan`; `none`: the variable is not differentiated, its tangent is zero).

The same structure serves the private variables, the parameters, the buffers and the outputs, so everything about
contexts is in this file and the transformation never computes with a context:

* `VMap.keep`, `VMap.dual`, `VMap.weaken`: under a binder without and with a tangent, and under a binder of the
  derivative program only;
* `dualList a Γ`, `VMap.ofMask a Γ`: **the activity mask**. `a i` says whether the entry number `i` of `Γ` is
  differentiated; an active entry of a type that carries a derivative (`Ty.isDiff`: `real` and the small arrays of
  reals) is followed by its tangent, of the same type;
* `VMap.pre`, `VMap.append`: a prefix that is kept, and two maps side by side (the loop counters before the
  parameters; the shared arrays before the buffers).
-/

@[expose] public section

namespace NumLean.KernelLang

/-- The types that carry a derivative: `real` and the small arrays of reals. -/
def Ty.isDiff : Ty → Bool
  | .real | .arr _ => true
  | _ => false

/-- Where the variables of `Γ` and their tangents are in `Γ'`. -/
structure VMap (Γ Γ' : List Ty) where
  /-- The variable itself. -/
  prim : {τ : Ty} → Var Γ τ → Var Γ' τ
  /-- Its tangent; `none` when the variable is not differentiated. -/
  tan : {τ : Ty} → Var Γ τ → Option (Var Γ' τ)

/-- The context with a tangent after the head (`b`) or not. -/
def dualCons (b : Bool) (τ : Ty) (Δ : List Ty) : List Ty :=
  match b with
  | true => τ :: τ :: Δ
  | false => τ :: Δ

/-- **The context of the derivative program**: every entry of `Γ` that the mask `a` (by position) marks and whose
type carries a derivative is followed by its tangent. -/
def dualList : (Nat → Bool) → List Ty → List Ty
  | _, [] => []
  | a, τ :: Γ => dualCons (a 0 && τ.isDiff) τ (dualList (fun i => a (i + 1)) Γ)

/-- The sizes of the shared arrays of the derivative program: a tangent array has the size of its array. -/
def dualSizes : (Nat → Bool) → List Ty → List Nat → List Nat
  | _, [], _ => []
  | a, τ :: Γ, ss =>
    bif a 0 && τ.isDiff then ss.headD 0 :: ss.headD 0 :: dualSizes (fun i => a (i + 1)) Γ ss.tail
    else ss.headD 0 :: dualSizes (fun i => a (i + 1)) Γ ss.tail

/-- A list of flags as a mask by position (`false` beyond the list). -/
def maskOf (l : List Bool) : Nat → Bool := fun i => l.getD i false

namespace VMap

variable {Γ Γ' Δ Δ' : List Ty}

/-- Nothing is differentiated. -/
protected def id : VMap Γ Γ := ⟨fun v => v, fun _ => none⟩

/-- Under a binder without a tangent. -/
def keep (m : VMap Γ Γ') (σ : Ty) : VMap (σ :: Γ) (σ :: Γ') where
  prim v := match v with
    | .here => .here
    | .there v => .there (m.prim v)
  tan v := match v with
    | .here => none
    | .there v => (m.tan v).map .there

/-- Under a binder with a tangent: the variable is the innermost, its tangent the next. -/
def dual (m : VMap Γ Γ') (σ : Ty) : VMap (σ :: Γ) (σ :: σ :: Γ') where
  prim v := match v with
    | .here => .here
    | .there v => .there (.there (m.prim v))
  tan v := match v with
    | .here => some (.there .here)
    | .there v => (m.tan v).map fun u => .there (.there u)

/-- Under a binder of the derivative program only. -/
def weaken (m : VMap Γ Γ') (σ : Ty) : VMap Γ (σ :: Γ') :=
  ⟨fun v => .there (m.prim v), fun v => (m.tan v).map .there⟩

/-- Under a binder, with a tangent (`b`) or not. -/
def cons (m : VMap Γ Γ') (b : Bool) (τ : Ty) : VMap (τ :: Γ) (dualCons b τ Γ') :=
  match b with
  | true => m.dual τ
  | false => m.keep τ

/-- **The map of an activity mask.** -/
def ofMask : (a : Nat → Bool) → (Γ : List Ty) → VMap Γ (dualList a Γ)
  | _, [] => VMap.id
  | a, τ :: Γ => (ofMask (fun i => a (i + 1)) Γ).cons (a 0 && τ.isDiff) τ

/-- A prefix that is kept. -/
def pre : (Δ : List Ty) → VMap Γ Γ' → VMap (Δ ++ Γ) (Δ ++ Γ')
  | [], m => m
  | τ :: Δ, m => (pre Δ m).keep τ

/-- Two maps side by side. -/
def append (m₁ : VMap Γ Γ') (m₂ : VMap Δ Δ') : VMap (Γ ++ Δ) (Γ' ++ Δ') where
  prim v := match Var.split Γ v with
    | .inl u => Var.inl (m₁.prim u)
    | .inr u => Var.inr Γ' (m₂.prim u)
  tan v := match Var.split Γ v with
    | .inl u => (m₁.tan u).map Var.inl
    | .inr u => (m₂.tan u).map (Var.inr Γ')

end VMap

open NumLean NumLean.Tensor in
/-- **The derivative rule of a primitive**, given apart from the primitive: the module that differentiates a
program supplies the rules of the primitives it calls, whoever defined them. A rule is found by the name of the
primitive (`PrimRule.find`).

* `tan args ret xs dxs fb` is the tangent of a call with the arguments `xs` and their tangents `dxs`; a rule
  returns `fb` at argument and result types it does not know.
* `ok args ret f v` is the proposition under which `tan` is the tangent of a call of `f` at the values `v`: that
  `f` **is** the function the rule is about (its `spec`, an equation proved by `rfl`), and that this function has
  a derivative at `v`. It is stated in every model `R`. It is `False` at types the rule does not know. It becomes part of `Kernel.Smooth`.
* `total args ret f` is a check of the primitive under which `ok` holds at all values (`total_ok`): for a rule of
  an operation of NumLean's library that has a derivative everywhere, that `f` is that operation (`f.lib`, whose
  meaning is `f.spec` by `Prim.lib_spec`). A call that passes it is accepted by the check of a program
  (`Kernel.smoothCheck`). The default accepts nothing, and then `ok` is proved where the rule is used.

That the rule is right is `PrimRule.Correct` (`Fwd/ExprCorrect.lean`), a proof given with the rule. -/
structure PrimRule : Type 2 where
  name : String
  tan : {S : Sig} → {Γ : List Ty} → (args : List Ty) → (ret : Ty) →
    (xs dxs : (i : Fin args.length) → Expr S Γ (args.get i)) → (fb : Expr S Γ ret) → Expr S Γ ret
  ok : {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] → (args : List Ty) →
    (ret : Ty) → Prim args ret → Env R args → Prop
  total : (args : List Ty) → (ret : Ty) → Prim args ret → Bool := fun _ _ _ => false
  total_ok : ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (args : List Ty)
      (ret : Ty) (f : Prim args ret), total args ret f = true → ∀ v : Env R args, ok args ret f v := by
    intros; contradiction

/-- The rule of the primitive with the name `name`: the first one of the list. -/
def PrimRule.find (rules : List PrimRule) (name : String) : Option PrimRule :=
  rules.find? fun r => r.name == name

/-- The maps of a signature: the parameters, the buffers and the outputs; and the derivative rules of the
primitives. -/
structure SMap (S S' : Sig) where
  params : VMap S.params S'.params
  bufs : VMap S.bufs S'.bufs
  outs : VMap S.outs S'.outs
  rules : List PrimRule := []

end NumLean.KernelLang
