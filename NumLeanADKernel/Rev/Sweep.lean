/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.ExprCorrect
public import NumLean.Kernel.IR.SubstLemmas

/-!
# The sweep of an expression: reverse mode of one expression

The building block of the transpose of a statement (`Rev/SweepStmt.lean`): `Expr.sweepG σ m msk e sel ct` is
the statement that adds `ct` times the partial derivatives of `e` to the cotangents of its operands, which are
at the places of the tangents of the map `m` of `Expr.tan` (and in the mask `msk`; the transpose passes the mask
of all locals). `sel = none` sweeps a real, `sel = some n` the component `n` of a small array.

The grammar at active positions (`Expr.active`): the locals with a cotangent, components `v[n]` of them and of
`vec(…)` and of a broadcast with a literal `n`, the unary and binary real operations (`RBin.cotL`, `RBin.cotR`:
the factors of `RBin.tan`; the division in the form that needs no `≠ 0`), and `select`: its transpose is an `if`
on the primal condition, so the branch that is not taken is not swept and a value that it would not compute (a
division by zero) never meets a cotangent. Anything else at an active position (a vector operation, `dot`, a
call of a primitive) is refused (`none`); an expression that is not active emits nothing. The primal
subexpressions are printed again in the cotangents of their operands: no sharing inside one expression.

`Expr.sweepComps` sweeps the components of a small array with the components of a cotangent local,
`Expr.sweepVal` the value of a `let` of a real or a small array. The algebra (`RUn.Lemmas.tanVal_mul`,
`RBin.Lemmas.cotVal_mul`, `Lemmas.sum_vset_add`, `Ty.dotVal`, `Ty.selPart`) and the congruences of
`Expr.prim` are here; the identities are in `Rev/SweepStmt.lean` (`Lemmas.sweepG_spec2`).
-/

@[expose] public section

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

attribute [local instance] nnfOfOps

/-! ### Masks -/

/-- **A choice of locals**: the places of the cotangents (the locals that the pairing sums over). -/
abbrev Mask (Γ : List Ty) : Type := {τ : Ty} → Var Γ τ → Bool

/-- The map under two binders of the transpose only (the cotangent and the value of a `let`). -/
def VMap.skip2 {Γ Γ' : List Ty} (m : VMap Γ Γ') (τ : Ty) : VMap Γ (τ :: τ :: Γ') :=
  ⟨fun v => .there (.there (m.prim v)), fun v => (m.tan v).map fun u => .there (.there u)⟩

section Syntax

variable {S S' : Sig} {Γ Γ' : List Ty}

/-- The integer literal that an expression is, if it is one. -/
def Expr.asLit? : Expr S Γ .int → Option Int
  | .litInt n => some n
  | _ => none

/-- **The cotangent of the first operand of a binary operation** at `a`, `b`, from the cotangent `ct` of the
result: `ct` times the factor of the tangent of the first operand in `RBin.tan`. -/
def RBin.cotL (op : RBin) (a b ct : Expr S Γ .real) : Expr S Γ .real :=
  match op with
  | .add => ct
  | .sub => ct
  | .mul => .rbin .mul ct b
  | .div => .rbin .div (.rbin .mul ct b) (.rbin .mul b b)
  | .min => .select (.rcmp .le a b) ct (.litNat 0)
  | .max => .select (.rcmp .le a b) (.litNat 0) ct

/-- **The cotangent of the second operand of a binary operation**. -/
def RBin.cotR (op : RBin) (a b ct : Expr S Γ .real) : Expr S Γ .real :=
  match op with
  | .add => ct
  | .sub => .runa .neg ct
  | .mul => .rbin .mul a ct
  | .div => .runa .neg (.rbin .div (.rbin .mul ct a) (.rbin .mul b b))
  | .min => .select (.rcmp .le a b) (.litNat 0) ct
  | .max => .select (.rcmp .le a b) ct (.litNat 0)

namespace Expr.Lemmas

/-- An expression that `asLit?` finds is that literal. -/
theorem eq_of_asLit? {e : Expr S Γ .int} {n : Int} (h : e.asLit? = some n) : e = .litInt n := by
  cases e <;> simp only [Expr.asLit?, Option.some.injEq, reduceCtorEq] at h
  rw [h]

end Expr.Lemmas

/-- **The statement of a leaf of the sweep**: the cotangent `ct` added to the cotangent local `dv` (a real), or
to its component `n` (a small array). `none` for another type or selection. -/
def sweepLeaf : (τ : Ty) → Var Γ' τ → Option Int → Expr S' Γ' .real → Option (Stmt S' Γ')
  | .real, dv, none, ct => some (.assign dv (.rbin .add (.var dv) ct))
  | .arr s, dv, some n, ct =>
    some (bif decide (0 ≤ n) && decide (n.toNat < s.numel) then
      .setComp dv (.litInt n) (.rbin .add (.comp (.var dv) (.litInt n)) ct) else .skip)
  | _, _, _, _ => none

/-- **The sweep of an expression** in the transpose of a forward derivative with the maps `σ`, `m`: the
statement that adds `ct` times the partial derivatives of `e` to the cotangents of its operands (the places of
the tangents of `m`, which must be in the mask `msk`). `sel = none` sweeps a real; `sel = some n` sweeps the
component `n` of a small array. `none` when an active position has a constructor outside the grammar (module
docstring). -/
def Expr.sweepG (σ : SMap S S') (m : VMap Γ Γ') (msk : Mask Γ') :
    {τ : Ty} → Expr S Γ τ → Option Int → Expr S' Γ' .real → Option (Stmt S' Γ')
  | τ, .var v, sel, ct =>
    match m.tan v with
    | none => some .skip
    | some dv => bif msk dv then sweepLeaf τ dv sel ct else none
  | _, .runa op a, none, ct =>
    bif a.active σ m then a.sweepG σ m msk none (op.tan (a.prim σ m) ct) else some .skip
  | _, .rbin op a b, none, ct =>
    bif a.active σ m || b.active σ m then
      match a.sweepG σ m msk none (op.cotL (a.prim σ m) (b.prim σ m) ct),
        b.sweepG σ m msk none (op.cotR (a.prim σ m) (b.prim σ m) ct) with
      | some sa, some sb => some (.seq sa sb)
      | _, _ => none
    else some .skip
  | _, .select c a b, sel, ct =>
    bif a.active σ m || b.active σ m then
      match a.sweepG σ m msk sel ct, b.sweepG σ m msk sel ct with
      | some sa, some sb => some (.ite (c.prim σ m) sa sb)
      | _, _ => none
    else some .skip
  | _, .comp a k, none, ct =>
    bif a.active σ m then
      match k.asLit? with
      | some n => a.sweepG σ m msk (some n) ct
      | none => none
    else some .skip
  | _, .vofFn (s := s) g, some n, ct =>
    if h : 0 ≤ n ∧ n.toNat < s.numel then (g ⟨n.toNat, h.2⟩).sweepG σ m msk none ct else some .skip
  | _, .vconst (s := s) a, some n, ct =>
    bif decide (0 ≤ n) && decide (n.toNat < s.numel) then a.sweepG σ m msk none ct else some .skip
  | _, e, _, _ => bif e.active σ m then none else some .skip

/-- The sweeps of the components `0, …, n - 1` of a small array `e`, in order, the cotangent of the component
`q` being the component `q` of the local `ctv`. -/
def Expr.sweepComps (σ : SMap S S') (m : VMap Γ Γ') (msk : Mask Γ') {r : Rank} {s : Shape r} (e : Expr S Γ (.arr s))
    (ctv : Var Γ' (.arr s)) : Nat → Option (Stmt S' Γ')
  | 0 => some .skip
  | n + 1 =>
    match e.sweepComps σ m msk ctv n, e.sweepG σ m msk (some (n : Int)) (.comp (.var ctv) (.litInt (n : Int))) with
    | some a, some b => some (.seq a b)
    | _, _ => none

/-- **The sweep of the value of a `let`** with the cotangent local `ctv`: a real is swept with `ctv`, a small
array component by component. -/
def Expr.sweepVal (σ : SMap S S') (m : VMap Γ Γ') (msk : Mask Γ') : (τ : Ty) → Expr S Γ τ → Var Γ' τ →
    Option (Stmt S' Γ')
  | .real, e, ctv => e.sweepG σ m msk none (.var ctv)
  | .arr s, e, ctv => e.sweepComps σ m msk ctv s.numel
  | _, _, _ => none

end Syntax

/-! ### The values -/

section Model

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {S S' : Sig} {Γ Γ' : List Ty}

/-- A value of a type that carries a derivative is zero (nothing is said of the other types). -/
def Ty.IsZero : (τ : Ty) → τ.denote R → Prop
  | .real, x => x = 0
  | .arr s, x => ∀ k : Fin s.numel, SmallTensor.getFlat (s := s) x k = 0
  | _, _ => True

/-- The value of `RBin.cotL`. -/
def RBin.cotLVal (op : RBin) (a b ct : R) : R :=
  match op with
  | .add => ct
  | .sub => ct
  | .mul => ct * b
  | .div => ct * b / (b * b)
  | .min => bif Cmp.evalReal .le a b then ct else litNatVal 0
  | .max => bif Cmp.evalReal .le a b then litNatVal 0 else ct

/-- The value of `RBin.cotR`. -/
def RBin.cotRVal (op : RBin) (a b ct : R) : R :=
  match op with
  | .add => ct
  | .sub => -ct
  | .mul => a * ct
  | .div => -(ct * a / (b * b))
  | .min => bif Cmp.evalReal .le a b then litNatVal 0 else ct
  | .max => bif Cmp.evalReal .le a b then ct else litNatVal 0

/-- The expression `RBin.cotL` computes `RBin.cotLVal`. -/
theorem RBin.Lemmas.eval_cotL (c : Ctx R S) (ρ : Env R Γ) (op : RBin) (a b ct : Expr S Γ .real) :
    (op.cotL a b ct).eval c ρ = op.cotLVal (a.eval c ρ) (b.eval c ρ) (ct.eval c ρ) := by
  cases op <;> rfl

/-- The expression `RBin.cotR` computes `RBin.cotRVal`. -/
theorem RBin.Lemmas.eval_cotR (c : Ctx R S) (ρ : Env R Γ) (op : RBin) (a b ct : Expr S Γ .real) :
    (op.cotR a b ct).eval c ρ = op.cotRVal (a.eval c ρ) (b.eval c ρ) (ct.eval c ρ) := by
  cases op <;> rfl

/-- The zero of `zeroOr` is zero. -/
theorem Expr.Lemmas.isZero_zeroOr (c : Ctx R S) (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    Ty.IsZero τ ((Expr.zeroOr τ e).eval c ρ) := by
  cases τ with
  | real => rfl
  | arr s => exact fun k => Lemmas.getFlat_const _ k
  | _ => trivial

end Model

/-! ### The algebra -/

section Lawful

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {S S' : Sig} {Γ Γ' : List Ty}

/-- The tangent of a unary operation is linear in the tangent of the operand: its value at the cotangent is the
factor of the cotangent of the operand. -/
theorem RUn.Lemmas.tanVal_mul (op : RUn) (a cv da : R) : op.tanVal a cv * da = cv * op.tanVal a da := by
  cases op <;> simp only [RUn.tanVal]
  · ring
  · cases Cmp.evalReal .lt a (litNatVal 0) <;> simp only [Bool.cond_true, Bool.cond_false]
    ring
  · rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  · ring
  · rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  · ring
  · ring
  · ring

/-- **The cotangents of the operands of a binary operation**: their products with the tangents of the operands
add up to the cotangent times the tangent of the result. No operand needs to be nonzero. -/
theorem RBin.Lemmas.cotVal_mul (op : RBin) (a b cv da db : R) :
    op.cotLVal a b cv * da + op.cotRVal a b cv * db = cv * op.tanVal a b da db := by
  cases op <;> simp only [RBin.cotLVal, RBin.cotRVal, RBin.tanVal]
  · ring
  · ring
  · ring
  · rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  · cases Cmp.evalReal .le a b <;>
      simp only [Bool.cond_true, Bool.cond_false, show (litNatVal 0 : R) = 0 from rfl] <;> ring
  · cases Cmp.evalReal .le a b <;>
      simp only [Bool.cond_true, Bool.cond_false, show (litNatVal 0 : R) = 0 from rfl] <;> ring

/-- **Adding to a component of the accumulator**: the pairing with a direction `dV` grows by the value added
times the component of `dV`. Out of bounds nothing is set and the component is zero. -/
theorem Lemmas.sum_vset_add {r : Rank} {s : Shape r} (dV A : SmallTensor R s) (p : Nat) (x : R) :
    ∑ j, dV.getFlat j * (vset A (p : Int) (vcomp A (p : Int) + x)).getFlat j
      = ∑ j, dV.getFlat j * A.getFlat j + x * vcomp dV (p : Int) := by
  by_cases hp : p < s.numel
  · rw [Lemmas.vcomp_natCast _ _ hp, Lemmas.vcomp_natCast _ _ hp]
    have e : ∀ j : Fin s.numel, dV.getFlat j * (vset A (p : Int) (A.getFlat ⟨p, hp⟩ + x)).getFlat j
        = dV.getFlat j * A.getFlat j + (if j = ⟨p, hp⟩ then x * dV.getFlat ⟨p, hp⟩ else 0) := by
      intro j
      rw [Lemmas.vset_getFlat _ _ _ _ hp]
      by_cases e : j.val = p
      · obtain rfl : j = ⟨p, hp⟩ := Fin.ext e
        rw [ite_eq_left rfl, ite_eq_left rfl]
        ring
      · have ne : j ≠ ⟨p, hp⟩ := fun h => e (congrArg Fin.val h)
        rw [ite_eq_right e, ite_eq_right ne, add_zero]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
    simp
  · have h1 : ¬ (0 ≤ (p : Int) ∧ (p : Int).toNat < s.numel) := fun h => hp (by simpa using h.2)
    unfold vset vcomp
    rw [ite_eq_right h1, dite_eq_right h1, mul_zero, add_zero]

/-- **The tangent of an expression that is not active is zero**: its value, for every expression (no
smoothness). -/
theorem Expr.Lemmas.tan_isZero_of_inactive (σ : SMap S S') (m : VMap Γ Γ') (c : Ctx R S') (ρ : Env R Γ')
    {τ : Ty} (e : Expr S Γ τ) (h : e.active σ m = false) : Ty.IsZero τ ((e.tan σ m).eval c ρ) := by
  induction e with
  | var v =>
    simp only [Expr.active] at h
    cases ht : m.tan v with
    | some dv => rw [ht] at h; exact absurd h (by simp)
    | none => simp only [Expr.tan, ht]; exact isZero_zeroOr c ρ _
  | param v =>
    simp only [Expr.active] at h
    cases ht : σ.params.tan v with
    | some dv => rw [ht] at h; exact absurd h (by simp)
    | none => simp only [Expr.tan, ht]; exact isZero_zeroOr c ρ _
  | load b i =>
    simp only [Expr.active] at h
    cases ht : σ.bufs.tan b with
    | some dv => rw [ht] at h; exact absurd h (by simp)
    | none => simp only [Expr.tan, ht]; exact isZero_zeroOr c ρ _
  | loadv b n i =>
    simp only [Expr.active] at h
    cases ht : σ.bufs.tan b with
    | some dv => rw [ht] at h; exact absurd h (by simp)
    | none => simp only [Expr.tan, ht]; exact fun k => Lemmas.getFlat_const _ k
  | gid | len | dim | odim | gaxis | litInt | litBool | ineg | ibin | rcmp | icmp | not | and | or => trivial
  | litNat | litSci | toReal => rfl
  | runa op a => simp only [Expr.active] at h; simp only [Expr.tan, h]; rfl
  | rbin op a b => simp only [Expr.active] at h; simp only [Expr.tan, h]; rfl
  | select k a b _ iha ihb =>
    simp only [Expr.active, Bool.or_eq_false_iff] at h
    simp only [Expr.tan, Expr.eval]
    cases (k.prim σ m).eval c ρ
    · exact ihb h.2
    · exact iha h.1
  | vofFn f ih =>
    simp only [Expr.active, List.any_eq_false] at h
    intro k
    simp only [Expr.tan, Expr.eval, SmallTensor.Lemmas.getFlat_ofFlat]
    exact ih k (by simpa using h k (List.mem_finRange k))
  | vconst a ih =>
    intro k
    simp only [Expr.tan, Expr.eval, Lemmas.getFlat_const]
    exact ih h
  | vuna op a => simp only [Expr.active] at h; simp only [Expr.tan, h]; exact fun k => Lemmas.getFlat_const _ k
  | vbin op a b => simp only [Expr.active] at h; simp only [Expr.tan, h]; exact fun k => Lemmas.getFlat_const _ k
  | comp a k iha _ =>
    simp only [Expr.active] at h
    show vcomp _ _ = 0
    unfold vcomp
    split
    · exact iha h _
    · rfl
  | call f xs => simp only [Expr.active] at h; simp only [Expr.tan, h]; exact isZero_zeroOr c ρ _
  | dot a b iha ihb =>
    simp only [Expr.active, Bool.or_eq_false_iff] at h
    show vdot _ _ + vdot _ _ = 0
    unfold vdot
    rw [Lemmas.sumFn_eq_unrolledSum, Lemmas.sumFn_eq_unrolledSum, SmallTensor.Lemmas.unrolledSum_eq_sum,
      SmallTensor.Lemmas.unrolledSum_eq_sum, Finset.sum_eq_zero fun k _ => by rw [iha h.1 k, zero_mul],
      Finset.sum_eq_zero fun k _ => by rw [ihb h.2 k, mul_zero], add_zero]

/-- **The pairing of two values of a type** with a derivative: the product of two reals, the sum of the products
of the components of two small arrays; zero for another type. -/
noncomputable def Ty.dotVal : (τ : Ty) → τ.denote R → τ.denote R → R
  | .real, a, b => a * b
  | .arr _, a, b => ∑ k, SmallTensor.getFlat a k * SmallTensor.getFlat b k
  | _, _, _ => 0

/-- The real that a selection of a value names: the value of a real (`none`), the component `n` of a small array
(`some n`); zero otherwise. -/
noncomputable def Ty.selPart : (τ : Ty) → τ.denote R → Option Int → R
  | .real, x, none => x
  | .arr _, x, some n => vcomp x n
  | _, _, _ => 0

/-- The pairing of a value with a zero is zero. -/
theorem Ty.Lemmas.dotVal_zero_right {τ : Ty} (x y : τ.denote R) (hy : Ty.IsZero τ y) : Ty.dotVal τ x y = 0 := by
  cases τ with
  | real => show x * y = 0; rw [show y = 0 from hy, mul_zero]
  | arr s => exact Finset.sum_eq_zero fun k _ => by rw [hy k, mul_zero]
  | _ => rfl

/-- The pairing is symmetric. -/
theorem Ty.Lemmas.dotVal_comm {τ : Ty} (x y : τ.denote R) : Ty.dotVal τ x y = Ty.dotVal τ y x := by
  cases τ with
  | real => exact mul_comm x y
  | arr s => exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  | _ => rfl

/-- The pairing of two small arrays, by components at natural positions. -/
theorem Ty.Lemmas.dotVal_arr_sum {r : Rank} {s : Shape r} (x y : SmallTensor R s) :
    Ty.dotVal (.arr s) x y = ∑ q ∈ Finset.range s.numel, vcomp x (q : Int) * vcomp y (q : Int) := by
  show ∑ k, x.getFlat k * y.getFlat k = _
  rw [Finset.sum_range (fun q => vcomp x (q : Int) * vcomp y (q : Int))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Lemmas.vcomp_natCast _ _ q.isLt, Lemmas.vcomp_natCast _ _ q.isLt]

/-! #### Congruences of the expressions of the forward derivative -/

namespace Expr.Lemmas

omit [ToReal R] [LawfulROps R] in
/-- The value of an expression of the forward derivative depends on the places of the values only. -/
theorem eval_prim_congr (σ : SMap S S') (m : VMap Γ Γ') (c : Ctx R S') {ρ Φ : Env R Γ'}
    (h : ∀ {τ : Ty} (v : Var Γ τ), ρ.get (m.prim v) = Φ.get (m.prim v)) {τ : Ty} (e : Expr S Γ τ) :
    (e.prim σ m).eval c ρ = (e.prim σ m).eval c Φ := by
  induction e <;> simp only [Expr.prim, Expr.eval, *]

omit [ToReal R] [LawfulROps R] in
/-- The value under a binder of the derivative program. -/
theorem eval_prim_weaken (σ : SMap S S') (m : VMap Γ Γ') (τ₀ : Ty) (c : Ctx R S') (ρ : Env R (τ₀ :: Γ'))
    {τ : Ty} (e : Expr S Γ τ) : (e.prim σ (m.weaken τ₀)).eval c ρ = (e.prim σ m).eval c ρ.2 := by
  induction e with
  | var v => rfl
  | _ => simp only [Expr.prim, Expr.eval, *]

end Expr.Lemmas

omit [ToReal R] [LawfulROps R] in
/-- The selection of a zero is zero. -/
theorem Ty.Lemmas.selPart_of_isZero {τ : Ty} {x : τ.denote R} (h : Ty.IsZero τ x) (sel : Option Int) :
    Ty.selPart τ x sel = 0 := by
  cases τ with
  | real => cases sel with
    | none => exact h
    | some _ => rfl
  | arr s => cases sel with
    | none => rfl
    | some n =>
      show vcomp x n = 0
      unfold vcomp
      split
      · exact h _
      · rfl
  | _ => cases sel <;> rfl

omit [ToReal R] [LawfulROps R] in
/-- The selection of a selection. -/
theorem Ty.Lemmas.selPart_cond {τ : Ty} (b : Bool) (x y : τ.denote R) (sel : Option Int) :
    Ty.selPart τ (bif b then x else y) sel = bif b then Ty.selPart τ x sel else Ty.selPart τ y sel := by
  cases b <;> rfl

end Lawful

end NumLean.KernelLang
