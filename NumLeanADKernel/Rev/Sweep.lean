import NumLeanADKernel.Fwd.ExprCorrect
import NumLean.Kernel.IR.SubstLemmas

/-!
# Reverse mode of a straight-line statement, against its forward derivative

The forward derivative of a statement (`Stmt.fwd`, `Fwd/Transform.lean`) keeps every local `x` of a type with a
derivative next to its tangent `dx`. Here is its **transpose**: a statement in the *same* locals in which the
place of the tangent holds a *cotangent*. For a straight-line body (a chain of `let`s that ends in the returned
small array) the transpose is

```
let x₁ := e₁ (cotangent x̄₁ := 0)   … the forward pass: every let once, kept as a local (the tape)
  let x₂ := e₂ (x̄₂ := 0)
    …
      sweep of the outputs:   x̄ⱼ += ∂(output q)/∂xⱼ · w_q   for the operands of the outputs
    sweep of e₂ with the cotangent x̄₂
sweep of e₁ with the cotangent x̄₁
```

the sweep of a let runs after the transposes of the lets inside its scope, so its cotangent is complete. No
`let` is evaluated twice; the primal subexpressions of one `let` are printed again in the cotangents of its
operands (no sharing inside one expression), so the cost is the sum over the lets of their size times their
depth.

* `Expr.sweepG σ m msk e sel ct`: **the sweep of an expression** with the cotangent `ct` (of the expression, or of
  its component `n` when `sel = some n`): the statement that adds to the cotangent locals of its operands. The
  grammar at active positions: the locals with a cotangent, components `v[n]` of them and of `vec(…)` with a
  literal `n`, the unary and binary real operations, and `select` (its transpose is an `if` on the primal
  condition: the branch that is not taken is not swept, so a value that the branch would not compute, a division
  by zero, never meets a cotangent). Anything else at an active position is refused (`none`); an expression
  that is not active emits nothing.
* `Body.revB`: **the transpose of a straight-line body** whose statement is `b.toAssign σ dst` (the form of the
  local function of a pattern kernel), in the locals of its forward derivative.
* `Expr.Lemmas.sweepG_spec`, `Body.Lemmas.revB_spec`: **the identities**. For a mask `msk` of the cotangent
  locals, the pairing `Env.pairM msk Φ ρ` of the tangents in `Φ` (an environment of the forward derivative) with
  the cotangents in `ρ` grows by the cotangent of the output paired with the tangent of the output that the
  forward derivative computes from `Φ`. Pure algebra over a lawful scalar: no smoothness, no limit; the
  derivative comes from `Stmt.fwd_correct` afterwards.
-/

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

attribute [local instance] nnfOfOps

/-! ### Masks, the pairing -/

/-- **A choice of locals**: the places of the cotangents (the locals that the pairing sums over). -/
abbrev Mask (Γ : List Ty) : Type := {τ : Ty} → Var Γ τ → Bool

/-- The mask under a binder: the new local is in it when `b`. -/
def Mask.cons {Γ : List Ty} (msk : Mask Γ) (b : Bool) (τ : Ty) : Mask (τ :: Γ) := fun {_} v =>
  match v with
  | .here => b
  | .there v => msk v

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

/-- The expression has no call of a primitive (whose derivative rule is a function of expressions, of which
nothing is known). -/
def Expr.callFree : {τ : Ty} → Expr S Γ τ → Bool
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _
  | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => true
  | _, .loadv _ _ i => i.callFree
  | _, .load _ i => i.callFree
  | _, .runa _ a => a.callFree
  | _, .rbin _ a b => a.callFree && b.callFree
  | _, .ineg a => a.callFree
  | _, .ibin _ a b => a.callFree && b.callFree
  | _, .rcmp _ a b => a.callFree && b.callFree
  | _, .icmp _ a b => a.callFree && b.callFree
  | _, .not a => a.callFree
  | _, .and a b => a.callFree && b.callFree
  | _, .or a b => a.callFree && b.callFree
  | _, .select c a b => c.callFree && a.callFree && b.callFree
  | _, .toReal a => a.callFree
  | _, .vofFn f => (List.finRange _).all fun j => (f j).callFree
  | _, .vconst a => a.callFree
  | _, .vuna _ a => a.callFree
  | _, .vbin _ a b => a.callFree && b.callFree
  | _, .comp a k => a.callFree && k.callFree
  | _, .call _ _ => false
  | _, .dot a b => a.callFree && b.callFree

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

/-! ### The transpose of a straight-line body -/

section Body

variable {S S0 S0' : Sig} {Δ : List Ty}

/-- **The transpose of a straight-line body**, whose statement is `b.toAssign σs dst` and whose forward
derivative is `(b.toAssign σs dst).fwd smap acts m`: a statement in the locals `Γ'` of the forward derivative, in
which the place of the tangent of the result (`dd`) holds the cotangent of the result and the places in the
mask `msk` hold cotangents. A `let` with a tangent gets a cotangent local, initially zero; its value is computed
once; its sweep runs after the transpose of the rest of the body. `none` for a body with a statement
(`Body.seq`), a returned expression that is not `vec(…)` of its outputs, a `let` with a call of a primitive,
or an active position outside the grammar of `Expr.sweepG`. -/
def Body.revB (σs : Subst S S0 Δ) {τo : Ty} (dst : Var Δ τo) (smap : SMap S0 S0') (acts : Nat → Bool) :
    {Γ Γ' : List Ty} → Body S Γ τo → VMap (Γ ++ Δ) Γ' → Mask Γ' → Var Γ' τo → Option (Stmt S0' Γ')
  | _, _, .ret e, m, msk, dd => (e.subst σs).sweepVal smap m msk τo dd
  | Γ, _, .letMut (σ := τ) e rest, m, msk, dd =>
    match τ.isDiff && acts (Γ ++ Δ).length with
    | true =>
      bif (e.subst σs).callFree then
        match rest.revB σs dst smap acts (m.dual τ) (Mask.cons (Mask.cons msk true τ) false τ) (.there (.there dd)),
          (e.subst σs).sweepVal smap (m.skip2 τ) (Mask.cons (Mask.cons msk false τ) false τ) τ (.there .here) with
        | some r, some sw =>
          some (.letMut (Expr.zeroOr τ ((e.subst σs).prim smap m))
            (.letMut ((e.subst σs).prim smap (m.weaken τ)) (.seq r sw)))
        | _, _ => none
      else none
    | false =>
      (rest.revB σs dst smap acts (m.keep τ) (Mask.cons msk false τ) (.there dd)).map fun r =>
        .letMut ((e.subst σs).prim smap m) r
  | _, _, .seq _ _, _, _, _ => none

end Body

/-! ### The values -/

section Model

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {S S' : Sig} {Γ Γ' : List Ty}

/-- A value of a type that carries a derivative is zero (nothing is said of the other types). -/
def Ty.IsZero : (τ : Ty) → τ.denote R → Prop
  | .real, x => x = 0
  | .arr s, x => ∀ k : Fin s.numel, SmallTensor.getFlat (s := s) x k = 0
  | _, _ => True

/-- The value of a real; zero for a value of another type. -/
def Ty.realPart : (τ : Ty) → τ.denote R → R
  | .real, x => x
  | _, _ => 0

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

/-- The value of a real of a zero is zero. -/
theorem Ty.Lemmas.realPart_of_isZero {τ : Ty} {x : τ.denote R} (h : Ty.IsZero τ x) : Ty.realPart τ x = 0 := by
  cases τ with
  | real => exact h
  | _ => rfl

/-- The value of a real of a selection. -/
theorem Ty.Lemmas.realPart_cond {τ : Ty} (b : Bool) (x y : τ.denote R) :
    Ty.realPart τ (bif b then x else y) = bif b then Ty.realPart τ x else Ty.realPart τ y := by
  cases b <;> rfl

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

/-- **The pairing of the locals in the mask**: the tangents in `Φ` with the cotangents in `ρ`. -/
noncomputable def Env.pairM : {Γ : List Ty} → Mask Γ → Env R Γ → Env R Γ → R
  | [], _, _, _ => 0
  | τ :: _, msk, Φ, ρ =>
    (bif msk (Var.here : Var (τ :: _) τ) then Ty.dotVal τ Φ.1 ρ.1 else 0) + Env.pairM (fun v => msk (.there v)) Φ.2 ρ.2

/-- `ρ'` has the values of `ρ` at the locals outside the mask. -/
def Env.AgreeOff {Γ : List Ty} (msk : Mask Γ) (ρ ρ' : Env R Γ) : Prop :=
  ∀ (τ : Ty) (v : Var Γ τ), msk v = false → ρ'.get v = ρ.get v

namespace Env.Lemmas

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem agreeOff_refl {Γ : List Ty} (msk : Mask Γ) (ρ : Env R Γ) : Env.AgreeOff msk ρ ρ := fun _ _ _ => rfl

omit [ROps R] [ToReal R] [LawfulROps R] in
theorem agreeOff_trans {Γ : List Ty} {msk : Mask Γ} {ρ₁ ρ₂ ρ₃ : Env R Γ} (h₁ : Env.AgreeOff msk ρ₁ ρ₂)
    (h₂ : Env.AgreeOff msk ρ₂ ρ₃) : Env.AgreeOff msk ρ₁ ρ₃ := fun τ v hv => (h₂ τ v hv).trans (h₁ τ v hv)

omit [ROps R] [ToReal R] [LawfulROps R] in
/-- Setting a local in the mask keeps the others. -/
theorem agreeOff_set {Γ : List Ty} {msk : Mask Γ} {τ : Ty} (v : Var Γ τ) (hv : msk v = true) (x : τ.denote R)
    (ρ : Env R Γ) : Env.AgreeOff msk ρ (ρ.set v x) := by
  intro σ w hw
  refine Env.Lemmas.get_set_ne v w x ρ fun h => ?_
  obtain ⟨hτ, hvw⟩ := Var.Lemmas.eq_of_idx v w h
  subst hτ
  subst hvw
  simp only [hv] at hw
  exact Bool.noConfusion hw

/-- **The pairing after a local in the mask is set**: it changes by the pairing of the new value minus that of
the old. -/
theorem pairM_set : ∀ {Γ : List Ty} (msk : Mask Γ) {τ : Ty} (v : Var Γ τ) (x : τ.denote R) (Φ ρ : Env R Γ),
    msk v = true →
    Env.pairM msk Φ (ρ.set v x) = Env.pairM msk Φ ρ + (Ty.dotVal τ (Φ.get v) x - Ty.dotVal τ (Φ.get v) (ρ.get v))
  | _ :: _, msk, _, .here, x, Φ, ρ, hv => by
    simp only [Env.pairM, Env.set, Env.get]
    rw [show msk (Var.here : Var (_ :: _) _) = true from hv, Bool.cond_true, Bool.cond_true]
    ring
  | _ :: _, msk, _, .there v, x, Φ, ρ, hv => by
    simp only [Env.pairM, Env.set, Env.get]
    rw [pairM_set (fun w => msk (.there w)) v x Φ.2 ρ.2 hv]
    ring

/-- The pairing depends on the cotangents in the mask only. -/
theorem pairM_congr : ∀ {Γ : List Ty} (msk : Mask Γ) (Φ ρ ρ' : Env R Γ),
    (∀ {τ : Ty} (v : Var Γ τ), msk v = true → ρ'.get v = ρ.get v) → Env.pairM msk Φ ρ' = Env.pairM msk Φ ρ
  | [], _, _, _, _, _ => rfl
  | _ :: _, msk, Φ, ρ, ρ', h => by
    simp only [Env.pairM]
    rw [pairM_congr (fun w => msk (.there w)) Φ.2 ρ.2 ρ'.2 fun w hw => h (.there w) hw]
    cases hm : msk (Var.here : Var (_ :: _) _)
    · rfl
    · rw [show ρ'.1 = ρ.1 from h .here hm]

end Env.Lemmas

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

/-- The activity under two binders of the transpose. -/
theorem active_skip2 (σ : SMap S S') (m : VMap Γ Γ') (τ₀ : Ty) {τ : Ty} (e : Expr S Γ τ) :
    e.active σ (m.skip2 τ₀) = e.active σ m := by
  induction e with
  | var v => simp only [Expr.active, VMap.skip2, Option.isSome_map]
  | _ => simp only [Expr.active, *]

omit [ToReal R] [LawfulROps R] in
/-- The value under two binders of the transpose. -/
theorem eval_prim_skip2 (σ : SMap S S') (m : VMap Γ Γ') (τ₀ : Ty) (c : Ctx R S')
    (ρ : Env R (τ₀ :: τ₀ :: Γ')) {τ : Ty} (e : Expr S Γ τ) :
    (e.prim σ (m.skip2 τ₀)).eval c ρ = (e.prim σ m).eval c ρ.2.2 := by
  induction e with
  | var v => rfl
  | _ => simp only [Expr.prim, Expr.eval, *]

omit [ToReal R] [LawfulROps R] in
/-- The value under a binder of the derivative program. -/
theorem eval_prim_weaken (σ : SMap S S') (m : VMap Γ Γ') (τ₀ : Ty) (c : Ctx R S') (ρ : Env R (τ₀ :: Γ'))
    {τ : Ty} (e : Expr S Γ τ) : (e.prim σ (m.weaken τ₀)).eval c ρ = (e.prim σ m).eval c ρ.2 := by
  induction e with
  | var v => rfl
  | _ => simp only [Expr.prim, Expr.eval, *]

omit [ToReal R] [LawfulROps R] in
/-- The tangent under two binders of the transpose, for an expression without a call of a primitive. -/
theorem eval_tan_skip2 (σ : SMap S S') (m : VMap Γ Γ') (τ₀ : Ty) (c : Ctx R S')
    (ρ : Env R (τ₀ :: τ₀ :: Γ')) {τ : Ty} (e : Expr S Γ τ) (hcf : e.callFree = true) :
    (e.tan σ (m.skip2 τ₀)).eval c ρ = (e.tan σ m).eval c ρ.2.2 := by
  induction e with
  | @var τ' v =>
    simp only [Expr.tan, VMap.skip2]
    cases m.tan v with
    | some dv => rfl
    | none => cases τ' <;> rfl
  | @param τ' v =>
    simp only [Expr.tan]
    split <;> cases τ' <;> rfl
  | @load τ' b i ih =>
    simp only [Expr.tan]
    split
    · simp only [Expr.eval, eval_prim_skip2]
    · cases τ' <;> simp only [Expr.zeroOr, Expr.eval, eval_prim_skip2]
  | loadv b n i ih =>
    simp only [Expr.tan]
    split
    · simp only [Expr.eval, eval_prim_skip2]
    · rfl
  | runa op a ih =>
    simp only [Expr.callFree] at hcf
    simp only [Expr.tan, active_skip2]
    split
    · simp only [RUn.eval_tan, eval_prim_skip2, ih hcf]
    · rfl
  | rbin op a b iha ihb =>
    simp only [Expr.callFree, Bool.and_eq_true] at hcf
    simp only [Expr.tan, active_skip2]
    split
    · simp only [RBin.eval_tan, eval_prim_skip2, iha hcf.1, ihb hcf.2]
    · rfl
  | select k a b ihk iha ihb =>
    simp only [Expr.callFree, Bool.and_eq_true] at hcf
    simp only [Expr.tan, Expr.eval, eval_prim_skip2, iha hcf.1.2, ihb hcf.2]
  | vofFn f ih =>
    simp only [Expr.callFree, List.all_eq_true] at hcf
    simp only [Expr.tan, Expr.eval, ih _ (hcf _ (List.mem_finRange _))]
  | vconst a ih =>
    simp only [Expr.callFree] at hcf
    simp only [Expr.tan, Expr.eval, ih hcf]
  | vuna op a ih =>
    simp only [Expr.callFree] at hcf
    simp only [Expr.tan, active_skip2]
    split <;> simp only [Expr.eval, RUn.eval_tan, eval_prim_skip2, ih hcf]
  | vbin op a b iha ihb =>
    simp only [Expr.callFree, Bool.and_eq_true] at hcf
    simp only [Expr.tan, active_skip2]
    split <;> simp only [Expr.eval, RBin.eval_tan, eval_prim_skip2, iha hcf.1, ihb hcf.2]
  | comp a k iha ihk =>
    simp only [Expr.callFree, Bool.and_eq_true] at hcf
    simp only [Expr.tan, Expr.eval, eval_prim_skip2, iha hcf.1]
  | call f xs ih => simp only [Expr.callFree] at hcf; exact Bool.noConfusion hcf
  | dot a b iha ihb =>
    simp only [Expr.callFree, Bool.and_eq_true] at hcf
    simp only [Expr.tan, Expr.eval, eval_prim_skip2, iha hcf.1, ihb hcf.2]
  | _ => simp only [Expr.tan, Expr.eval, eval_prim_skip2]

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

namespace Expr.Lemmas

/-- **The identity of the sweep of an expression.** For a sweep `st` of `e` with the cotangent `ct`, and an
environment `ρ` of the transpose whose values are those of the environment `Φ` of the forward derivative: the
statement changes only cotangents (locals in the mask), and the pairing of the tangents in `Φ` with the
cotangents grows by the value `cv` of `ct` times the tangent of `e` (or of its component) that the forward
derivative computes from `Φ`. The value of `ct` must not depend on the cotangents. Pure algebra. -/
theorem sweepG_spec (σ : SMap S S') (m : VMap Γ Γ') (msk : Mask Γ') (c : Ctx R S')
    (hmp : ∀ {τ : Ty} (v : Var Γ τ), msk (m.prim v) = false) (Φ : Env R Γ') :
    ∀ {τ : Ty} (e : Expr S Γ τ) (sel : Option Int) (ct : Expr S' Γ' .real) (st : Stmt S' Γ'),
      e.sweepG σ m msk sel ct = some st →
      ∀ (ρ : Env R Γ') (cv : R),
        (∀ {τ : Ty} (v : Var Γ τ), ρ.get (m.prim v) = Φ.get (m.prim v)) →
        (∀ ρ₁ : Env R Γ', Env.AgreeOff msk ρ ρ₁ → ct.eval c ρ₁ = cv) →
        Env.AgreeOff msk ρ (st.eval c ρ) ∧
          Env.pairM msk Φ (st.eval c ρ) = Env.pairM msk Φ ρ + cv * Ty.selPart τ ((e.tan σ m).eval c Φ) sel := by
  -- the values of the environments that agree off the mask are those of `Φ`
  have prims : ∀ (ρ ρ₁ : Env R Γ'), (∀ {τ : Ty} (v : Var Γ τ), ρ.get (m.prim v) = Φ.get (m.prim v)) →
      Env.AgreeOff msk ρ ρ₁ → ∀ {τ : Ty} (v : Var Γ τ), ρ₁.get (m.prim v) = Φ.get (m.prim v) :=
    fun ρ ρ₁ hρ h₁ _ v => (h₁ _ _ (hmp v)).trans (hρ v)
  -- an expression that is not active: nothing is emitted, and its tangent is zero
  have inact : ∀ {τ : Ty} (e : Expr S Γ τ) (sel : Option Int), e.active σ m = false →
      ∀ (ρ : Env R Γ') (cv : R),
        Env.AgreeOff msk ρ ((Stmt.skip : Stmt S' Γ').eval c ρ) ∧
          Env.pairM msk Φ ((Stmt.skip : Stmt S' Γ').eval c ρ)
            = Env.pairM msk Φ ρ + cv * Ty.selPart τ ((e.tan σ m).eval c Φ) sel := by
    intro τ e sel h ρ cv
    refine ⟨Env.Lemmas.agreeOff_refl msk ρ, ?_⟩
    rw [Ty.Lemmas.selPart_of_isZero (Expr.Lemmas.tan_isZero_of_inactive σ m c Φ e h), mul_zero, add_zero]
    rfl
  have other : ∀ {b : Bool} {st : Stmt S' Γ'},
      (bif b then none else some Stmt.skip) = some st → b = false ∧ st = .skip := by
    intro b st h
    cases b with
    | true => exact absurd h (by simp)
    | false => exact ⟨rfl, (Option.some.inj h).symm⟩
  intro τ e
  induction e with
  | @var τ' v =>
    intro sel ct st h ρ cv hρ hct
    simp only [Expr.sweepG] at h
    cases hv : m.tan v with
    | none =>
      rw [hv] at h
      obtain rfl : Stmt.skip = st := Option.some.inj h
      exact inact _ sel (by simp only [Expr.active, hv, Option.isSome_none]) ρ cv
    | some dv =>
      simp only [hv] at h
      cases hm : msk dv with
      | false => simp only [hm, Bool.cond_false, reduceCtorEq] at h
      | true =>
        simp only [hm, Bool.cond_true] at h
        have htan : (Expr.var v : Expr S Γ τ').tan σ m = .var dv := by simp only [Expr.tan, hv]
        rw [htan]
        cases τ' with
        | real =>
          cases sel with
          | none =>
            obtain rfl : Stmt.assign dv (.rbin .add (.var dv) ct) = st := Option.some.inj h
            have hc : ct.eval c ρ = cv := hct ρ (Env.Lemmas.agreeOff_refl msk ρ)
            refine ⟨Env.Lemmas.agreeOff_set dv hm _ ρ, ?_⟩
            show Env.pairM msk Φ (ρ.set dv (ρ.get dv + ct.eval c ρ)) = _
            rw [Env.Lemmas.pairM_set msk dv _ Φ ρ hm, hc]
            show _ + (Φ.get dv * (ρ.get dv + cv) - Φ.get dv * ρ.get dv) = _ + cv * Φ.get dv
            ring
          | some _ => exact absurd h (by simp [sweepLeaf])
        | arr s =>
          cases sel with
          | none => exact absurd h (by simp [sweepLeaf])
          | some n =>
            simp only [sweepLeaf, Option.some.injEq] at h
            subst h
            by_cases hn : 0 ≤ n ∧ n.toNat < s.numel
            · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = true := by simp [hn]
              rw [hd, Bool.cond_true]
              have hc : ct.eval c ρ = cv := hct ρ (Env.Lemmas.agreeOff_refl msk ρ)
              have hn' : n = ((n.toNat : Nat) : Int) := (Int.toNat_of_nonneg hn.1).symm
              refine ⟨Env.Lemmas.agreeOff_set dv hm _ ρ, ?_⟩
              show Env.pairM msk Φ (ρ.set dv (vset (ρ.get dv) n (vcomp (ρ.get dv) n + ct.eval c ρ))) = _
              rw [Env.Lemmas.pairM_set msk dv _ Φ ρ hm, hc]
              show _ + (∑ k, (Φ.get dv).getFlat k * (vset (ρ.get dv) n (vcomp (ρ.get dv) n + cv)).getFlat k
                - ∑ k, (Φ.get dv).getFlat k * (ρ.get dv).getFlat k) = _ + cv * vcomp (Φ.get dv) n
              rw [hn', NumLean.KernelLang.Lemmas.sum_vset_add]
              ring
            · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = false := by
                rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
                exact not_and_or.mp hn
              rw [hd, Bool.cond_false]
              refine ⟨Env.Lemmas.agreeOff_refl msk ρ, ?_⟩
              show _ = _ + cv * vcomp (Φ.get dv) n
              unfold vcomp
              rw [dite_eq_right hn, mul_zero, add_zero]
              rfl
        | _ => cases sel <;> exact absurd h (by simp [sweepLeaf])
  | runa op a iha =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | some n =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | none =>
      simp only [Expr.sweepG] at h
      cases hact : a.active σ m with
      | false =>
        rw [hact] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        exact inact _ none (by simp only [Expr.active, hact]) ρ cv
      | true =>
        rw [hact, Bool.cond_true] at h
        obtain ⟨hA, hid⟩ := iha none _ st h ρ (op.tanVal ((a.prim σ m).eval c Φ) cv) hρ fun ρ₁ h₁ => by
          rw [RUn.eval_tan, eval_prim_congr σ m c (prims ρ ρ₁ hρ h₁), hct ρ₁ h₁]
        refine ⟨hA, hid.trans ?_⟩
        simp only [Expr.tan, hact, RUn.eval_tan]
        show _ + _ * (a.tan σ m).eval c Φ = _ + cv * op.tanVal _ ((a.tan σ m).eval c Φ)
        rw [RUn.Lemmas.tanVal_mul]
  | rbin op a b iha ihb =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | some n =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | none =>
      simp only [Expr.sweepG] at h
      cases hact : (a.active σ m || b.active σ m) with
      | false =>
        rw [hact] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        exact inact _ none (by simp only [Expr.active, hact]) ρ cv
      | true =>
        rw [hact, Bool.cond_true] at h
        cases ha : a.sweepG σ m msk none (op.cotL (a.prim σ m) (b.prim σ m) ct) with
        | none => rw [ha] at h; exact absurd h (by simp)
        | some sa =>
          cases hb : b.sweepG σ m msk none (op.cotR (a.prim σ m) (b.prim σ m) ct) with
          | none => rw [ha, hb] at h; exact absurd h (by simp)
          | some sb =>
            rw [ha, hb] at h
            obtain rfl : Stmt.seq sa sb = st := Option.some.inj h
            have hab : ∀ ρ₁ : Env R Γ', (∀ {τ : Ty} (v : Var Γ τ), ρ₁.get (m.prim v) = Φ.get (m.prim v)) →
                (a.prim σ m).eval c ρ₁ = (a.prim σ m).eval c Φ ∧ (b.prim σ m).eval c ρ₁ = (b.prim σ m).eval c Φ :=
              fun ρ₁ h₁ => ⟨eval_prim_congr σ m c h₁ a, eval_prim_congr σ m c h₁ b⟩
            obtain ⟨hA1, hid1⟩ := iha none _ sa ha ρ
              (op.cotLVal ((a.prim σ m).eval c Φ) ((b.prim σ m).eval c Φ) cv) hρ fun ρ₁ h₁ => by
                rw [RBin.Lemmas.eval_cotL, (hab ρ₁ (prims ρ ρ₁ hρ h₁)).1, (hab ρ₁ (prims ρ ρ₁ hρ h₁)).2, hct ρ₁ h₁]
            have hρ1 : ∀ {τ : Ty} (v : Var Γ τ), (sa.eval c ρ).get (m.prim v) = Φ.get (m.prim v) :=
              fun v => prims ρ _ hρ hA1 v
            obtain ⟨hA2, hid2⟩ := ihb none _ sb hb (sa.eval c ρ)
              (op.cotRVal ((a.prim σ m).eval c Φ) ((b.prim σ m).eval c Φ) cv) hρ1 fun ρ₁ h₁ => by
                have h₁' := Env.Lemmas.agreeOff_trans hA1 h₁
                rw [RBin.Lemmas.eval_cotR, (hab ρ₁ (prims ρ ρ₁ hρ h₁')).1, (hab ρ₁ (prims ρ ρ₁ hρ h₁')).2,
                  hct ρ₁ h₁']
            refine ⟨Env.Lemmas.agreeOff_trans hA1 hA2, ?_⟩
            show Env.pairM msk Φ (sb.eval c (sa.eval c ρ)) = _
            rw [hid2, hid1]
            simp only [Expr.tan, hact, RBin.eval_tan]
            show _ + _ * (a.tan σ m).eval c Φ + _ * (b.tan σ m).eval c Φ
              = _ + cv * op.tanVal _ _ ((a.tan σ m).eval c Φ) ((b.tan σ m).eval c Φ)
            rw [add_assoc, RBin.Lemmas.cotVal_mul]
  | select k a b _ iha ihb =>
    intro sel ct st h ρ cv hρ hct
    simp only [Expr.sweepG] at h
    cases hact : (a.active σ m || b.active σ m) with
    | false =>
      rw [hact] at h
      obtain rfl : Stmt.skip = st := Option.some.inj h
      exact inact _ sel (by simp only [Expr.active, hact]) ρ cv
    | true =>
      rw [hact, Bool.cond_true] at h
      cases ha : a.sweepG σ m msk sel ct with
      | none => rw [ha] at h; exact absurd h (by simp)
      | some sa =>
        cases hb : b.sweepG σ m msk sel ct with
        | none => rw [ha, hb] at h; exact absurd h (by simp)
        | some sb =>
          rw [ha, hb] at h
          obtain rfl : Stmt.ite (k.prim σ m) sa sb = st := Option.some.inj h
          have hk : (k.prim σ m).eval c ρ = (k.prim σ m).eval c Φ := eval_prim_congr σ m c hρ k
          show Env.AgreeOff msk ρ (bif (k.prim σ m).eval c ρ then sa.eval c ρ else sb.eval c ρ) ∧
            Env.pairM msk Φ (bif (k.prim σ m).eval c ρ then sa.eval c ρ else sb.eval c ρ) = _
          simp only [Expr.tan, Expr.eval]
          rw [hk, Ty.Lemmas.selPart_cond]
          cases (k.prim σ m).eval c Φ with
          | true => exact iha sel ct sa ha ρ cv hρ hct
          | false => exact ihb sel ct sb hb ρ cv hρ hct
  | @comp r s a k iha _ =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | some n =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | none =>
      simp only [Expr.sweepG] at h
      cases hact : a.active σ m with
      | false =>
        rw [hact] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        exact inact _ none (by simp only [Expr.active, hact]) ρ cv
      | true =>
        rw [hact, Bool.cond_true] at h
        cases hl : k.asLit? with
        | none => rw [hl] at h; exact absurd h (by simp)
        | some n =>
          rw [hl] at h
          obtain rfl := Expr.Lemmas.eq_of_asLit? hl
          refine (iha (some n) ct st h ρ cv hρ hct).imp id fun hid => hid.trans ?_
          rfl
  | @vofFn r s g ih =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | none =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | some n =>
      simp only [Expr.sweepG] at h
      by_cases hn : 0 ≤ n ∧ n.toNat < s.numel
      · rw [dite_eq_left hn] at h
        refine (ih ⟨n.toNat, hn.2⟩ none ct st h ρ cv hρ hct).imp id fun hid => hid.trans ?_
        show _ = _ + cv * vcomp (SmallTensor.ofFlat fun j => ((g j).tan σ m).eval c Φ) n
        unfold vcomp
        rw [dite_eq_left hn, SmallTensor.Lemmas.getFlat_ofFlat]
        rfl
      · rw [dite_eq_right hn] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        refine ⟨Env.Lemmas.agreeOff_refl msk ρ, ?_⟩
        show _ = _ + cv * vcomp _ n
        unfold vcomp
        rw [dite_eq_right hn, mul_zero, add_zero]
        rfl
  | @vconst r s a iha =>
    intro sel ct st h ρ cv hρ hct
    cases sel with
    | none =>
      simp only [Expr.sweepG] at h
      obtain ⟨hact, rfl⟩ := other h
      exact inact _ _ hact ρ cv
    | some n =>
      simp only [Expr.sweepG] at h
      by_cases hn : 0 ≤ n ∧ n.toNat < s.numel
      · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = true := by simp [hn]
        rw [hd, Bool.cond_true] at h
        refine (iha none ct st h ρ cv hρ hct).imp id fun hid => hid.trans ?_
        show _ = _ + cv * vcomp (SmallTensor.const ((a.tan σ m).eval c Φ)) n
        unfold vcomp
        rw [dite_eq_left hn, NumLean.KernelLang.Lemmas.getFlat_const]
        rfl
      · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          exact not_and_or.mp hn
        rw [hd, Bool.cond_false] at h
        obtain rfl : Stmt.skip = st := Option.some.inj h
        refine ⟨Env.Lemmas.agreeOff_refl msk ρ, ?_⟩
        show _ = _ + cv * vcomp _ n
        unfold vcomp
        rw [dite_eq_right hn, mul_zero, add_zero]
        rfl
  | _ =>
    intro sel ct st h ρ cv hρ hct
    simp only [Expr.sweepG] at h
    obtain ⟨hact, rfl⟩ := other h
    exact inact _ _ hact ρ cv

end Expr.Lemmas

namespace Env.Lemmas

/-- The pairing under a binder. -/
theorem pairM_cons {Γ : List Ty} (msk : Mask Γ) (b : Bool) (τ : Ty) (x y : τ.denote R) (Φ ρ : Env R Γ) :
    Env.pairM (Mask.cons msk b τ) ((x, Φ) : Env R (τ :: Γ)) ((y, ρ) : Env R (τ :: Γ))
      = (bif b then Ty.dotVal τ x y else 0) + Env.pairM msk Φ ρ :=
  rfl

/-- The pairing under two binders. -/
theorem pairM_cons2 {Γ : List Ty} (msk : Mask Γ) (b₁ b₂ : Bool) (τ : Ty) (x y a b : τ.denote R) (Φ ρ : Env R Γ) :
    Env.pairM (Mask.cons (Mask.cons msk b₁ τ) b₂ τ) ((x, y, Φ) : Env R (τ :: τ :: Γ))
        ((a, b, ρ) : Env R (τ :: τ :: Γ))
      = (bif b₂ then Ty.dotVal τ x a else 0) + ((bif b₁ then Ty.dotVal τ y b else 0) + Env.pairM msk Φ ρ) :=
  rfl

end Env.Lemmas

namespace Expr.Lemmas

/-- **The sweeps of the components of a small array**: the pairing grows by the components of the cotangent
local `ctv` times the components of the tangent, summed. -/
theorem sweepComps_spec (σ : SMap S S') (m : VMap Γ Γ') (msk : Mask Γ') (c : Ctx R S')
    (hmp : ∀ {τ : Ty} (v : Var Γ τ), msk (m.prim v) = false) (Φ : Env R Γ') {r : Rank} {s : Shape r}
    (e : Expr S Γ (.arr s)) (ctv : Var Γ' (.arr s)) (hct : msk ctv = false) :
    ∀ (n : Nat) (st : Stmt S' Γ'), e.sweepComps σ m msk ctv n = some st →
      ∀ ρ : Env R Γ', (∀ {τ : Ty} (v : Var Γ τ), ρ.get (m.prim v) = Φ.get (m.prim v)) →
        Env.AgreeOff msk ρ (st.eval c ρ) ∧
          Env.pairM msk Φ (st.eval c ρ) = Env.pairM msk Φ ρ
            + ∑ q ∈ Finset.range n, vcomp (ρ.get ctv) (q : Int) * vcomp ((e.tan σ m).eval c Φ) (q : Int) := by
  intro n
  induction n with
  | zero =>
    intro st h ρ _
    obtain rfl : Stmt.skip = st := Option.some.inj h
    exact ⟨Env.Lemmas.agreeOff_refl msk ρ, by rw [Finset.sum_range_zero, add_zero]; rfl⟩
  | succ n ih =>
    intro st h ρ hρ
    simp only [Expr.sweepComps] at h
    cases ha : e.sweepComps σ m msk ctv n with
    | none => rw [ha] at h; exact absurd h (by simp)
    | some a =>
      cases hb : e.sweepG σ m msk (some (n : Int)) (.comp (.var ctv) (.litInt (n : Int))) with
      | none => rw [ha, hb] at h; exact absurd h (by simp)
      | some b =>
        rw [ha, hb] at h
        obtain rfl : Stmt.seq a b = st := Option.some.inj h
        obtain ⟨hA1, hid1⟩ := ih a ha ρ hρ
        have hρ1 : ∀ {τ : Ty} (v : Var Γ τ), (a.eval c ρ).get (m.prim v) = Φ.get (m.prim v) :=
          fun v => (hA1 _ _ (hmp v)).trans (hρ v)
        obtain ⟨hA2, hid2⟩ := sweepG_spec σ m msk c hmp Φ e (some (n : Int)) _ b hb (a.eval c ρ)
          (vcomp (ρ.get ctv) (n : Int)) hρ1 fun ρ₁ h₁ => by
            show vcomp (ρ₁.get ctv) _ = _
            rw [h₁ _ ctv hct, hA1 _ ctv hct]
            rfl
        refine ⟨Env.Lemmas.agreeOff_trans hA1 hA2, ?_⟩
        show Env.pairM msk Φ (b.eval c (a.eval c ρ)) = _
        rw [hid2, hid1, Finset.sum_range_succ, add_assoc]
        rfl

/-- **The sweep of the value of a `let`**: the pairing grows by the pairing of the cotangent local `ctv` with the
tangent of the value. -/
theorem sweepVal_spec (σ : SMap S S') (m : VMap Γ Γ') (msk : Mask Γ') (c : Ctx R S')
    (hmp : ∀ {τ : Ty} (v : Var Γ τ), msk (m.prim v) = false) (Φ : Env R Γ') (τ : Ty) (e : Expr S Γ τ)
    (ctv : Var Γ' τ) (hct : msk ctv = false) (st : Stmt S' Γ') (h : e.sweepVal σ m msk τ ctv = some st)
    (ρ : Env R Γ') (hρ : ∀ {τ : Ty} (v : Var Γ τ), ρ.get (m.prim v) = Φ.get (m.prim v)) :
    Env.AgreeOff msk ρ (st.eval c ρ) ∧
      Env.pairM msk Φ (st.eval c ρ) = Env.pairM msk Φ ρ + Ty.dotVal τ (ρ.get ctv) ((e.tan σ m).eval c Φ) := by
  cases τ with
  | real =>
    refine (sweepG_spec σ m msk c hmp Φ e none (.var ctv) st h ρ (ρ.get ctv) hρ fun ρ₁ h₁ =>
      h₁ _ ctv hct).imp id fun hid => hid.trans ?_
    rfl
  | arr s =>
    refine (sweepComps_spec σ m msk c hmp Φ e ctv hct s.numel st h ρ hρ).imp id fun hid => hid.trans ?_
    rw [Ty.Lemmas.dotVal_arr_sum]
  | _ => exact absurd h (by simp [Expr.sweepVal])

end Expr.Lemmas

namespace Body.Lemmas

variable {S0 S0' : Sig} {Δ : List Ty}

/-- **The identity of the transpose of a straight-line body.** For the transpose `st` of a body whose statement
is `b.toAssign σs dst`, an environment `Φ` of its forward derivative and an environment `ρ` of the transpose with
the same values: the transpose changes only cotangents (the mask `msk`), and the pairing of the tangents in `Φ`
with the cotangents grows by the pairing of the cotangent of the result (the local `dd` of `ρ`, the place of the
tangent of `dst`) with the tangent of the result that the forward derivative computes from `Φ`. Pure algebra:
no smoothness, no condition on `acts` (a `let` without a tangent is constant for the forward derivative, and the
transpose sends it nothing). -/
theorem revB_spec (σs : Subst S S0 Δ) {τo : Ty} (dst : Var Δ τo) (smap : SMap S0 S0')
    (acts : Nat → Bool) (c : Ctx R S0') :
    ∀ {Γ Γ' : List Ty} (b : Body S Γ τo) (m : VMap (Γ ++ Δ) Γ') (msk : Mask Γ') (dd : Var Γ' τo)
      (st : Stmt S0' Γ'), b.revB σs dst smap acts m msk dd = some st →
      (∀ {τ : Ty} (v : Var (Γ ++ Δ) τ), msk (m.prim v) = false) →
      m.tan (Var.inr Γ dst) = some dd → msk dd = false → (m.prim (Var.inr Γ dst)).idx ≠ dd.idx →
      ∀ Φ ρ : Env R Γ', (∀ {τ : Ty} (v : Var (Γ ++ Δ) τ), ρ.get (m.prim v) = Φ.get (m.prim v)) →
        Env.AgreeOff msk ρ (st.eval c ρ) ∧
          Env.pairM msk Φ (st.eval c ρ) = Env.pairM msk Φ ρ
            + Ty.dotVal τo (ρ.get dd) ((((b.toAssign σs dst).fwd smap acts m).eval c Φ).get dd)
  | Γ, Γ', .ret e, m, msk, dd, st, h, hmp, hdd, hmd, hpd, Φ, ρ, hρ => by
    have hfwd : ((((Body.ret e : Body S Γ τo).toAssign σs dst).fwd smap acts m).eval c Φ).get dd
        = ((e.subst σs).tan smap m).eval c Φ := by
      simp only [Body.toAssign, Stmt.fwd, hdd, Stmt.eval]
      rw [Env.Lemmas.get_set_ne _ _ _ _ hpd, Env.Lemmas.get_set_self]
    rw [hfwd]
    exact Expr.Lemmas.sweepVal_spec smap m msk c hmp Φ τo (e.subst σs) dd hmd st
      (by simpa only [Body.revB] using h) ρ hρ
  | Γ, Γ', .letMut (σ := τ) e rest, m, msk, dd, st, h, hmp, hdd, hmd, hpd, Φ, ρ, hρ => by
    -- the value of the `let`, in both programs
    have hpv : ∀ (z : τ.denote R), ((e.subst σs).prim smap (m.weaken τ)).eval c ((z, ρ) : Env R (τ :: Γ'))
        = ((e.subst σs).prim smap m).eval c Φ := fun z =>
      (Expr.Lemmas.eval_prim_weaken smap m τ c _ _).trans (Expr.Lemmas.eval_prim_congr smap m c hρ _)
    have hpΦ : ∀ (z : τ.denote R), ((e.subst σs).prim smap (m.weaken τ)).eval c ((z, Φ) : Env R (τ :: Γ'))
        = ((e.subst σs).prim smap m).eval c Φ := fun z => Expr.Lemmas.eval_prim_weaken smap m τ c _ _
    simp only [Body.revB] at h
    cases hb : (τ.isDiff && acts (Γ ++ Δ).length) with
    | true =>
      simp only [hb] at h
      cases hcf : (e.subst σs).callFree with
      | false => simp only [hcf, Bool.cond_false, reduceCtorEq] at h
      | true =>
        simp only [hcf, Bool.cond_true] at h
        cases hr : rest.revB σs dst smap acts (m.dual τ) (Mask.cons (Mask.cons msk true τ) false τ)
            (.there (.there dd)) with
        | none => simp only [hr, reduceCtorEq] at h
        | some r =>
          cases hs : (e.subst σs).sweepVal smap (m.skip2 τ) (Mask.cons (Mask.cons msk false τ) false τ) τ
              (.there .here) with
          | none => simp only [hr, hs, reduceCtorEq] at h
          | some sw =>
            simp only [hr, hs, Option.some.injEq] at h
            subst h
            -- the environments after the two `let`s
            let tΦ := ((e.subst σs).tan smap m).eval c Φ
            let pΦ := ((e.subst σs).prim smap (m.weaken τ)).eval c ((tΦ, Φ) : Env R (τ :: Γ'))
            let zv := (Expr.zeroOr τ ((e.subst σs).prim smap m)).eval c ρ
            let pv := ((e.subst σs).prim smap (m.weaken τ)).eval c ((zv, ρ) : Env R (τ :: Γ'))
            have hf : ((((Body.letMut e rest : Body S Γ τo).toAssign σs dst).fwd smap acts m).eval c Φ).get dd
                = ((((rest.toAssign σs dst).fwd smap acts (m.dual τ)).eval c
                    ((pΦ, tΦ, Φ) : Env R (τ :: τ :: Γ'))).get (.there (.there dd))) := by
              simp only [Body.toAssign, Stmt.fwd, hb, Stmt.eval]
              rfl
            obtain ⟨hA2, hid2⟩ := revB_spec σs dst smap acts c rest (m.dual τ)
              (Mask.cons (Mask.cons msk true τ) false τ) (.there (.there dd)) r hr
              (fun v => by
                cases v with
                | here => rfl
                | there v => exact hmp v)
              (by show (m.tan (Var.inr Γ dst)).map _ = _; rw [hdd]; rfl) hmd
              (by show (m.prim (Var.inr Γ dst)).idx + 1 + 1 ≠ dd.idx + 1 + 1; omega)
              ((pΦ, tΦ, Φ) : Env R (τ :: τ :: Γ')) ((pv, zv, ρ) : Env R (τ :: τ :: Γ'))
              (fun v => by
                cases v with
                | here => exact (hpv zv).trans (hpΦ tΦ).symm
                | there v => exact hρ v)
            generalize hρ2 : r.eval c ((pv, zv, ρ) : Env R (τ :: τ :: Γ')) = ρ2 at hA2 hid2
            obtain ⟨a2, c2, ρ2'⟩ := ρ2
            obtain ⟨hA3, hid3⟩ := Expr.Lemmas.sweepVal_spec smap (m.skip2 τ)
              (Mask.cons (Mask.cons msk false τ) false τ) c (fun v => hmp v)
              ((pΦ, tΦ, Φ) : Env R (τ :: τ :: Γ')) τ (e.subst σs) (.there .here) rfl sw hs
              ((a2, c2, ρ2') : Env R (τ :: τ :: Γ'))
              (fun v => (hA2 _ (.there (.there (m.prim v))) (hmp v)).trans (hρ v))
            rw [Expr.Lemmas.eval_tan_skip2 smap m τ c _ _ hcf] at hid3
            generalize hρ3 : sw.eval c ((a2, c2, ρ2') : Env R (τ :: τ :: Γ')) = ρ3 at hA3 hid3
            obtain ⟨a3, c3, ρ3'⟩ := ρ3
            have hst : (Stmt.letMut (Expr.zeroOr τ ((e.subst σs).prim smap m))
                (.letMut ((e.subst σs).prim smap (m.weaken τ)) (.seq r sw))).eval c ρ = ρ3' := by
              show (sw.eval c (r.eval c ((pv, zv, ρ) : Env R (τ :: τ :: Γ')))).2.2 = ρ3'
              rw [hρ2, hρ3]
            rw [hst, hf]
            refine ⟨fun τ' v hv => ?_, ?_⟩
            · exact (hA3 _ (.there (.there v)) hv).trans (hA2 _ (.there (.there v)) hv)
            · change (0 : R) + (Ty.dotVal τ tΦ c2 + Env.pairM msk Φ ρ2')
                = (0 + (Ty.dotVal τ tΦ zv + Env.pairM msk Φ ρ)) + _ at hid2
              change (0 : R) + (0 + Env.pairM msk Φ ρ3') = (0 + (0 + Env.pairM msk Φ ρ2')) + Ty.dotVal τ c2 tΦ
                at hid3
              rw [Ty.Lemmas.dotVal_zero_right _ _ (Expr.Lemmas.isZero_zeroOr c ρ _)] at hid2
              rw [Ty.Lemmas.dotVal_comm c2 tΦ] at hid3
              change Env.pairM msk Φ ρ3' = Env.pairM msk Φ ρ
                + Ty.dotVal τo (Env.get (.there (.there dd)) ((pv, zv, ρ) : Env R (τ :: τ :: Γ'))) _
              linear_combination hid3 + hid2
    | false =>
      simp only [hb] at h
      cases hr : rest.revB σs dst smap acts (m.keep τ) (Mask.cons msk false τ) (.there dd) with
      | none => simp only [hr, Option.map_none, reduceCtorEq] at h
      | some r =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        let pv := ((e.subst σs).prim smap m).eval c ρ
        let pΦ := ((e.subst σs).prim smap m).eval c Φ
        have hf : ((((Body.letMut e rest : Body S Γ τo).toAssign σs dst).fwd smap acts m).eval c Φ).get dd
            = ((((rest.toAssign σs dst).fwd smap acts (m.keep τ)).eval c
                ((pΦ, Φ) : Env R (τ :: Γ'))).get (.there dd)) := by
          simp only [Body.toAssign, Stmt.fwd, hb, Stmt.eval]
          rfl
        obtain ⟨hA2, hid2⟩ := revB_spec σs dst smap acts c rest (m.keep τ) (Mask.cons msk false τ) (.there dd) r hr
          (fun v => by
            cases v with
            | here => rfl
            | there v => exact hmp v)
          (by show (m.tan (Var.inr Γ dst)).map _ = _; rw [hdd]; rfl) hmd
          (by show (m.prim (Var.inr Γ dst)).idx + 1 ≠ dd.idx + 1; omega)
          ((pΦ, Φ) : Env R (τ :: Γ')) ((pv, ρ) : Env R (τ :: Γ'))
          (fun v => by
            cases v with
            | here => exact Expr.Lemmas.eval_prim_congr smap m c hρ _
            | there v => exact hρ v)
        generalize hρ2 : r.eval c ((pv, ρ) : Env R (τ :: Γ')) = ρ2 at hA2 hid2
        obtain ⟨a2, ρ2'⟩ := ρ2
        have hst : (Stmt.letMut ((e.subst σs).prim smap m) r).eval c ρ = ρ2' := by
          show (r.eval c ((pv, ρ) : Env R (τ :: Γ'))).2 = ρ2'
          rw [hρ2]
        rw [hst, hf]
        refine ⟨fun τ' v hv => hA2 _ (.there v) hv, ?_⟩
        change (0 : R) + Env.pairM msk Φ ρ2' = (0 + Env.pairM msk Φ ρ) + _ at hid2
        rw [zero_add, zero_add] at hid2
        exact hid2
  | _, _, .seq _ _, _, _, _, _, h, _, _, _, _, _, _, _ => absurd h (by simp [Body.revB])

end Body.Lemmas

end Lawful

end NumLean.KernelLang
