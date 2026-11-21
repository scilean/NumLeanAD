import NumLeanADKernel.Rev.PatternRev

/-!
# Launch A by one reverse sweep of the local function

Launch A of a `PatternKernel` `K` (`K.slotCot`, `Rev/Pattern.lean`) computes the cotangents of the slots of an
item by `K.slots` runs of the forward derivative of the local function, one per slot. Here the same cotangents
are computed by **one reverse sweep** of the expression tree of the local function.

**The local functions that are covered.** *Straight-line bodies*: `K.fn` is a chain of `Body.letMut` that ends
in `Body.ret` (no `Body.seq`: no loops, no branches, no assignments), and the returned expression, after the
lets are inlined, is `Expr.vofFn f` (what `Body.vec1` and the notation `vec(…)` produce). Every output `f q` is
swept; in it, **at an active position** (`Expr.active`, the test of `Expr.tan`) the grammar is

* a component `comp (param u) (litInt k)` of a slot array (the active leaves);
* `runa op a` (`neg`, `abs`, `sqrt`, `exp`, `log`, `sin`, `cos`), `rbin op a b` (`add`, `sub`, `mul`, `div`,
  `min`, `max`), `select c a b`.

Any expression is accepted at a position that is not active (it contributes nothing, as in `Expr.tan`); another
constructor at an active position (a vector operation, `dot`, `call`, a component of something else) makes the
transformation return `none`.

**The steps.**

* `Body.inline?`: the lets are inlined (`Expr.inst`): one expression in the empty context
  (`Body.Lemmas.eval_inline`). The expression of a let is copied to every use, so the tree may be much larger
  than the body. `K.withFn e` is the kernel with the local function `ret e`; it has the local function of `K`
  (`Lemmas.localVal_withFn`);
* `PatternKernel.sweepE`: **the reverse sweep of an expression** `e` with the cotangent expression `ct`: the
  statement that adds the contribution of `e` to the accumulator (the cotangents of the slots, a local). At an
  active leaf `acc[off + k] := acc[off + k] + ct`; at an operation it recurses into the operands with the
  cotangent times the factor of `RUn.tan`, `RBin.tan`. **There is no tape**: the primal subexpressions are
  printed again in every cotangent that needs them, so the cost of the sweep is the size of the tree times its
  depth in the worst case, against `K.slots` forward runs of the tree for `K.slotCot`;
* `Lemmas.sweepE_spec`: **the identity**, pure algebra over a lawful scalar (no limit, no smoothness): the
  statement changes the accumulator `A` only, to an `A'` with
  `∑ s, dV s * A' s = ∑ s, dV s * A s + cv * (the value of the tangent expression of e in the direction dV)`
  for every direction `dV`, where `cv` is the value of `ct`;
* `PatternKernel.sweepBody?`, `PatternKernel.sweepK`, `PatternKernel.slotBufSweep`: the program of an item, the
  per-element kernel and its launch (the slot buffer, as `PatternKernel.slotBuf`);
* `Lemmas.sweepK_evalAt`: **the item returns, at the slot `s`, the derivatives of the outputs in the direction
  of the slot `s` times the cotangents of the outputs, summed** (the statement of `slotCot_evalAt`);
  `Lemmas.read_slotBufSweep`; `Lemmas.hasAdjoint_tanRun_sweep`: **reverse mode with launch A by the sweep**.

The hypotheses about the derivative (`closed`, `SmoothAt`) are those of the kernel with the inlined local
function, `K.withFn e`.
-/

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

attribute [local instance] nnfOfOps

/-! ### Inlining the lets -/

section Syntax

variable {S S' : Sig} {Γ Γ' : List Ty}

/-- The expressions of the locals for the body of `let x := e`: `x` is `e`, the others are themselves. -/
def Expr.letInst {σ : Ty} (e : Expr S Γ σ) : {τ : Ty} → Var (σ :: Γ) τ → Expr S Γ τ
  | _, .here => e
  | _, .there v => .var v

/-- **A straight-line body as one expression**: every `let` variable is replaced by its expression
(`Expr.inst`). `none` for a body with a statement (`Body.seq`). The expression of a let is copied to every use. -/
def Body.inline? : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Option (Expr S Γ τ)
  | _, _, .ret e => some e
  | _, _, .letMut e rest => rest.inline?.map fun r => r.inst e.letInst
  | _, _, .seq _ _ => none

/-- The parameter that an expression is, if it is one. -/
def Expr.asParam? : {τ : Ty} → Expr S Γ τ → Option (Var S.params τ)
  | _, .param v => some v
  | _, _ => none

/-- The integer literal that an expression is, if it is one. -/
def Expr.asLit? : Expr S Γ .int → Option Int
  | .litInt n => some n
  | _ => none

/-- The components of an expression `vofFn f`, by number (the literal zero beyond the last one); `none` for
another expression. -/
def Expr.comps? : {τ : Ty} → Expr S Γ τ → Option (Nat → Expr S Γ .real)
  | _, .vofFn (s := s) f => some fun n => if h : n < s.numel then f ⟨n, h⟩ else .litNat 0
  | _, _ => none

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

/-- **The position of a slice in the small array**: the first component of the variable `u` of `sliceE` is the
component `sliceOff sl ps off u` of the array. -/
def sliceOff {α : Type 2} (sl : α → Nat) :
    (ps : List α) → (off : Nat) → {τ : Ty} → Var (ps.map fun p => Ty.vec (sl p)) τ → Nat
  | _ :: _, off, _, .here => off
  | p :: ps, off, _, .there u => sliceOff sl ps (off + sl p) u

namespace Expr.Lemmas

/-- An expression that `asParam?` finds is that parameter. -/
theorem eq_of_asParam? {τ : Ty} {e : Expr S Γ τ} {v : Var S.params τ} (h : e.asParam? = some v) :
    e = .param v := by
  cases e <;> simp only [Expr.asParam?, Option.some.injEq, reduceCtorEq] at h
  rw [h]

/-- An expression that `asLit?` finds is that literal. -/
theorem eq_of_asLit? {e : Expr S Γ .int} {n : Int} (h : e.asLit? = some n) : e = .litInt n := by
  cases e <;> simp only [Expr.asLit?, Option.some.injEq, reduceCtorEq] at h
  rw [h]

/-- An expression with components is `vofFn` of them. -/
theorem eq_of_comps? {r : Rank} {s : Shape r} {e : Expr S Γ (.arr s)} {g : Nat → Expr S Γ .real}
    (h : e.comps? = some g) :
    ∃ f : Fin s.numel → Expr S Γ .real,
      e = .vofFn f ∧ g = fun n => if h : n < s.numel then f ⟨n, h⟩ else .litNat 0 := by
  cases e <;> simp only [Expr.comps?, Option.some.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h.symm⟩

/-- The slices of a renamed array. -/
theorem rename_sliceE {Δ Δ' : List Ty} {n : Nat} {α : Type 2} (sl : α → Nat) (v : Expr S Δ (.vec n))
    (r : {τ : Ty} → Var Δ τ → Var Δ' τ) :
    ∀ (ps : List α) (off : Nat) {τ : Ty} (u : Var (ps.map fun p => Ty.vec (sl p)) τ),
      (sliceE sl v ps off u).rename r = sliceE sl (v.rename r) ps off u
  | _ :: _, _, _, .here => rfl
  | _ :: ps, _, _, .there u => rename_sliceE sl v r ps _ u

end Expr.Lemmas

end Syntax

/-! ### The sweep of an expression -/

namespace PatternKernel

/-- The kernel with the local function `ret e`. -/
@[reducible] def withFn (K : PatternKernel) (e : Expr K.lsig [] (.vec K.outs)) : PatternKernel where
  params := K.params
  bufs := K.bufs
  pats := K.pats
  outs := K.outs
  fn := .ret e

/-- **The kernel with the inlined local function**, for a straight-line local function. -/
def inlined? (K : PatternKernel) : Option PatternKernel := K.fn.inline?.map K.withFn

/-- The locals of the sweep: the accumulator (the cotangents of the slots), the cotangents of the outputs, the
slot values. -/
@[reducible] def swCtx (K : PatternKernel) : List Ty := [.vec K.slots, .vec K.outs, .vec K.slots]

/-- **The expression of the local function is active**: the test of `Expr.tan`, on the expression among the
locals of the derivative statement. -/
def act (K : PatternKernel) (rules : List PrimRule) {τ : Ty} (e : Expr K.lsig [] τ) : Bool :=
  (e.subst K.localSubst).active (K.tanSMap rules) K.tanMap

/-- An expression of the local function among the locals of the sweep: its slot arrays are slices of the slot
values. -/
def primE (K : PatternKernel) (pre : List Ty) {τ : Ty} (e : Expr K.lsig [] τ) : Expr (K.sigP pre) K.swCtx τ :=
  e.subst (K.fnSubst pre (.there (.there .here)))

/-- The statement of an active leaf: `acc[p] := acc[p] + ct`. -/
def leafStmt (K : PatternKernel) (pre : List Ty) (p : Nat) (ct : Expr (K.sigP pre) K.swCtx .real) :
    Stmt (K.sigP pre) K.swCtx :=
  .setComp .here (.litInt (p : Int)) (.rbin .add (.comp (.var .here) (.litInt (p : Int))) ct)

/-- **The reverse sweep of an expression of the local function**: the statement that adds to the accumulator
the contribution of `e`, whose cotangent is the expression `ct`. `none` when an active position has a
constructor outside the grammar (the module docstring); nothing is emitted for an expression that is not
active. The primal subexpressions are printed again in the cotangents (`K.primE`): no tape. -/
def sweepE (K : PatternKernel) (rules : List PrimRule) (pre : List Ty) :
    {τ : Ty} → Expr K.lsig [] τ → Expr (K.sigP pre) K.swCtx .real → Option (Stmt (K.sigP pre) K.swCtx)
  | _, .runa op a, ct =>
    bif K.act rules (.runa op a) then sweepE K rules pre a (op.tan (K.primE pre a) ct) else some .skip
  | _, .rbin op a b, ct =>
    bif K.act rules (.rbin op a b) then
      match sweepE K rules pre a (op.cotL (K.primE pre a) (K.primE pre b) ct),
        sweepE K rules pre b (op.cotR (K.primE pre a) (K.primE pre b) ct) with
      | some sa, some sb => some (.seq sa sb)
      | _, _ => none
    else some .skip
  | _, .select c a b, ct =>
    bif K.act rules (.select c a b) then
      match sweepE K rules pre a (.select (K.primE pre c) ct (.litNat 0)),
        sweepE K rules pre b (.select (K.primE pre c) (.litNat 0) ct) with
      | some sa, some sb => some (.seq sa sb)
      | _, _ => none
    else some .skip
  | _, .comp (s := s) a k, ct =>
    bif K.act rules (.comp a k) then
      match a.asParam?, k.asLit? with
      | some v, some n =>
        match Var.split K.slotTys v with
        | .inl u =>
          some (bif decide (0 ≤ n) && decide (n.toNat < s.numel) then
            K.leafStmt pre (sliceOff AccessPattern.slots K.pats 0 u + n.toNat) ct else .skip)
        | .inr _ => none
      | _, _ => none
    else some .skip
  | _, e, _ => bif K.act rules e then none else some .skip

/-- **The sweeps of the outputs** `g 0, …, g (n - 1)`, in order: the cotangent of the output `q` is the
component `q` of the local of the cotangents of the outputs. -/
def sweepOuts (K : PatternKernel) (rules : List PrimRule) (pre : List Ty) (g : Nat → Expr K.lsig [] .real) :
    Nat → Option (Stmt (K.sigP pre) K.swCtx)
  | 0 => some .skip
  | n + 1 =>
    match sweepOuts K rules pre g n,
      K.sweepE rules pre (g n) (.comp (.var (.there .here)) (.litInt (n : Int))) with
    | some s, some t => some (.seq s t)
    | _, _ => none

/-- The program of an item of launch A with the sweep statement `st`: the item loads its slot values and the
cotangents `w[gid * outs + ·]` of its outputs, starts the accumulator at zero, runs the sweep and returns the
accumulator. Its buffers are those of `K.slotCot`: the cotangent `w`, the inputs, the buffers of the kernel. -/
def sweepBodyOf (K : PatternKernel) (st : Stmt (K.sigP (.real :: K.xTys)) K.swCtx) :
    Body (K.sigP (.real :: K.xTys)) [] (.vec K.slots) :=
  .letMut (K.slotE (.real :: K.xTys) .there) <|          -- the slot values
  .letMut (.loadv .here K.outs .gid) <|                  -- the cotangents of the outputs
  .letMut (.vconst (.litNat 0)) <|                       -- the accumulator: the cotangents of the slots
  .seq st <|
  .ret (.var .here)

/-- **The program of an item of launch A by one reverse sweep** of the local function: `none` when the local
function is not a straight-line body that returns `vofFn f`, or when an output has an active position outside
the grammar of `sweepE`. `rules` are the derivative rules of the forward derivative the sweep is compared with:
they are in the test of activity only (a call at an active position is refused). -/
def sweepBody? (K : PatternKernel) (rules : List PrimRule := []) :
    Option (Body (K.sigP (.real :: K.xTys)) [] (.vec K.slots)) :=
  match K.fn.inline? with
  | none => none
  | some e =>
    match e.comps? with
    | none => none
    | some g => (K.sweepOuts rules (.real :: K.xTys) g K.outs).map K.sweepBodyOf

/-- **Launch A by the sweep**, as a per-element kernel over `w :: xs ++ bufs`: the work item of the item `i`
returns the cotangents of its slots. -/
def sweepK (K : PatternKernel) (b : Body (K.sigP (.real :: K.xTys)) [] (.vec K.slots)) :
    ElemKernel (.vec K.slots) where
  sig := K.sigP (.real :: K.xTys)
  body := b

end PatternKernel

/-! ### The algebra -/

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

omit [ToReal R] [LawfulROps R] in
/-- A component of the tangent of a slice of the local `v` is a component of the tangent of `v`. -/
theorem Lemmas.tan_sliceE_getFlat {Δ Δ' : List Ty} {n : Nat} {α : Type 2} (sl : α → Nat) (σ : SMap S S')
    (m : VMap Δ Δ') (c : Ctx R S') (ρ : Env R Δ') (v : Var Δ (.vec n)) (dv : Var Δ' (.vec n))
    (hv : m.tan v = some dv) :
    ∀ (ps : List α) (off : Nat) {r : Rank} {s : Shape r} (u : Var (ps.map fun p => Ty.vec (sl p)) (.arr s))
      (j : Fin s.numel),
      SmallTensor.getFlat (((sliceE sl (.var v) ps off u).tan σ m).eval c ρ) j
        = vcomp (ρ.get dv) ((sliceOff sl ps off u + j.val : Nat) : Int)
  | _ :: _, _, _, _, .here, j => by
    simp only [sliceE, sliceOff, Expr.tan, hv, Expr.prim, Expr.eval, SmallTensor.Lemmas.getFlat_ofFlat]
  | _ :: ps, _, _, _, .there u, j => Lemmas.tan_sliceE_getFlat sl σ m c ρ v dv hv ps _ u j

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

end Lawful

/-! ### The identity of the sweep -/

namespace PatternKernel

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  (K : PatternKernel)

/-- **The value of the tangent expression** of an expression of the local function, among the locals `ρ` of the
derivative statement (the slot values and their tangent, the direction). -/
def tanV (rules : List PrimRule) (c : Ctx R K.base) (ρ : Env R K.tanCtx) {τ : Ty} (e : Expr K.lsig [] τ) :
    τ.denote R :=
  ((e.subst K.localSubst).tan (K.tanSMap rules) K.tanMap).eval c ρ

namespace Lemmas

omit [ToReal R] [LawfulROps R] in
/-- A straight-line body computes its inlined expression. -/
theorem _root_.NumLean.KernelLang.Body.Lemmas.eval_inline {S : Sig} (c : Ctx R S) :
    ∀ {Γ : List Ty} {τ : Ty} (b : Body S Γ τ) (e : Expr S Γ τ), b.inline? = some e →
      ∀ ρ : Env R Γ, e.eval c ρ = b.eval c ρ
  | _, _, .ret _, e, h, ρ => by
    simp only [Body.inline?, Option.some.injEq] at h
    rw [← h]
    rfl
  | _, _, .letMut x rest, e, h, ρ => by
    simp only [Body.inline?, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    refine (Expr.Lemmas.eval_inst (ρ := ((x.eval c ρ, ρ) : Env R (_ :: _))) (fun v => ?_) r).trans
      (Body.Lemmas.eval_inline c rest r hr _)
    cases v with
    | here => rfl
    | there v => rfl
  | _, _, .seq _ _, e, h, ρ => by simp only [Body.inline?, reduceCtorEq] at h

omit [ToReal R] [LawfulROps R] in
/-- **The kernel with the inlined local function has the local function of the kernel.** -/
theorem localVal_withFn {e : Expr K.lsig [] (.vec K.outs)} (he : K.fn.inline? = some e) (c : Ctx R K.base)
    (V : SmallTensor R h(K.slots)) : (K.withFn e).localVal c V = K.localVal c V :=
  Body.Lemmas.eval_inline (K.lctx c V) K.fn e he ()

omit [ROps R] [ToReal R] [LawfulROps R] [SmallTensorOps R Rt] in
/-- The kernel with the inlined local function, for a straight-line local function with the expression `e`. -/
theorem inlined?_eq {e : Expr K.lsig [] (.vec K.outs)} (he : K.fn.inline? = some e) :
    K.inlined? = some (K.withFn e) := by
  rw [inlined?, he]
  rfl

omit [ToReal R] [LawfulROps R] in
/-- The local function of the kernel with the inlined local function, as a function of the slot values. -/
theorem localFn_withFn {e : Expr K.lsig [] (.vec K.outs)} (he : K.fn.inline? = some e) (c : Ctx R K.base) :
    (K.withFn e).localFn c = K.localFn c :=
  funext fun p => funext fun o => congrArg (fun v : SmallTensor R h(K.outs) => v.getFlat o)
    (localVal_withFn K he c (SmallTensor.ofFlat p))

/-- The primal expression in the derivative statement has the value of the expression at the slot values. -/
theorem eval_prim_local (rules : List PrimRule) (c : Ctx R K.base) (k : Int) (d dd : SmallTensor R h(K.outs))
    (V dV o : SmallTensor R h(K.slots)) {τ : Ty} (e : Expr K.lsig [] τ) :
    ((e.subst K.localSubst).prim (K.tanSMap rules) K.tanMap).eval c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx)
      = e.eval (K.lctx c V) () := by
  have hc : CtxRel (0 : R) (0 : R) (K.tanSMap rules) (fun _ => c) c :=
    { params := ⟨fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl⟩
      bufs :=
        { size := fun _ => Eventually.of_forall fun _ => rfl
          dims := fun _ => Eventually.of_forall fun _ => rfl
          prim := fun _ _ _ => rfl
          tsize := fun _ _ h => nomatch h
          tan := fun _ _ _ => Eventually.of_forall fun _ => rfl }
      gid := fun _ => rfl
      odims := fun _ => rfl }
  have hρ : ∀ {τ : Ty} (v : Var K.srcCtx τ),
      Env.get (K.tanMap.prim v) ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx)
        = Env.get v ((k, d, V, o, ()) : Env R K.srcCtx) := by
    intro τ v
    rcases v with _ | v
    · rfl
    rcases v with _ | v
    · rfl
    rcases v with _ | v
    · rfl
    rcases v with _ | v
    · rfl
    · exact nomatch v
  exact (Expr.prim_eval hc hρ (e.subst K.localSubst)).trans
    (Expr.Lemmas.eval_subst (localSubst_agree K c k d V o) (Γ := []) () e)

omit [ToReal R] [LawfulROps R] in
/-- An expression of the local function among the locals of the sweep has its value at the slot values. -/
theorem eval_primE (pre : List Ty) (c : Ctx R K.base) (P : Bufs R pre) (A : SmallTensor R h(K.slots))
    (W : SmallTensor R h(K.outs)) (V : SmallTensor R h(K.slots)) {τ : Ty} (e : Expr K.lsig [] τ) :
    (K.primE pre e).eval (K.pctx c P) ((A, W, V, ()) : Env R K.swCtx) = e.eval (K.lctx c V) () :=
  Expr.Lemmas.eval_subst
    (fnSubst_agree K pre (.there (.there .here)) c P ((A, W, V, ()) : Env R K.swCtx)) (Γ := []) () e

/-- The tangent of a unary operation at an active operand. -/
theorem tanV_runa (rules : List PrimRule) (c : Ctx R K.base) (k : Int) (d dd : SmallTensor R h(K.outs))
    (V dV o : SmallTensor R h(K.slots)) (op : RUn) (a : Expr K.lsig [] .real)
    (hact : K.act rules (.runa op a) = true) :
    K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) (.runa op a)
      = op.tanVal (a.eval (K.lctx c V) ()) (K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) a) := by
  have h : (a.subst K.localSubst).active (K.tanSMap rules) K.tanMap = true := hact
  unfold tanV
  simp only [Expr.subst, Expr.tan, h]
  rw [RUn.eval_tan, eval_prim_local]

/-- The tangent of a binary operation with an active operand. -/
theorem tanV_rbin (rules : List PrimRule) (c : Ctx R K.base) (k : Int) (d dd : SmallTensor R h(K.outs))
    (V dV o : SmallTensor R h(K.slots)) (op : RBin) (a b : Expr K.lsig [] .real)
    (hact : K.act rules (.rbin op a b) = true) :
    K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) (.rbin op a b)
      = op.tanVal (a.eval (K.lctx c V) ()) (b.eval (K.lctx c V) ())
          (K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) a)
          (K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) b) := by
  have h : ((a.subst K.localSubst).active (K.tanSMap rules) K.tanMap
      || (b.subst K.localSubst).active (K.tanSMap rules) K.tanMap) = true := hact
  unfold tanV
  simp only [Expr.subst, Expr.tan, h]
  rw [RBin.eval_tan, eval_prim_local, eval_prim_local]

/-- The tangent of a selection. -/
theorem tanV_select (rules : List PrimRule) (c : Ctx R K.base) (k : Int) (d dd : SmallTensor R h(K.outs))
    (V dV o : SmallTensor R h(K.slots)) {τ : Ty} (c0 : Expr K.lsig [] .bool) (a b : Expr K.lsig [] τ) :
    K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) (.select c0 a b)
      = bif c0.eval (K.lctx c V) () then K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) a
        else K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) b := by
  unfold tanV
  simp only [Expr.subst, Expr.tan, Expr.eval]
  rw [eval_prim_local]

/-- **The tangent of a component of a slot array**: the component of the direction at the position of the
slot, zero out of bounds. -/
theorem tanV_leaf (rules : List PrimRule) (c : Ctx R K.base) (k : Int) (d dd : SmallTensor R h(K.outs))
    (V dV o : SmallTensor R h(K.slots)) {r : Rank} {s : Shape r} (v : Var (K.slotTys ++ K.params) (.arr s))
    (u : Var K.slotTys (.arr s)) (hu : Var.split K.slotTys v = .inl u) (n : Int) :
    K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) (.comp (.param v) (.litInt n))
      = if 0 ≤ n ∧ n.toNat < s.numel then
          vcomp dV ((sliceOff AccessPattern.slots K.pats 0 u + n.toNat : Nat) : Int)
        else 0 := by
  have e1 : K.localSubst.param v
      = sliceE AccessPattern.slots (.var (.there (.there .here))) K.pats 0 u := by
    simp only [localSubst, hu]
  unfold tanV
  simp only [Expr.subst, Expr.tan, Expr.prim, Expr.eval, e1, Expr.Lemmas.rename_sliceE]
  unfold vcomp
  by_cases h : 0 ≤ n ∧ n.toNat < s.numel
  · rw [dite_eq_left h, ite_eq_left h]
    exact NumLean.KernelLang.Lemmas.tan_sliceE_getFlat AccessPattern.slots (K.tanSMap rules) K.tanMap c
      ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) (.there (.there .here))
      (.there (.there (.there (.there .here)))) rfl K.pats 0 u ⟨n.toNat, h.2⟩
  · rw [dite_eq_right h, ite_eq_right h]

/-- **The identity of the reverse sweep.** For an expression `e` of the local function with the sweep `st`, a
cotangent expression `ct` whose value `cv` does not depend on the accumulator, and locals that hold the
accumulator `A`, the cotangents `W` of the outputs and the slot values `V`: the statement changes the
accumulator only, to `A'`, and for every direction `dV` the pairing of `dV` with `A'` is its pairing with `A`
plus `cv` times the value of the tangent expression of `e` in the direction `dV` (`K.tanV`; the other locals
`k`, `d`, `dd`, `o` of the derivative statement are free). Pure algebra: no smoothness. -/
theorem sweepE_spec (rules : List PrimRule) (pre : List Ty) (c : Ctx R K.base) (P : Bufs R pre)
    (W : SmallTensor R h(K.outs)) (V : SmallTensor R h(K.slots)) {τ : Ty} (e : Expr K.lsig [] τ) :
    ∀ (ct : Expr (K.sigP pre) K.swCtx .real) (st : Stmt (K.sigP pre) K.swCtx),
      K.sweepE rules pre e ct = some st →
      ∀ cv : R, (∀ A : SmallTensor R h(K.slots), ct.eval (K.pctx c P) ((A, W, V, ()) : Env R K.swCtx) = cv) →
      ∀ A : SmallTensor R h(K.slots), ∃ A' : SmallTensor R h(K.slots),
        st.eval (K.pctx c P) ((A, W, V, ()) : Env R K.swCtx) = ((A', W, V, ()) : Env R K.swCtx) ∧
        ∀ (k : Int) (d dd : SmallTensor R h(K.outs)) (dV o : SmallTensor R h(K.slots)),
          ∑ j, dV.getFlat j * A'.getFlat j
            = ∑ j, dV.getFlat j * A.getFlat j
              + cv * Ty.realPart τ (K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) e) := by
  -- an expression that is not active: nothing is emitted, and its tangent is zero
  have inact : ∀ {τ : Ty} (e : Expr K.lsig [] τ), K.act rules e = false →
      ∀ (cv : R) (A : SmallTensor R h(K.slots)), ∃ A' : SmallTensor R h(K.slots),
        (Stmt.skip : Stmt (K.sigP pre) K.swCtx).eval (K.pctx c P) ((A, W, V, ()) : Env R K.swCtx)
          = ((A', W, V, ()) : Env R K.swCtx) ∧
        ∀ (k : Int) (d dd : SmallTensor R h(K.outs)) (dV o : SmallTensor R h(K.slots)),
          ∑ j, dV.getFlat j * A'.getFlat j
            = ∑ j, dV.getFlat j * A.getFlat j
              + cv * Ty.realPart τ (K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) e) := by
    intro τ e h cv A
    refine ⟨A, rfl, fun k d dd dV o => ?_⟩
    have z : Ty.realPart τ (K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) e) = 0 :=
      Ty.Lemmas.realPart_of_isZero (Expr.Lemmas.tan_isZero_of_inactive (K.tanSMap rules) K.tanMap c _ _ h)
    rw [z, mul_zero, add_zero]
  have other : ∀ {b : Bool} {st : Stmt (K.sigP pre) K.swCtx},
      (bif b then none else some Stmt.skip) = some st → b = false ∧ st = .skip := by
    intro b st h
    cases b with
    | true => exact absurd h (by simp)
    | false => exact ⟨rfl, (Option.some.inj h).symm⟩
  induction e with
  | runa op a ih =>
    intro ct st h cv hct A
    simp only [sweepE] at h
    cases hact : K.act rules (.runa op a) with
    | false =>
      rw [hact] at h
      obtain rfl : Stmt.skip = st := Option.some.inj h
      exact inact _ hact cv A
    | true =>
      rw [hact] at h
      obtain ⟨A', hA', hid⟩ := ih _ st h (op.tanVal (a.eval (K.lctx c V) ()) cv)
        (fun A => by rw [RUn.eval_tan, eval_primE, hct]) A
      refine ⟨A', hA', fun k d dd dV o => ?_⟩
      rw [hid k d dd dV o, tanV_runa K rules c k d dd V dV o op a hact]
      exact congrArg _ (RUn.Lemmas.tanVal_mul op _ cv _)
  | rbin op a b iha ihb =>
    intro ct st h cv hct A
    simp only [sweepE] at h
    cases hact : K.act rules (.rbin op a b) with
    | false =>
      rw [hact] at h
      obtain rfl : Stmt.skip = st := Option.some.inj h
      exact inact _ hact cv A
    | true =>
      rw [hact] at h
      cases ha : K.sweepE rules pre a (op.cotL (K.primE pre a) (K.primE pre b) ct) with
      | none => rw [ha] at h; exact absurd h (by simp)
      | some sa =>
        cases hb : K.sweepE rules pre b (op.cotR (K.primE pre a) (K.primE pre b) ct) with
        | none => rw [ha, hb] at h; exact absurd h (by simp)
        | some sb =>
          rw [ha, hb] at h
          obtain rfl : Stmt.seq sa sb = st := Option.some.inj h
          obtain ⟨A1, hA1, hid1⟩ := iha _ sa ha
            (op.cotLVal (a.eval (K.lctx c V) ()) (b.eval (K.lctx c V) ()) cv)
            (fun A => by rw [RBin.Lemmas.eval_cotL, eval_primE, eval_primE, hct]) A
          obtain ⟨A2, hA2, hid2⟩ := ihb _ sb hb
            (op.cotRVal (a.eval (K.lctx c V) ()) (b.eval (K.lctx c V) ()) cv)
            (fun A => by rw [RBin.Lemmas.eval_cotR, eval_primE, eval_primE, hct]) A1
          refine ⟨A2, ?_, fun k d dd dV o => ?_⟩
          · show sb.eval _ (sa.eval _ _) = _
            rw [hA1, hA2]
          · rw [hid2 k d dd dV o, hid1 k d dd dV o, tanV_rbin K rules c k d dd V dV o op a b hact, add_assoc]
            exact congrArg _ (RBin.Lemmas.cotVal_mul op _ _ cv _ _)
  | select c0 a b _ iha ihb =>
    intro ct st h cv hct A
    simp only [sweepE] at h
    cases hact : K.act rules (.select c0 a b) with
    | false =>
      rw [hact] at h
      obtain rfl : Stmt.skip = st := Option.some.inj h
      exact inact _ hact cv A
    | true =>
      rw [hact] at h
      cases ha : K.sweepE rules pre a (.select (K.primE pre c0) ct (.litNat 0)) with
      | none => rw [ha] at h; exact absurd h (by simp)
      | some sa =>
        cases hb : K.sweepE rules pre b (.select (K.primE pre c0) (.litNat 0) ct) with
        | none => rw [ha, hb] at h; exact absurd h (by simp)
        | some sb =>
          rw [ha, hb] at h
          obtain rfl : Stmt.seq sa sb = st := Option.some.inj h
          obtain ⟨A1, hA1, hid1⟩ := iha _ sa ha (bif c0.eval (K.lctx c V) () then cv else 0)
            (fun A => by
              show (bif (K.primE pre c0).eval _ _ then ct.eval _ _ else litNatVal 0) = _
              rw [eval_primE, hct]
              rfl) A
          obtain ⟨A2, hA2, hid2⟩ := ihb _ sb hb (bif c0.eval (K.lctx c V) () then 0 else cv)
            (fun A => by
              show (bif (K.primE pre c0).eval _ _ then litNatVal 0 else ct.eval _ _) = _
              rw [eval_primE, hct]
              rfl) A1
          refine ⟨A2, ?_, fun k d dd dV o => ?_⟩
          · show sb.eval _ (sa.eval _ _) = _
            rw [hA1, hA2]
          · rw [hid2 k d dd dV o, hid1 k d dd dV o, tanV_select K rules c k d dd V dV o c0 a b,
              Ty.Lemmas.realPart_cond, add_assoc]
            cases c0.eval (K.lctx c V) () <;> simp only [Bool.cond_true, Bool.cond_false] <;> ring
  | @comp r s a k _ _ =>
    intro ct st h cv hct A
    simp only [sweepE] at h
    cases hact : K.act rules (.comp a k) with
    | false =>
      rw [hact] at h
      obtain rfl : Stmt.skip = st := Option.some.inj h
      exact inact _ hact cv A
    | true =>
      rw [hact] at h
      cases hp : a.asParam? with
      | none => rw [hp] at h; exact absurd h (by simp)
      | some v =>
        cases hl : k.asLit? with
        | none => rw [hp, hl] at h; exact absurd h (by simp)
        | some n =>
          rw [hp, hl] at h
          obtain rfl := Expr.Lemmas.eq_of_asParam? hp
          obtain rfl := Expr.Lemmas.eq_of_asLit? hl
          simp only [Bool.cond_true] at h
          split at h
          · rename_i u hu
            by_cases hn : 0 ≤ n ∧ n.toNat < s.numel
            · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = true := by simp [hn]
              rw [hd] at h
              obtain rfl : K.leafStmt pre (sliceOff AccessPattern.slots K.pats 0 u + n.toNat) ct = st :=
                Option.some.inj h
              refine ⟨vset A ((sliceOff AccessPattern.slots K.pats 0 u + n.toNat : Nat) : Int)
                (vcomp A ((sliceOff AccessPattern.slots K.pats 0 u + n.toNat : Nat) : Int) + cv), ?_,
                fun k d dd dV o => ?_⟩
              · show ((vset A _ (vcomp A _ + ct.eval _ _), W, V, ()) : Env R K.swCtx) = _
                rw [hct]
                rfl
              · rw [NumLean.KernelLang.Lemmas.sum_vset_add, tanV_leaf K rules c k d dd V dV o v u hu n,
                  ite_eq_left hn]
                rfl
            · have hd : (decide (0 ≤ n) && decide (n.toNat < s.numel)) = false := by
                rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
                exact not_and_or.mp hn
              rw [hd] at h
              obtain rfl : Stmt.skip = st := Option.some.inj h
              refine ⟨A, rfl, fun k d dd dV o => ?_⟩
              rw [tanV_leaf K rules c k d dd V dV o v u hu n, ite_eq_right hn]
              show _ = _ + cv * 0
              rw [mul_zero, add_zero]
          · exact absurd h (by simp)
  | _ =>
    intro ct st h cv hct A
    simp only [sweepE] at h
    obtain ⟨hact, rfl⟩ := other h
    exact inact _ hact cv A

/-- **The sweeps of the outputs**: the accumulator only changes, and its pairing with a direction `dV` grows
by the sum over the outputs of the cotangent of the output times the value of its tangent expression in the
direction `dV`. -/
theorem sweepOuts_spec (rules : List PrimRule) (pre : List Ty) (c : Ctx R K.base) (P : Bufs R pre)
    (W : SmallTensor R h(K.outs)) (V : SmallTensor R h(K.slots)) (g : Nat → Expr K.lsig [] .real) :
    ∀ (n : Nat) (st : Stmt (K.sigP pre) K.swCtx), K.sweepOuts rules pre g n = some st →
      ∀ A : SmallTensor R h(K.slots), ∃ A' : SmallTensor R h(K.slots),
        st.eval (K.pctx c P) ((A, W, V, ()) : Env R K.swCtx) = ((A', W, V, ()) : Env R K.swCtx) ∧
        ∀ (k : Int) (d dd : SmallTensor R h(K.outs)) (dV o : SmallTensor R h(K.slots)),
          ∑ j, dV.getFlat j * A'.getFlat j
            = ∑ j, dV.getFlat j * A.getFlat j
              + ∑ q ∈ Finset.range n,
                  vcomp W (q : Int) * K.tanV rules c ((k, d, dd, V, dV, o, ()) : Env R K.tanCtx) (g q) := by
  intro n
  induction n with
  | zero =>
    intro st h A
    obtain rfl : Stmt.skip = st := Option.some.inj h
    exact ⟨A, rfl, fun k d dd dV o => by rw [Finset.sum_range_zero, add_zero]⟩
  | succ n ih =>
    intro st h A
    simp only [sweepOuts] at h
    cases hs : K.sweepOuts rules pre g n with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s =>
      cases ht : K.sweepE rules pre (g n) (.comp (.var (.there .here)) (.litInt (n : Int))) with
      | none => rw [hs, ht] at h; exact absurd h (by simp)
      | some t =>
        rw [hs, ht] at h
        obtain rfl : Stmt.seq s t = st := Option.some.inj h
        obtain ⟨A1, hA1, hid1⟩ := ih s hs A
        obtain ⟨A2, hA2, hid2⟩ := sweepE_spec K rules pre c P W V (g n) _ t ht (vcomp W (n : Int))
          (fun _ => rfl) A1
        refine ⟨A2, ?_, fun k d dd dV o => ?_⟩
        · show t.eval _ (s.eval _ _) = _
          rw [hA1, hA2]
        · rw [hid2 k d dd dV o, hid1 k d dd dV o, Finset.sum_range_succ, add_assoc]
          rfl

omit [ToReal R] [LawfulROps R] in
/-- The choice of the active locals of a local function `ret e` is closed: it declares no local. -/
theorem closed_withFn (e : Expr K.lsig [] (.vec K.outs)) (rules : List PrimRule) (acts : Nat → Bool) :
    (K.withFn e).closed rules acts = true :=
  rfl

omit [ToReal R] [LawfulROps R] in
/-- The kernel with the local function `ret e` places a local function among the locals as the kernel does. -/
theorem localSubst_withFn (e : Expr K.lsig [] (.vec K.outs)) : (K.withFn e).localSubst = K.localSubst := by
  unfold localSubst
  congr 1
  · funext τ v
    rcases Var.Lemmas.split_spec K.slotTys v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp only [Var.Lemmas.split_inl_eq]
      rfl
    · simp only [Var.Lemmas.split_inr_eq]
      rfl
  · funext τ o
    exact nomatch o

omit [ToReal R] [LawfulROps R] in
/-- **The derivative statement of the local function `ret e`** leaves in the tangent of the result the value
of the tangent expression of `e`. -/
theorem eval_tanStmt_withFn (rules : List PrimRule) (acts : Nat → Bool) (e : Expr K.lsig [] (.vec K.outs))
    (c : Ctx R K.base) (ρ : Env R K.tanCtx) :
    (((K.withFn e).tanStmt rules acts).eval c ρ).2.2.1 = K.tanV rules c ρ e := by
  show ((e.subst (K.withFn e).localSubst).tan (K.tanSMap rules) K.tanMap).eval c ρ = _
  rw [localSubst_withFn]
  rfl

/-- **The tangent expression of an output of the inlined local function computes the derivative of the local
function**, at slot values at which the run of the inlined local function is smooth: its value in the
direction `dV` is the derivative `φ' q` of the output at `dV`. It is `tanStmt_correct` for the kernel with the
inlined local function, whose derivative statement is the assignment of this expression. -/
theorem tanV_eq_fderiv (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    {f : Fin (h(K.outs)).numel → Expr K.lsig [] .real} (he : K.fn.inline? = some (.vofFn f))
    (c : Ctx R K.base) (V : SmallTensor R h(K.slots)) (hs : (K.withFn (.vofFn f)).SmoothAt rules acts c V)
    (φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ q, HasFDerivAt (fun p => K.localFn c p q) (φ' q) (fun s => V.getFlat s))
    (dV : SmallTensor R h(K.slots)) (q : Fin (h(K.outs)).numel) :
    K.tanV rules c
        ((0, SmallTensor.const (litNatVal 0), SmallTensor.const (litNatVal 0), V, dV,
          SmallTensor.const (litNatVal 0), ()) : Env R K.tanCtx) (f q)
      = φ' q (fun s => dV.getFlat s) := by
  obtain ⟨g', hg', hd⟩ := (tanStmt_correct (K.withFn (.vofFn f)) rules acts hr
    (closed_withFn K (.vofFn f) rules acts) c 0 (SmallTensor.const (litNatVal 0))
    (SmallTensor.const (litNatVal 0)) (fun q => NumLean.KernelLang.Lemmas.getFlat_const _ q) V dV
    (SmallTensor.const (litNatVal 0)) hs).1 q
  rw [localFn_withFn K he c] at hg'
  rw [hg'.unique (hφ q)] at hd
  refine Eq.trans ?_ hd.symm
  exact (SmallTensor.Lemmas.getFlat_ofFlat (fun j : Fin (h(K.outs)).numel => K.tanV rules c
    ((0, SmallTensor.const (litNatVal 0), SmallTensor.const (litNatVal 0), V, dV,
      SmallTensor.const (litNatVal 0), ()) : Env R K.tanCtx) (f j)) q).symm.trans
    (congrArg (fun v : SmallTensor R h(K.outs) => v.getFlat q)
      (eval_tanStmt_withFn K rules acts (.vofFn f) c _).symm)

/-- **What an item of launch A by the sweep returns**: at the slot `k`, the sum over the outputs of the
derivative of the output at the slot values of the item, in the direction of the slot `k`, times the cotangent
of the output (the statement of `slotCot_evalAt`). `e` is the inlined local function, `b` the program of the
sweep; the run of the inlined local function is smooth at the slot values of the item; `φ'` is the derivative of
the local function of `K` there. -/
theorem sweepK_evalAt (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    {e : Expr K.lsig [] (.vec K.outs)} (he : K.fn.inline? = some e)
    {b : Body (K.sigP (.real :: K.xTys)) [] (.vec K.slots)} (hb : K.sweepBody? rules = some b)
    (params : Env R K.params) (w : BufView R .real) (X : Bufs R K.xTys) (B : Bufs R K.bufs) (i : Nat)
    (od : List Nat)
    (hs : (K.withFn e).SmoothAt rules acts (K.bctx params B i od) (K.slotVals (K.bctx params B i od) X))
    (φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ q, HasFDerivAt (fun p => K.localFn (K.bctx params B i od) p q) (φ' q)
      (fun s => (K.slotVals (K.bctx params B i od) X).getFlat s))
    (k : Fin (h(K.slots)).numel) :
    ((K.sweepK b).evalAt params (w, Bufs.append X B) i od).getFlat k
      = ∑ q : Fin (h(K.outs)).numel,
          φ' q (fun s => if s = k then 1 else 0) * w.read ((K.outs * i + q.val : Nat) : Int) := by
  unfold sweepBody? at hb
  rw [he] at hb
  dsimp only at hb
  cases hg : e.comps? with
  | none => rw [hg] at hb; exact absurd hb (by simp)
  | some g =>
    rw [hg] at hb
    obtain ⟨f, rfl, rfl⟩ := Expr.Lemmas.eq_of_comps? hg
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨st, hst, rfl⟩ := hb
    obtain ⟨W, hW⟩ : ∃ W : SmallTensor R h(K.outs), W = SmallTensor.ofFlat fun q : Fin (h(K.outs)).numel =>
      w.read ((K.outs : Int) * (i : Int) + (q.val : Int)) := ⟨_, rfl⟩
    obtain ⟨A', hA', hid⟩ := sweepOuts_spec K rules (.real :: K.xTys) (K.bctx params B i od)
      ((w, X) : Bufs R (.real :: K.xTys)) W (K.slotVals (K.bctx params B i od) X) _ K.outs st hst
      (SmallTensor.const (litNatVal 0))
    have h0 := eval_slotE K (.real :: K.xTys) .there (K.bctx params B i od) ((w, X) : Bufs R (.real :: K.xTys)) X
      (fun _ => rfl) (Δ := []) ()
    have hev : (K.sweepK (K.sweepBodyOf st)).evalAt params (w, Bufs.append X B) i od = A' := by
      show Env.get (.here : Var K.swCtx (.vec K.slots))
        (st.eval (K.pctx (K.bctx params B i od) ((w, X) : Bufs R (.real :: K.xTys)))
          ((SmallTensor.const (litNatVal 0),
            SmallTensor.ofFlat (fun q : Fin (h(K.outs)).numel =>
              w.read ((K.outs : Int) * (i : Int) + (q.val : Int))),
            (K.slotE (.real :: K.xTys) .there (Δ := [])).eval
              (K.pctx (K.bctx params B i od) ((w, X) : Bufs R (.real :: K.xTys))) (), ()) : Env R K.swCtx)) = A'
      rw [h0, ← hW, hA']
      rfl
    rw [hev]
    -- the direction of the slot `k`
    have key := hid 0 (SmallTensor.const (litNatVal 0)) (SmallTensor.const (litNatVal 0))
      (SmallTensor.ofFlat fun s => if s = k then 1 else 0) (SmallTensor.const (litNatVal 0))
    have hl : ∑ j, (SmallTensor.ofFlat (fun s => if s = k then (1 : R) else 0) : SmallTensor R h(K.slots)).getFlat j
        * A'.getFlat j = A'.getFlat k := by
      simp only [SmallTensor.Lemmas.getFlat_ofFlat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hz : ∑ j, (SmallTensor.ofFlat (fun s => if s = k then (1 : R) else 0) : SmallTensor R h(K.slots)).getFlat j
        * (SmallTensor.const (litNatVal 0) : SmallTensor R h(K.slots)).getFlat j = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [NumLean.KernelLang.Lemmas.getFlat_const, show (litNatVal 0 : R) = 0 from rfl, mul_zero]
    rw [hl, hz, zero_add] at key
    rw [key]
    refine (Finset.sum_range (n := (h(K.outs)).numel) _).trans (Finset.sum_congr rfl fun q _ => ?_)
    have hg : (if h : q.val < (h(K.outs)).numel then f ⟨q.val, h⟩ else Expr.litNat 0) = f q := dite_eq_left q.isLt
    have hd : (fun s => (SmallTensor.ofFlat (fun s => if s = k then (1 : R) else 0) :
        SmallTensor R h(K.slots)).getFlat s) = fun s => if s = k then 1 else 0 :=
      funext fun s => SmallTensor.Lemmas.getFlat_ofFlat _ s
    simp only [hg]
    rw [tanV_eq_fderiv K rules acts hr he _ _ hs φ' hφ, hd, NumLean.KernelLang.Lemmas.vcomp_natCast _ _ q.isLt,
      hW, SmallTensor.Lemmas.getFlat_ofFlat, mul_comm]
    push_cast
    rfl

end Lemmas

end PatternKernel

/-! ### The launch and reverse mode -/

namespace PatternKernel

section Launch

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] (K : PatternKernel)

/-- **Launch A by the sweep**: the slot buffer of the cotangent `w` of the outputs, at the inputs `xs`, by one
launch of the program `b` of the sweep (`K.sweepBody?`). As for `PatternKernel.slotBuf`, the cotangent of the
slot `k` of the item at the row-major position `i` is its entry `i * K.slots + k`. -/
def slotBufSweep (b : Body (K.sigP (.real :: K.xTys)) [] (.vec K.slots)) (params : Env R K.params)
    (bufs : Ins R K.bufs) (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO]
    [TensorIndexType O nO qO shO] (w : Tensor R O) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank}
    {sh : Shape q} [TensorIndexType I nI q sh] : R^[axesSize sh.toList * (Ty.vec K.slots).outWidth] :=
  (K.sweepK b).runFlat params (AnyBuf.ofTensor w, Ins.append xs bufs) sh.toList

/-- **The slot buffer of the sweep at the position of the slot `k` of the item `i`**: the component `k` of what
the item `i` of the sweep kernel returns. -/
theorem Lemmas.read_slotBufSweep (b : Body (K.sigP (.real :: K.xTys)) [] (.vec K.slots)) (params : Env R K.params)
    (bufs : Ins R K.bufs) (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO]
    [TensorIndexType O nO qO shO] (w : Tensor R O) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank}
    {sh : Shape q} [TensorIndexType I nI q sh] (i : Nat) (hi : i < nI) (k : Fin (h(K.slots)).numel) :
    (AnyBuf.ofTensor (K.slotBufSweep b params bufs xs w I)).view.read ((i * K.slots + k.val : Nat) : Int)
      = ((K.sweepK b).evalAt params
          ((AnyBuf.ofTensor w).view, Bufs.append (Ins.views K.xTys xs) (Ins.views K.bufs bufs)) i
            sh.toList).getFlat k := by
  have hg : i < axesSize sh.toList := by rw [NumLean.KernelLang.Lemmas.axesSize_shape I]; exact hi
  have hc : k.val < (Ty.vec K.slots).outWidth := k.isLt
  have h := ElemKernel.Lemmas.getElem_runFlat (K.sweepK b) params
    (AnyBuf.ofTensor w, Ins.append xs bufs) sh.toList i k.val hg hc
  have e : i * K.slots + k.val = (Ty.vec K.slots).outWidth * i + k.val := by
    show i * K.slots + k.val = K.slots * i + k.val
    rw [Nat.mul_comm]
  rw [e]
  refine (AnyBuf.Lemmas.read_ofTensor (K.slotBufSweep b params bufs xs w I)
    ⟨_, ElemKernel.Lemmas.scalar_lt hg hc⟩).trans (h.trans ?_)
  show (if hh : k.val < (h(K.slots)).numel then SmallTensor.getFlat _ ⟨k.val, hh⟩ else 0) = _
  rw [dite_eq_left k.isLt]
  show SmallTensor.getFlat ((K.sweepK b).evalAt params
    ((AnyBuf.ofTensor w).view, Ins.views (K.xTys ++ K.bufs) (Ins.append xs bufs)) i sh.toList) k = _
  rw [Ins.Lemmas.views_append]

end Launch

namespace Lemmas

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (K : PatternKernel)
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] [KernelOps R]

/-- **Reverse mode with launch A by one reverse sweep.** The statement of `hasAdjoint_tanRun` with the slot
buffer of the sweep (`K.slotBufSweep b`, `b` the program `K.sweepBody?`) in the place of `K.slotBuf`: the tangent
launch of `K` has the adjoint whose value at a cotangent `w` of the outputs is the launch of the sweep followed by
launch B of the input (the transposed gather), from zero. Beside the hypotheses of `hasAdjoint_tanRun` (about
`K`: `hcl`, `hS`), the run of the inlined local function `e` is smooth at the slot values of every item (`hS'`,
with any choice `acts'`: it declares no local). -/
theorem hasAdjoint_tanRun_sweep (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) {e : Expr K.lsig [] (.vec K.outs)} (he : K.fn.inline? = some e)
    {b : Body (K.sigP (.real :: K.xTys)) [] (.vec K.slots)} (hb : K.sweepBody? rules = some b)
    (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys)
    (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (O : Type)
    {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO] (h : nI * K.outs = nO)
    (hS : K.SmoothRun rules acts params bufs xs I) (acts' : Nat → Bool)
    (hS' : (K.withFn e).SmoothRun rules acts' params bufs xs I)
    {a : Nat} {p : AccessPattern K.base} {x : Var K.xTys .real} (ha : K.inputs[a]? = some (p, x))
    {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ]
    (r : KernelLang.Rel I J)
    (hC : ∀ (i : Nat) (od : List Nat), p.Computes r (fun i : I => (IndexType.toFin i).val)
      (fun j : J => (IndexType.toFin j).val) (K.bctx params (Ins.views K.bufs bufs) i od))
    (D : Tensor R J → Ins R K.xTys) (hD : ∀ dx, InsOnly x (D dx) (AnyBuf.ofTensor dx).view) :
    letI := rclikeOfOps R
    _root_.HasAdjoint R (fun dx : Tensor R J => K.tanRun rules acts params bufs xs (D dx) I O h)
      (fun w : Tensor R O => K.gather p (K.off a) params bufs (K.slotBufSweep b params bufs xs w I) 0) := by
  refine hasAdjoint_tanRun_of_cot K rules acts hr hcl params bufs xs I O h hS ha r hC D hD _ fun w φ' hφ j => ?_
  rw [getElem_gather_sum K p _ params bufs _ 0 r _ hC j, Tensor.Lemmas.getElem_zero, zero_add]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  unfold Rel.bterm
  cases hbw : r.bwd j k' with
  | none => rfl
  | some ik =>
    obtain ⟨i, k⟩ := ik
    have hk : k < p.slots :=
      AccessPattern.Lemmas.Computes.slot_lt (hC 0 []) (Finset.mem_range.mp hk') hbw
    have hlt : K.off a + k < (h(K.slots)).numel := off_add_lt K ha hk
    show (AnyBuf.ofTensor (K.slotBufSweep b params bufs xs w I)).view.read
      (((IndexType.toFin i).val * K.slots + K.off a + k : Nat) : Int) = K.cotOf φ' _ i (K.off a + k)
    rw [cotOf, dite_eq_left hlt, Nat.add_assoc,
      read_slotBufSweep K b params bufs xs w I _ (IndexType.toFin i).isLt ⟨K.off a + k, hlt⟩,
      sweepK_evalAt K rules acts' hr he hb params _ _ _ _ _ (hS' i) (φ' i) (hφ i)]

end Lemmas

end PatternKernel

end NumLean.KernelLang
