/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Site.Unroll

/-!
# The integer operations of a kernel on literals, evaluated, and the guards of its reads

After the literals of a site are written into its kernel (`Site/Literals.lean`) and its loops of literal bounds
are unrolled (`Site/Unroll.lean`), the index of a read of a matrix of the work item, `x[i, a, b]` with `a` and
`b` staged or loop indices, is `(b + 2 * a) + 4 * gid` with literals for `a` and `b`: an operation on two
literals. This file evaluates those:

* `Expr.ibinC op a b`: the operation, or the literal of its value when both operands are literals; and with a
  literal on the right, the operation joined with the literal summand of the left operand (`Expr.ibinLit`,
  `Expr.plusC`: `(e + a) - b` is `e + (a - b)`, `e` or `e - (b - a)`), and `max e 0` is `e` for an `e` that is
  not negative by its form (`Expr.nonneg`). So the index `i + a - 1` of the window of a convolution written as a
  fold, `max ((gid + a) - 1) 0` with a literal `a`, is `max (gid - 1) 0`, `gid` or `gid + (a - 1)`;
* `Expr.icmpC op a b`: a comparison `L ≤ e + k` or `L < e + k` with literals is `t < e` (`Expr.lowerC`), or the
  literal that holds when `t` is negative and `e` is not; `Expr.andC`: a conjunction without such a literal. So
  the guard `1 ≤ i + a` of that index is `0 < gid`, or is gone;
* `Expr.guardIdx atoms i`: the index of a read with the guard that bounds it written at the read. The neighbour
  `if h : i + 1 < n then x[i + 1] else 0` of a stencil is `select (gid + 1 < n) (load x (gid + 1)) 0`; under the
  guard, the read is `load x (select (gid + 1 < n) (gid + 1) (-1))`, whose index says by itself where the read is
  nothing (a read out of bounds is zero): the form in which such a read is recognised (`ReadKind.shift`).
  `Expr.bounds`: the guards and the indices this is done for (`Expr.lineShift?`: `gid + k < p` with `gid + c`,
  where the parameter `p` holds the number of items plus `k - c` (`i + 1 < n` with `x[i + 1]`, and
  `i + 2 < n + 1` with `x[i + 2 - 1]`), and `a < gid` with `max (gid - (a + 1)) 0`; `Expr.fstShift?`, `Expr.sndShift?`: the same along an axis of a launch
  with two axes, in a row-major index); `Expr.conjuncts`: a guard that is a conjunction gives its conditions;
  `Expr.guardPair?`: a neighbour along both axes of a launch with two axes (a diagonal neighbour) is bounded by
  two conditions, one per axis, and both are written at the read, as their conjunction;
* `Expr.cfold atoms`: the expression with every integer operation built by `ibinC` and every index of a read
  by `guardIdx`, bottom up, the first branch of a selection under the conditions of the selection;
* `Stmt.mapE f`, `Body.mapE f`: a statement and a body with `f` applied to their expressions, which compute the
  same when `f` keeps the value (`Stmt.Lemmas.eval_mapE`, `Body.Lemmas.eval_mapE`);
* `ElemKernel.cfold`, `ElemKernel.Lemmas.run_cfold`: the kernel, and its launch, which is the same;
* `Tensor.Lemmas.ofFnK_eq_launch_folded`: **a site is the launch of its kernel with the literals of the site in
  the program, its loops of literal bounds unrolled and its integer operations on literals evaluated**, the
  kernel in which `Site/Lift.lean` looks at the reads; `Tensor.Lemmas.ofFnK_eq_launch_prepared`: the same with
  the transformed program given as a term that it is equal to, which a site names once.

In every model, with no law of the scalar.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **An integer expression that is not negative, by its form**: the index of the work item, a literal that is
not negative, a sum of such. -/
def Expr.nonneg {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Bool
  | _, .gid => true
  | _, .gaxis _ _ => true
  | _, .litInt c => decide (0 ≤ c)
  | _, .ibin .add a b => a.nonneg && b.nonneg
  | _, _ => false

/-- The literal summand of an expression: `(e, a)` of `e + a`, and `(e, -a)` of `e - a`. -/
def Expr.splitLit? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option (Expr S Γ .int × Int)
  | _, .ibin .add e (.litInt a) => some (e, a)
  | _, .ibin .sub e (.litInt a) => some (e, -a)
  | _, _ => none

/-- **The sum of an expression and a literal, in one form**: `e`, `e + c` with `0 < c`, or `e - c` with
`0 < c`. -/
def Expr.plusC {Γ : List Ty} (e : Expr S Γ .int) (c : Int) : Expr S Γ .int :=
  if c = 0 then e else if 0 < c then .ibin .add e (.litInt c) else .ibin .sub e (.litInt (-c))

/-- **An integer operation with a literal on the right**: a sum or a difference joins the literal summand of
the left operand (`(e + a) - b` is `e + (a - b)`, in the form of `plusC`), and `max e 0` of an expression that is
not negative is the expression. So the index `i + a - 1` of a natural number, `max ((gid + a) - 1) 0`, is
`gid + (a - 1)`, `gid` or `max (gid - 1) 0`, by the literal `a`. -/
def Expr.ibinLit {Γ : List Ty} (op : IBin) (a : Expr S Γ .int) (y : Int) : Expr S Γ .int :=
  match op with
  | .add =>
    match a.splitLit? with
    | some (e, k) => e.plusC (k + y)
    | none => a.plusC y
  | .sub =>
    match a.splitLit? with
    | some (e, k) => e.plusC (k - y)
    | none => a.plusC (-y)
  | .max => if y = 0 ∧ a.nonneg = true then a else .ibin .max a (.litInt y)
  | op => .ibin op a (.litInt y)

/-- **An integer operation, evaluated when its operands are literals**, and joined with the literal summand of
its left operand when the right one is a literal (`Expr.ibinLit`). -/
def Expr.ibinC {Γ : List Ty} (op : IBin) (a b : Expr S Γ .int) : Expr S Γ .int :=
  match a.litVal?, b.litVal? with
  | some x, some y => .litInt (op.eval x y)
  | none, some y => Expr.ibinLit op a y
  | _, _ => .ibin op a b

/-- **The comparison `t < e` with a literal `t`**, which holds by the form of `e` when `t` is negative and `e`
is not. -/
def Expr.lowerC {Γ : List Ty} (e : Expr S Γ .int) (t : Int) : Expr S Γ .bool :=
  if t < 0 ∧ e.nonneg = true then .litBool true else .icmp .lt (.litInt t) e

/-- **A comparison of a literal with an expression, in one form**: `L ≤ e + k` and `L < e + k` are `t < e` with
a literal `t` (`Expr.lowerC`). So the guard `1 ≤ i + a` of an index `i + a - 1` is `0 < gid` or holds, by the
literal `a`. -/
def Expr.icmpC {Γ : List Ty} (op : Cmp) (a b : Expr S Γ .int) : Expr S Γ .bool :=
  match op, a.litVal? with
  | .le, some L =>
    match b.splitLit? with
    | some (e, k) => e.lowerC (L - k - 1)
    | none => b.lowerC (L - 1)
  | .lt, some L =>
    match b.splitLit? with
    | some (e, k) => e.lowerC (L - k)
    | none => b.lowerC L
  | _, _ => .icmp op a b

/-- The condition is the literal that holds. -/
def Expr.isTrue {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Bool
  | _, .litBool b => b
  | _, _ => false

/-- **A conjunction, without a condition that is the literal that holds.** -/
def Expr.andC {Γ : List Ty} (a b : Expr S Γ .bool) : Expr S Γ .bool :=
  if a.isTrue then b else if b.isTrue then a else .and a b

/-! ### What a guard says of an index -/

/-- **The distance of an index expression after the index of the work item**: `gid` is at `0`, and `e + c` with
a literal `c` is `c` after `e` (`i.succ.succ` is `(gid + 1) + 1`). -/
def Expr.offset? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .gid => some 0
  | _, .ibin .add e (.litInt c) => e.offset?.map (· + c)
  | _, _ => none

/-- The distance `c` of a guard `gid + c < n` with `n` a parameter, and the position of the parameter: the guard
of a neighbour after the item. -/
def Expr.upper? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option (Int × Nat)
  | _, .icmp .lt e (.param v) => e.offset?.map (·, v.idx)
  | _, _ => none

/-- The literal `a` of a guard `a < gid`: the guard of a neighbour before the item. -/
def Expr.lower? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .icmp .lt (.litInt a) .gid => some a
  | _, _ => none

/-- The distance `d` of an index expression `max (gid - d) 0`: the index `i - d` of a natural number `i`. -/
def Expr.before? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .ibin .max (.ibin .sub .gid (.litInt d)) (.litInt z) => if z = 0 then some d else none
  | _, _ => none

/-- **The guard says that the index, at a distance from the work item on a line, is inside**: the distance, and
the position of the parameter of the bound (`0` when there is none). The forms are `gid + c < n` with the index
`gid + c` after the item, and `a < gid` with the index `max (gid - (a + 1)) 0` before it. -/
def Expr.lineShift? {Γ : List Ty} (g : Expr S Γ .bool) (i : Expr S Γ .int) : Option (Int × Nat × Int) :=
  match g.upper?, g.lower?, i.before? with
  | some (k, p), _, _ =>
    match i.offset? with
    | some c => if 0 < c then some (c, p, k - c) else none
    | none => none
  | none, some a, some d => if decide (0 ≤ a) && d == a + 1 then some (-d, 0, 0) else none
  | _, _, _ => none

/-! In a launch with two axes the index of the work item is the pair `(gaxis 2 0, gaxis 2 1)`, and the read
`x[i', j']` has the row-major index `j' + nx * i'` with `nx` a parameter. A neighbour moves one of the two. -/

/-- The distance of an expression after the index `a` of the work item of a launch with two axes: `gaxis 2 a`
is at `0`, and `e + c` with a literal `c` is `c` after `e`. -/
def Expr.axisOffset? (a : Nat) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .gaxis r a' => if r = 2 ∧ a' = a then some 0 else none
  | _, .ibin .add e (.litInt c) => (e.axisOffset? a).map (· + c)
  | _, _ => none

/-- The distance `d` of an expression `max (gaxis 2 a - d) 0`: the index `i - d` of a natural number `i`. -/
def Expr.axisBefore? (a : Nat) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .ibin .max (.ibin .sub (.gaxis r a') (.litInt d)) (.litInt z) =>
    if r = 2 ∧ a' = a ∧ z = 0 then some d else none
  | _, _ => none

/-- The distance `c` of a guard `gaxis 2 a + c < n` with `n` a parameter, and the position of the parameter. -/
def Expr.upperAx? (a : Nat) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option (Int × Nat)
  | _, .icmp .lt e (.param v) => (e.axisOffset? a).map (·, v.idx)
  | _, _ => none

/-- The literal `k` of a guard `k < gaxis 2 a`. -/
def Expr.lowerAx? (a : Nat) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .icmp .lt (.litInt k) (.gaxis r a') => if r = 2 ∧ a' = a then some k else none
  | _, _ => none

/-- The parts of a row-major index `j' + nx * i'` with `nx` a parameter: `i'`, `j'` and the position of the
parameter. -/
def Expr.rowMajor? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option (Expr S Γ .int × Expr S Γ .int × Nat)
  | _, .ibin .add j (.ibin .mul (.param v) i) => some (i, j, v.idx)
  | _, _ => none

/-- **The guard says that an index along the axis `a` of a launch with two axes, at a distance from that of the
work item, is inside**: the distance, and the position of the parameter of the bound (`0` when there is none).
The forms are `gaxis 2 a + c < n` with the index `gaxis 2 a + c`, and `k < gaxis 2 a` with the index
`max (gaxis 2 a - (k + 1)) 0`. -/
def Expr.axisNbr? (a : Nat) {Γ : List Ty} (g : Expr S Γ .bool) (e : Expr S Γ .int) : Option (Int × Nat × Int) :=
  match g.upperAx? a, g.lowerAx? a, e.axisBefore? a with
  | some (k, p), _, _ =>
    match e.axisOffset? a with
    | some c => if 0 < c then some (c, p, k - c) else none
    | none => none
  | none, some k, some d => if decide (0 ≤ k) && d == k + 1 then some (-d, 0, 0) else none
  | _, _, _ => none

/-- **The guard says that the index, a neighbour of the work item along the first axis of a launch with two
axes, is inside**: the distance, the position of the parameter of the bound and that of the parameter of the
row-major index `j + nx * i'`, in which `j` is the second index of the item. -/
def Expr.fstShift? {Γ : List Ty} (g : Expr S Γ .bool) (i : Expr S Γ .int) : Option (Int × Nat × Int × Nat) :=
  match i.rowMajor? with
  | some (i₀, i₁, s) =>
    if i₁.axisOffset? 1 == some 0 then (g.axisNbr? 0 i₀).map fun cp => (cp.1, cp.2.1, cp.2.2, s) else none
  | none => none

/-- **The guard says that the index, a neighbour of the work item along the second axis, is inside**: the same
for the row-major index `j' + nx * i`, in which `i` is the first index of the item. -/
def Expr.sndShift? {Γ : List Ty} (g : Expr S Γ .bool) (i : Expr S Γ .int) : Option (Int × Nat × Int × Nat) :=
  match i.rowMajor? with
  | some (i₀, i₁, s) =>
    if i₀.axisOffset? 0 == some 0 then (g.axisNbr? 1 i₁).map fun cp => (cp.1, cp.2.1, cp.2.2, s) else none
  | none => none

/-- **The guard says that the index is inside**: a neighbour of the work item on a line (`Expr.lineShift?`), or
along an axis of a launch with two axes (`Expr.fstShift?`, `Expr.sndShift?`). -/
def Expr.bounds {Γ : List Ty} (g : Expr S Γ .bool) (i : Expr S Γ .int) : Bool :=
  (g.lineShift? i).isSome || (g.fstShift? i).isSome || (g.sndShift? i).isSome

/-- The conditions of a conjunction (stated for an expression of any type, for the recursion: one that is not a
condition has none). -/
def Expr.conjuncts {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List (Expr S Γ .bool)
  | _, .and a b => a.conjuncts ++ b.conjuncts
  | .bool, e => [e]
  | _, _ => []

/-- **Two conditions that together say that a row-major index, a neighbour of the work item along both axes of a
launch with two axes, is inside**: among the conditions `atoms`, the first that bounds its first index and the
first that bounds its second (`Expr.axisNbr?`). -/
def Expr.guardPair? {Γ : List Ty} (atoms : List (Expr S Γ .bool)) (i : Expr S Γ .int) :
    Option (Expr S Γ .bool × Expr S Γ .bool) :=
  match i.rowMajor? with
  | some (i₀, i₁, _) =>
    match atoms.find? (fun g => (g.axisNbr? 0 i₀).isSome), atoms.find? (fun g => (g.axisNbr? 1 i₁).isSome) with
    | some g₁, some g₂ => some (g₁, g₂)
    | _, _ => none
  | none => none

/-- **The index of a read, with the guard that bounds it written at the read**: among the conditions `atoms`
under which the read is evaluated, the first that says the index is inside (`Expr.bounds`) selects the index,
with `-1`, where a read is zero, elsewhere; when no condition does alone, the two that bound the two indices of
a neighbour along both axes (`Expr.guardPair?`) select it together. Under the conditions it is the index; and it
says by itself where the read is nothing, the form in which the neighbours of a stencil with zero outside are
recognised (`ReadKind.shift`, `ReadKind.shiftGrid`). -/
def Expr.guardIdx {Γ : List Ty} (atoms : List (Expr S Γ .bool)) (i : Expr S Γ .int) : Expr S Γ .int :=
  match atoms.find? (·.bounds i) with
  | some g => .select g i (.litInt (-1))
  | none =>
    match Expr.guardPair? atoms i with
    | some (g₁, g₂) => .select (.and g₁ g₂) i (.litInt (-1))
    | none => i

/-- **The expression with its integer operations on literals evaluated, and the guards of its reads written at
the reads**, bottom up: `atoms` are the conditions under which the expression is evaluated, and the first branch
of a selection is evaluated under the conditions of the selection. -/
def Expr.cfold {Γ : List Ty} : {τ : Ty} → List (Expr S Γ .bool) → Expr S Γ τ → Expr S Γ τ
  | _, _, .var v => .var v
  | _, _, .param v => .param v
  | _, _, .gid => .gid
  | _, _, .len b => .len b
  | _, _, .dim b k => .dim b k
  | _, _, .odim k => .odim k
  | _, as, .loadv b n i => .loadv b n (i.cfold as)
  | _, _, .gaxis r k => .gaxis r k
  | _, as, .load b i => .load b (Expr.guardIdx as (i.cfold as))
  | _, _, .litInt n => .litInt n
  | _, _, .litNat n => .litNat n
  | _, _, .litSci m s e => .litSci m s e
  | _, _, .litBool b => .litBool b
  | _, as, .runa op a => .runa op (a.cfold as)
  | _, as, .rbin op a b => .rbin op (a.cfold as) (b.cfold as)
  | _, as, .ineg a => .ineg (a.cfold as)
  | _, as, .ibin op a b => Expr.ibinC op (a.cfold as) (b.cfold as)
  | _, as, .rcmp op a b => .rcmp op (a.cfold as) (b.cfold as)
  | _, as, .icmp op a b => Expr.icmpC op (a.cfold as) (b.cfold as)
  | _, as, .not a => .not (a.cfold as)
  | _, as, .and a b => Expr.andC (a.cfold as) (b.cfold as)
  | _, as, .or a b => .or (a.cfold as) (b.cfold as)
  | _, as, .select k a b => .select (k.cfold as) (a.cfold ((k.cfold as).conjuncts ++ as)) (b.cfold as)
  | _, as, .toReal a => .toReal (a.cfold as)
  | _, as, .vofFn g => .vofFn fun j => (g j).cfold as
  | _, as, .vconst a => .vconst (a.cfold as)
  | _, as, .vuna op a => .vuna op (a.cfold as)
  | _, as, .vbin op a b => .vbin op (a.cfold as) (b.cfold as)
  | _, as, .comp a k => .comp (a.cfold as) (k.cfold as)
  | _, as, .call fn xs => .call fn fun i => (xs i).cfold as
  | _, as, .dot a b => .dot (a.cfold as) (b.cfold as)

/-- The statement with `f` applied to its expressions. -/
def Stmt.mapE (f : {Γ : List Ty} → {τ : Ty} → Expr S Γ τ → Expr S Γ τ) : {Γ : List Ty} → Stmt S Γ → Stmt S Γ
  | _, .skip => .skip
  | _, .seq a b => .seq (a.mapE f) (b.mapE f)
  | _, .assign v e => .assign v (f e)
  | _, .setComp v k e => .setComp v (f k) (f e)
  | _, .letMut e rest => .letMut (f e) (rest.mapE f)
  | _, .ite k t e => .ite (f k) (t.mapE f) (e.mapE f)
  | _, .forRange lo hi body => .forRange (f lo) (f hi) (body.mapE f)
  | _, .store b i e => .store b (f i) (f e)

/-- The body with `f` applied to its expressions. -/
def Body.mapE (f : {Γ : List Ty} → {τ : Ty} → Expr S Γ τ → Expr S Γ τ) :
    {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Body S Γ τ
  | _, _, .ret e => .ret (f e)
  | _, _, .letMut e rest => .letMut (f e) (rest.mapE f)
  | _, _, .seq s rest => .seq (s.mapE f) (rest.mapE f)

/-- **The kernel with its integer operations on literals evaluated.** -/
def ElemKernel.cfold {out : Ty} (k : ElemKernel out) : ElemKernel out where
  sig := k.sig
  body := k.body.mapE fun {_ _} e => e.cfold []

section Eval

variable {c : Ctx R S}

/-- An expression that is not negative by its form is not negative (stated for an expression of any type that
is an integer, for the induction). -/
theorem Expr.Lemmas.eval_of_nonneg {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.nonneg = true → ∀ hτ : τ = .int, (0 : Int) ≤ (hτ ▸ e : Expr S Γ .int).eval c ρ := by
  fun_induction Expr.nonneg e with
  | case1 => intro _ _; exact Int.natCast_nonneg _
  | case2 => intro _ _; exact Int.natCast_nonneg _
  | case3 n => intro h _; exact of_decide_eq_true h
  | case4 a b iha ihb =>
    intro h _
    simp only [Bool.and_eq_true] at h
    exact Int.add_nonneg (iha h.1 rfl) (ihb h.2 rfl)
  | case5 => intro h; cases h

/-- An expression with a literal summand is the sum. -/
theorem Expr.Lemmas.eval_of_splitLit? {Γ : List Ty} (ρ : Env R Γ) (a e : Expr S Γ .int) (k : Int)
    (h : a.splitLit? = some (e, k)) : a.eval c ρ = e.eval c ρ + k := by
  unfold Expr.splitLit? at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Int.sub_eq_add_neg
  · cases h

/-- The sum of an expression and a literal, in its one form, is the sum. -/
theorem Expr.Lemmas.eval_plusC {Γ : List Ty} (ρ : Env R Γ) (e : Expr S Γ .int) (k : Int) :
    (e.plusC k).eval c ρ = e.eval c ρ + k := by
  unfold Expr.plusC
  split
  · rename_i h
    rw [h]
    exact (Int.add_zero _).symm
  · split
    · rfl
    · exact (Int.sub_neg _ _)

/-- An integer operation with a literal on the right, joined with the literal summand of the left operand,
computes the operation. -/
theorem Expr.Lemmas.eval_ibinLit {Γ : List Ty} (ρ : Env R Γ) (op : IBin) (a : Expr S Γ .int) (y : Int) :
    (Expr.ibinLit op a y).eval c ρ = op.eval (a.eval c ρ) y := by
  unfold Expr.ibinLit
  split
  · split
    · rename_i e k hs
      rw [Expr.Lemmas.eval_plusC, Expr.Lemmas.eval_of_splitLit? ρ a e k hs]
      exact (Int.add_assoc _ _ _).symm
    · exact Expr.Lemmas.eval_plusC ρ a y
  · split
    · rename_i e k hs
      rw [Expr.Lemmas.eval_plusC, Expr.Lemmas.eval_of_splitLit? ρ a e k hs]
      exact (Int.add_sub_assoc _ _ _).symm
    · rw [Expr.Lemmas.eval_plusC]
      exact Int.sub_eq_add_neg.symm
  · split
    · rename_i h
      obtain ⟨rfl, hn⟩ := h
      have h0 := Expr.Lemmas.eval_of_nonneg (c := c) ρ a hn rfl
      show a.eval c ρ = if a.eval c ρ < 0 then 0 else a.eval c ρ
      rw [ite_eq_right (Int.not_lt.mpr h0)]
    · rfl
  · rfl

/-- An integer operation that is evaluated on literals computes the operation. -/
theorem Expr.Lemmas.eval_ibinC {Γ : List Ty} (ρ : Env R Γ) (op : IBin) (a b : Expr S Γ .int) :
    (Expr.ibinC op a b).eval c ρ = (Expr.ibin op a b).eval c ρ := by
  unfold Expr.ibinC
  split
  · rename_i x y hx hy
    simp only [Expr.eval, Expr.Lemmas.eval_of_litVal? (c := c) (ρ := ρ) a hx,
      Expr.Lemmas.eval_of_litVal? (c := c) (ρ := ρ) b hy]
  · rename_i y _ hy
    rw [Expr.Lemmas.eval_ibinLit]
    simp only [Expr.eval, Expr.Lemmas.eval_of_litVal? (c := c) (ρ := ρ) b hy]
  · rfl

/-- The comparison of a literal with an expression, in its one form, is the comparison. -/
theorem Expr.Lemmas.eval_lowerC {Γ : List Ty} (ρ : Env R Γ) (e : Expr S Γ .int) (t : Int) :
    (e.lowerC t).eval c ρ = decide (t < e.eval c ρ) := by
  unfold Expr.lowerC
  split
  · rename_i h
    have h0 := Expr.Lemmas.eval_of_nonneg (c := c) ρ e h.2 rfl
    exact (decide_eq_true (Int.lt_of_lt_of_le h.1 h0)).symm
  · rfl

omit [ROps R] in
/-- `L ≤ x + k` as a comparison of a literal with `x`. -/
theorem Expr.Lemmas.sub_sub_one_lt_iff (L k x : Int) : L - k - 1 < x ↔ L ≤ x + k := by omega

omit [ROps R] in
/-- `L ≤ x` as a strict comparison. -/
theorem Expr.Lemmas.sub_one_lt_iff (L x : Int) : L - 1 < x ↔ L ≤ x := by omega

omit [ROps R] in
/-- `L < x + k` as a comparison of a literal with `x`. -/
theorem Expr.Lemmas.sub_lt_iff (L k x : Int) : L - k < x ↔ L < x + k := by omega

/-- A comparison in its one form computes the comparison. -/
theorem Expr.Lemmas.eval_icmpC {Γ : List Ty} (ρ : Env R Γ) (op : Cmp) (a b : Expr S Γ .int) :
    (Expr.icmpC op a b).eval c ρ = (Expr.icmp op a b).eval c ρ := by
  unfold Expr.icmpC
  split
  · rename_i L hL
    have ha := Expr.Lemmas.eval_of_litVal? (c := c) (ρ := ρ) a hL
    split
    · rename_i e k hs
      have hb := Expr.Lemmas.eval_of_splitLit? (c := c) ρ b e k hs
      rw [Expr.Lemmas.eval_lowerC]
      show decide (L - k - 1 < e.eval c ρ) = decide (a.eval c ρ ≤ b.eval c ρ)
      rw [ha, hb]
      exact decide_eq_decide.mpr (Expr.Lemmas.sub_sub_one_lt_iff L k _)
    · rw [Expr.Lemmas.eval_lowerC]
      show decide (L - 1 < b.eval c ρ) = decide (a.eval c ρ ≤ b.eval c ρ)
      rw [ha]
      exact decide_eq_decide.mpr (Expr.Lemmas.sub_one_lt_iff L _)
  · rename_i L hL
    have ha := Expr.Lemmas.eval_of_litVal? (c := c) (ρ := ρ) a hL
    split
    · rename_i e k hs
      have hb := Expr.Lemmas.eval_of_splitLit? (c := c) ρ b e k hs
      rw [Expr.Lemmas.eval_lowerC]
      show decide (L - k < e.eval c ρ) = decide (a.eval c ρ < b.eval c ρ)
      rw [ha, hb]
      exact decide_eq_decide.mpr (Expr.Lemmas.sub_lt_iff L k _)
    · rw [Expr.Lemmas.eval_lowerC]
      show decide (L < b.eval c ρ) = decide (a.eval c ρ < b.eval c ρ)
      rw [ha]
  · rfl

/-- A condition that is the literal that holds holds. -/
theorem Expr.Lemmas.eval_of_isTrue {Γ : List Ty} (ρ : Env R Γ) (e : Expr S Γ .bool) (h : e.isTrue = true) :
    e.eval c ρ = true := by
  cases e <;> simp_all [Expr.isTrue, Expr.eval]

/-- A conjunction without the conditions that hold by their form computes the conjunction. -/
theorem Expr.Lemmas.eval_andC {Γ : List Ty} (ρ : Env R Γ) (a b : Expr S Γ .bool) :
    (Expr.andC a b).eval c ρ = (Expr.and a b).eval c ρ := by
  unfold Expr.andC
  split
  · rename_i h
    simp only [Expr.eval, Expr.Lemmas.eval_of_isTrue ρ a h, Bool.true_and]
  · split
    · rename_i h
      simp only [Expr.eval, Expr.Lemmas.eval_of_isTrue ρ b h, Bool.and_true]
    · rfl

/-- The conditions of a conjunction that holds hold (stated for an expression of any type that is a condition,
for the induction). -/
theorem Expr.Lemmas.eval_of_mem_conjuncts' {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (k : Expr S Γ τ) :
    ∀ hτ : τ = .bool, (hτ ▸ k : Expr S Γ .bool).eval c ρ = true → ∀ g ∈ k.conjuncts, g.eval c ρ = true := by
  fun_induction Expr.conjuncts k with
  | case1 a b iha ihb =>
    intro hτ hk g hg
    simp only [Expr.eval, Bool.and_eq_true] at hk
    rcases List.mem_append.mp hg with hg | hg
    · exact iha rfl hk.1 g hg
    · exact ihb rfl hk.2 g hg
  | case2 e _ =>
    intro hτ hk g hg
    rw [List.mem_singleton.mp hg]
    exact hk
  | case3 =>
    intro _ _ g hg
    cases hg

/-- The conditions of a conjunction that holds hold. -/
theorem Expr.Lemmas.eval_of_mem_conjuncts {Γ : List Ty} (ρ : Env R Γ) (k : Expr S Γ .bool)
    (hk : k.eval c ρ = true) : ∀ g ∈ k.conjuncts, g.eval c ρ = true :=
  Expr.Lemmas.eval_of_mem_conjuncts' ρ k rfl hk

/-- The two conditions of a neighbour along both axes are among the conditions. -/
theorem Expr.Lemmas.mem_of_guardPair? {Γ : List Ty} (atoms : List (Expr S Γ .bool)) (i : Expr S Γ .int)
    {g₁ g₂ : Expr S Γ .bool} (h : Expr.guardPair? atoms i = some (g₁, g₂)) : g₁ ∈ atoms ∧ g₂ ∈ atoms := by
  unfold Expr.guardPair? at h
  split at h
  · split at h
    · rename_i h₁ h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_of_find?_eq_some h₁, List.mem_of_find?_eq_some h₂⟩
    · cases h
  · cases h

/-- **An index with its guard written at it is the index**, under the conditions. -/
theorem Expr.Lemmas.eval_guardIdx {Γ : List Ty} (ρ : Env R Γ) (atoms : List (Expr S Γ .bool))
    (h : ∀ g ∈ atoms, g.eval c ρ = true) (i : Expr S Γ .int) : (Expr.guardIdx atoms i).eval c ρ = i.eval c ρ := by
  unfold Expr.guardIdx
  split
  · rename_i g hg
    simp only [Expr.eval, h g (List.mem_of_find?_eq_some hg), Bool.cond_true]
  · split
    · rename_i g₁ g₂ hp
      obtain ⟨h₁, h₂⟩ := Expr.Lemmas.mem_of_guardPair? atoms i hp
      simp only [Expr.eval, h g₁ h₁, h g₂ h₂, Bool.and_self, Bool.cond_true]
    · rfl

/-- **An expression with its integer operations on literals evaluated, and the guards of its reads written at
the reads, computes the same**, under the conditions. -/
theorem Expr.Lemmas.eval_cfold {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    ∀ atoms : List (Expr S Γ .bool), (∀ g ∈ atoms, g.eval c ρ = true) →
      (e.cfold atoms).eval c ρ = e.eval c ρ := by
  induction e with
  | ibin op a b iha ihb =>
    intro atoms h
    simp only [Expr.cfold, Expr.Lemmas.eval_ibinC, Expr.eval, iha atoms h, ihb atoms h]
  | icmp op a b iha ihb =>
    intro atoms h
    simp only [Expr.cfold, Expr.Lemmas.eval_icmpC, Expr.eval, iha atoms h, ihb atoms h]
  | and a b iha ihb =>
    intro atoms h
    simp only [Expr.cfold, Expr.Lemmas.eval_andC, Expr.eval, iha atoms h, ihb atoms h]
  | load b i ih =>
    intro atoms h
    simp only [Expr.cfold, Expr.eval, Expr.Lemmas.eval_guardIdx ρ atoms h, ih atoms h]
  | select k a b ihk iha ihb =>
    intro atoms h
    simp only [Expr.cfold, Expr.eval, ihk atoms h, ihb atoms h]
    cases hk : k.eval c ρ
    · rfl
    · refine iha _ fun g hg => ?_
      rcases List.mem_append.mp hg with hg | hg
      · exact Expr.Lemmas.eval_of_mem_conjuncts ρ _ ((ihk atoms h).trans hk) g hg
      · exact h g hg
  | _ =>
    intro atoms h
    simp_all [Expr.cfold, Expr.eval]

/-- **A statement with a function that keeps the value applied to its expressions leaves the same variables.** -/
theorem Stmt.Lemmas.eval_mapE {f : {Γ : List Ty} → {τ : Ty} → Expr S Γ τ → Expr S Γ τ}
    (hf : ∀ {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) (ρ : Env R Γ), (f e).eval c ρ = e.eval c ρ) {Γ : List Ty}
    (s : Stmt S Γ) : ∀ ρ : Env R Γ, (s.mapE f).eval c ρ = s.eval c ρ := by
  induction s with
  | skip => exact fun _ => rfl
  | seq a b iha ihb => intro ρ; simp only [Stmt.mapE, Stmt.eval, iha, ihb]
  | assign v e => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf]
  | setComp v k e => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf]
  | letMut e rest ih => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf, ih]
  | ite k t e iht ihe => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf, iht, ihe]
  | forRange lo hi body ih => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf, ih]
  | store b i e => exact fun _ => rfl

/-- A body with a function that keeps the value applied to its expressions returns the same. -/
theorem Body.Lemmas.eval_mapE {f : {Γ : List Ty} → {τ : Ty} → Expr S Γ τ → Expr S Γ τ}
    (hf : ∀ {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) (ρ : Env R Γ), (f e).eval c ρ = e.eval c ρ) :
    ∀ {Γ : List Ty} {τ : Ty} (b : Body S Γ τ) (ρ : Env R Γ), (b.mapE f).eval c ρ = b.eval c ρ
  | _, _, .ret e, ρ => hf e ρ
  | _, _, .letMut e rest, ρ => by simp only [Body.mapE, Body.eval, hf, Body.Lemmas.eval_mapE hf rest]
  | _, _, .seq s rest, ρ => by
    simp only [Body.mapE, Body.eval, Stmt.Lemmas.eval_mapE hf s, Body.Lemmas.eval_mapE hf rest]

end Eval

/-- The element of a work item of the kernel with its integer operations evaluated is the element of the
kernel. -/
theorem ElemKernel.Lemmas.evalAt_cfold {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params)
    (B : Bufs R k.sig.bufs) (i : Nat) (od : List Nat) : k.cfold.evalAt params B i od = k.evalAt params B i od :=
  Body.Lemmas.eval_mapE (c := { params := params, bufs := B, gid := i, odims := od })
    (fun e ρ => Expr.Lemmas.eval_cfold ρ e [] (fun _ h => nomatch h)) k.body ()

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- **The launch of the kernel with its integer operations on literals evaluated is the launch of the
kernel.** -/
theorem ElemKernel.Lemmas.run_cfold [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] : k.cfold.run params ins J = k.run params ins J := by
  ext j
  exact (ElemKernel.Lemmas.getElem_run k.cfold params ins J j).trans
    ((ElemKernel.Lemmas.evalAt_cfold k params _ _ _).trans (ElemKernel.Lemmas.getElem_run k params ins J j).symm)

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **A site `Tensor.ofFnK f c` of scalars is the launch of its kernel with the literals of the site in the
program, its loops of literal bounds unrolled and its integer operations on literals evaluated.** -/
theorem Lemmas.ofFnK_eq_launch_folded [KernelOps R] (f : J → R) (c : OfFnKernel R f)
    (L : {τ : Ty} → Var c.kernel.sig.params τ → ParamLit τ)
    (hL : ∀ {τ : Ty} (v : Var c.kernel.sig.params τ), (L v).Holds (c.params.get v))
    (hok : (c.kernel.lits L).unrollOk = true) :
    ofFnK f c
      = ((((c.kernel.lits L).unroll).cfold).launch c.params c.ins sh.toList nJ).reindex (J := J) rfl :=
  ((show ofFnK f c = c.kernel.run c.params c.ins J from c.result_eq).trans
    ((ElemKernel.Lemmas.run_cfold ((c.kernel.lits L).unroll) c.params c.ins J).trans
      ((ElemKernel.Lemmas.run_unroll (c.kernel.lits L) hok c.params c.ins J).trans
        (ElemKernel.Lemmas.run_lits c.kernel L c.params hL c.ins J))).symm).trans
    (ElemKernel.Lemmas.run_eq_launch (((c.kernel.lits L).unroll).cfold) c.params c.ins J)

/-- **The same with the transformed program given**: a site is the launch of the kernel whose program is `B`,
for a program `B` that the transformed one is equal to. A site names `B`, the transformed program as its
constructors, once, and what is read off the program and checked on it is read off and checked on the name. -/
theorem Lemmas.ofFnK_eq_launch_prepared [KernelOps R] (f : J → R) (c : OfFnKernel R f)
    (L : {τ : Ty} → Var c.kernel.sig.params τ → ParamLit τ)
    (hL : ∀ {τ : Ty} (v : Var c.kernel.sig.params τ), (L v).Holds (c.params.get v))
    (hok : (c.kernel.lits L).unrollOk = true) (B : Body c.kernel.sig [] .real)
    (hB : (((c.kernel.lits L).unroll).cfold).body = B) :
    ofFnK f c
      = ((⟨c.kernel.sig, B⟩ : ElemKernel .real).launch c.params c.ins sh.toList nJ).reindex (J := J) rfl := by
  subst hB
  exact Lemmas.ofFnK_eq_launch_folded f c L hL hok

end NumLean.Tensor
