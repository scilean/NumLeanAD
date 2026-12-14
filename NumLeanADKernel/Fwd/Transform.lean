/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.Map

/-!
# Forward mode of work-group programs: the transformation

`Kernel.fwd k params bufs` is the derivative program of the work-group program `k` with respect to the parameters
and the buffers that the two lists of flags mark (by position; `false` beyond a list). It is a `Kernel`:

* a marked parameter or buffer of a type that carries a derivative is followed by its tangent (`dualList`), so
  `(a : real) (n : int) [x, y]` differentiated in `a` and `x` is `(a da : real) (n : int) [x, dx, y]`;
* every output of reals and every shared array of reals has a tangent (an output `[z]` is `[z, dz]`); a private
  variable of reals has one when it is active (`Expr.active`: it may depend on something that is differentiated);
* the steps, the barriers and the loops are those of `k`: a loop bound is an integer, and is not differentiated.

The transformation is total. It is the derivative under the proposition `Kernel.Smooth` (`Fwd/Smooth.lean`), which
says that the run does not meet a point where an operation has no derivative (a division by zero, `sqrt` at zero,
a comparison of equal reals, …).

**Expressions.** `Expr.prim` is the expression in the derivative program (a renaming) and `Expr.tan` is its
tangent. For an expression of a type without a derivative (`int`, `bool`, …) the tangent is never used; it is the
expression itself, or any expression of the type.

**Primitives.** The tangent of a call of a primitive is given by a rule (`PrimRule`, found by the name of the
primitive in the list `rules` of `Kernel.fwd`), so the derivative of a primitive is supplied where a program is
differentiated, not where the primitive is defined. A call without a rule has the tangent zero, which `Smooth`
accepts only when no argument carries a derivative.

Not done: the primal subexpressions are printed again in every tangent that uses them (no sharing).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

variable {S S' : Sig} {Γ Γ' : List Ty}

/-- The zero of a type that carries a derivative; `e` for the other types. -/
def Expr.zeroOr : (τ : Ty) → Expr S Γ τ → Expr S Γ τ
  | .real, _ => .litNat 0
  | .arr _, _ => .vconst (.litNat 0)
  | _, e => e

/-- The tangent of a unary operation at `a`, from the tangent `da`. -/
def RUn.tan (op : RUn) (a da : Expr S Γ .real) : Expr S Γ .real :=
  match op with
  | .neg => .runa .neg da
  | .abs => .select (.rcmp .lt a (.litNat 0)) (.runa .neg da) da
  | .sqrt => .rbin .div da (.rbin .mul (.litNat 2) (.runa .sqrt a))
  | .exp => .rbin .mul da (.runa .exp a)
  | .log => .rbin .div da a
  | .sin => .rbin .mul da (.runa .cos a)
  | .cos => .runa .neg (.rbin .mul da (.runa .sin a))
  | .npow n => .rbin .mul (.rbin .mul (.litNat n) (.runa (.npow (n - 1)) a)) da

/-- The tangent of a binary operation at `a`, `b`, from the tangents `da`, `db`. -/
def RBin.tan (op : RBin) (a b da db : Expr S Γ .real) : Expr S Γ .real :=
  match op with
  | .add => .rbin .add da db
  | .sub => .rbin .sub da db
  | .mul => .rbin .add (.rbin .mul da b) (.rbin .mul a db)
  | .div => .rbin .div (.rbin .sub (.rbin .mul da b) (.rbin .mul a db)) (.rbin .mul b b)
  | .min => .select (.rcmp .le a b) da db
  | .max => .select (.rcmp .le a b) db da

/-- **The expression in the derivative program**: the same expression, at the new places of its variables. -/
def Expr.prim (σ : SMap S S') (m : VMap Γ Γ') : {τ : Ty} → Expr S Γ τ → Expr S' Γ' τ
  | _, .var v => .var (m.prim v)
  | _, .param v => .param (σ.params.prim v)
  | _, .gid => .gid
  | _, .len b => .len (σ.bufs.prim b)
  | _, .dim b k => .dim (σ.bufs.prim b) k
  | _, .odim k => .odim k
  | _, .loadv b n i => .loadv (σ.bufs.prim b) n (i.prim σ m)
  | _, .gaxis r k => .gaxis r k
  | _, .load b i => .load (σ.bufs.prim b) (i.prim σ m)
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci a s e => .litSci a s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op (a.prim σ m)
  | _, .rbin op a b => .rbin op (a.prim σ m) (b.prim σ m)
  | _, .ineg a => .ineg (a.prim σ m)
  | _, .ibin op a b => .ibin op (a.prim σ m) (b.prim σ m)
  | _, .rcmp op a b => .rcmp op (a.prim σ m) (b.prim σ m)
  | _, .icmp op a b => .icmp op (a.prim σ m) (b.prim σ m)
  | _, .not a => .not (a.prim σ m)
  | _, .and a b => .and (a.prim σ m) (b.prim σ m)
  | _, .or a b => .or (a.prim σ m) (b.prim σ m)
  | _, .select c a b => .select (c.prim σ m) (a.prim σ m) (b.prim σ m)
  | _, .toReal a => .toReal (a.prim σ m)
  | _, .vofFn f => .vofFn fun j => (f j).prim σ m
  | _, .vconst a => .vconst (a.prim σ m)
  | _, .vuna op a => .vuna op (a.prim σ m)
  | _, .vbin op a b => .vbin op (a.prim σ m) (b.prim σ m)
  | _, .comp a k => .comp (a.prim σ m) (k.prim σ m)
  | _, .call f xs => .call f fun i => (xs i).prim σ m
  | _, .dot a b => .dot (a.prim σ m) (b.prim σ m)

/-- **The expression is active**: it may depend on something that is differentiated. An expression that is not
active is constant near the point, so it needs no tangent and no condition (`Expr.Smooth`). It reads a variable, a
parameter or a buffer that has a tangent; the integers, the booleans and the comparisons are not active (they are
constant near a point where the program is smooth). -/
def Expr.active (σ : SMap S S') (m : VMap Γ Γ') : {τ : Ty} → Expr S Γ τ → Bool
  | _, .var v => (m.tan v).isSome
  | _, .param v => (σ.params.tan v).isSome
  | _, .load b _ => (σ.bufs.tan b).isSome
  | _, .loadv b _ _ => (σ.bufs.tan b).isSome
  | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ | _, .litInt _ | _, .litNat _
  | _, .litSci _ _ _ | _, .litBool _ | _, .ineg _ | _, .ibin _ _ _ | _, .rcmp _ _ _ | _, .icmp _ _ _ | _, .not _
  | _, .and _ _ | _, .or _ _ | _, .toReal _ => false
  | _, .runa _ a => a.active σ m
  | _, .rbin _ a b => a.active σ m || b.active σ m
  | _, .select _ a b => a.active σ m || b.active σ m
  | _, .vofFn f => (List.finRange _).any fun j => (f j).active σ m
  | _, .vconst a => a.active σ m
  | _, .vuna _ a => a.active σ m
  | _, .vbin _ a b => a.active σ m || b.active σ m
  | _, .comp a _ => a.active σ m
  | _, .call (args := args) _ xs => (List.finRange _).any fun i => (args.get i).isDiff && (xs i).active σ m
  | _, .dot a b => a.active σ m || b.active σ m

/-- **The tangent of an expression**, an expression of the derivative program. -/
def Expr.tan (σ : SMap S S') (m : VMap Γ Γ') : {τ : Ty} → Expr S Γ τ → Expr S' Γ' τ
  | τ, .var v =>
    match m.tan v with
    | some dv => .var dv
    | none => Expr.zeroOr τ (.var (m.prim v))
  | τ, .param v =>
    match σ.params.tan v with
    | some dv => .param dv
    | none => Expr.zeroOr τ (.param (σ.params.prim v))
  | _, .gid => .gid
  | _, .len b => .len (σ.bufs.prim b)
  | _, .dim b k => .dim (σ.bufs.prim b) k
  | _, .odim k => .odim k
  | _, .loadv b n i =>
    match σ.bufs.tan b with
    | some db => .loadv db n (i.prim σ m)
    | none => .vconst (.litNat 0)
  | _, .gaxis r k => .gaxis r k
  | τ, .load b i =>
    match σ.bufs.tan b with
    | some db => .load db (i.prim σ m)
    | none => Expr.zeroOr τ (.load (σ.bufs.prim b) (i.prim σ m))
  | _, .litInt n => .litInt n
  | _, .litNat _ => .litNat 0
  | _, .litSci _ _ _ => .litNat 0
  | _, .litBool b => .litBool b
  | _, .runa op a =>
    match a.active σ m with
    | true => op.tan (a.prim σ m) (a.tan σ m)
    | false => .litNat 0
  | _, .rbin op a b =>
    match a.active σ m || b.active σ m with
    | true => op.tan (a.prim σ m) (b.prim σ m) (a.tan σ m) (b.tan σ m)
    | false => .litNat 0
  | _, .ineg a => .ineg (a.prim σ m)
  | _, .ibin op a b => .ibin op (a.prim σ m) (b.prim σ m)
  | _, .rcmp op a b => .rcmp op (a.prim σ m) (b.prim σ m)
  | _, .icmp op a b => .icmp op (a.prim σ m) (b.prim σ m)
  | _, .not a => .not (a.prim σ m)
  | _, .and a b => .and (a.prim σ m) (b.prim σ m)
  | _, .or a b => .or (a.prim σ m) (b.prim σ m)
  | _, .select c a b => .select (c.prim σ m) (a.tan σ m) (b.tan σ m)
  | _, .toReal _ => .litNat 0
  | _, .vofFn f => .vofFn fun j => (f j).tan σ m
  | _, .vconst a => .vconst (a.tan σ m)
  | _, .vuna op a =>
    match a.active σ m, op with
    | false, _ => .vconst (.litNat 0)
    | true, .neg => .vuna .neg (a.tan σ m)
    | true, op => .vofFn fun j =>
        op.tan (.comp (a.prim σ m) (.litInt j.val)) (.comp (a.tan σ m) (.litInt j.val))
  | _, .vbin op a b =>
    match a.active σ m || b.active σ m, op with
    | false, _ => .vconst (.litNat 0)
    | true, .add => .vbin .add (a.tan σ m) (b.tan σ m)
    | true, .sub => .vbin .sub (a.tan σ m) (b.tan σ m)
    | true, .mul => .vbin .add (.vbin .mul (a.tan σ m) (b.prim σ m)) (.vbin .mul (a.prim σ m) (b.tan σ m))
    | true, op => .vofFn fun j =>
        op.tan (.comp (a.prim σ m) (.litInt j.val)) (.comp (b.prim σ m) (.litInt j.val))
          (.comp (a.tan σ m) (.litInt j.val)) (.comp (b.tan σ m) (.litInt j.val))
  | _, .comp a k => .comp (a.tan σ m) (k.prim σ m)
  | τ, .call (args := args) f xs =>
    match (List.finRange _).any fun i => (args.get i).isDiff && (xs i).active σ m, PrimRule.find σ.rules f.name with
    | true, some r =>
      r.tan args τ (fun i => (xs i).prim σ m) (fun i => (xs i).tan σ m)
        (Expr.zeroOr τ (.call f fun i => (xs i).prim σ m))
    | _, _ => Expr.zeroOr τ (.call f fun i => (xs i).prim σ m)
  | _, .dot a b => .rbin .add (.dot (a.tan σ m) (b.prim σ m)) (.dot (a.prim σ m) (b.tan σ m))

/-- **The derivative of a statement**: every assignment to a variable with a tangent is preceded by the assignment
to the tangent (which reads the variables before the assignment), a declaration of a type that carries a
derivative declares the tangent first, and a store to an output with a tangent is followed by the store of the
tangent. **A declared variable has a tangent only when it is active**: `acts` says so, by the number of variables
in scope at the declaration (`Γ.length`). A variable that is not active stays one variable; that this is right
(nothing active is ever assigned to it) is `Stmt.Closed`. -/
def Stmt.fwd (σ : SMap S S') (acts : Nat → Bool) : {Γ Γ' : List Ty} → VMap Γ Γ' → Stmt S Γ → Stmt S' Γ'
  | _, _, _, .skip => .skip
  | _, _, m, .seq a b => .seq (a.fwd σ acts m) (b.fwd σ acts m)
  | _, _, m, .assign v e =>
    match m.tan v with
    | some dv => .seq (.assign dv (e.tan σ m)) (.assign (m.prim v) (e.prim σ m))
    | none => .assign (m.prim v) (e.prim σ m)
  | _, _, m, .setComp v k e =>
    match m.tan v with
    | some dv => .seq (.setComp dv (k.prim σ m) (e.tan σ m)) (.setComp (m.prim v) (k.prim σ m) (e.prim σ m))
    | none => .setComp (m.prim v) (k.prim σ m) (e.prim σ m)
  | Γ, _, m, .letMut (τ := τ) e rest =>
    match τ.isDiff && acts Γ.length with
    | true => .letMut (e.tan σ m) (.letMut (e.prim σ (m.weaken τ)) (rest.fwd σ acts (m.dual τ)))
    | false => .letMut (e.prim σ m) (rest.fwd σ acts (m.keep τ))
  | _, _, m, .ite c t e => .ite (c.prim σ m) (t.fwd σ acts m) (e.fwd σ acts m)
  | _, _, m, .forRange lo hi body => .forRange (lo.prim σ m) (hi.prim σ m) (body.fwd σ acts (m.keep .int))
  | _, _, m, .store b i e =>
    match σ.outs.tan b with
    | some db => .seq (.store (σ.outs.prim b) (i.prim σ m) (e.prim σ m)) (.store db (i.prim σ m) (e.tan σ m))
    | none => .store (σ.outs.prim b) (i.prim σ m) (e.prim σ m)

/-- **The choice of the active variables is closed**: nothing active is assigned to a variable without a tangent,
and a variable declared without a tangent has an initial value that is not active (or a type without a
derivative). A check of the program; it is what makes `acts` a sound choice, whoever computed it. -/
def Stmt.Closed (σ : SMap S S') (acts : Nat → Bool) : {Γ Γ' : List Ty} → VMap Γ Γ' → Stmt S Γ → Bool
  | _, _, _, .skip => true
  | _, _, m, .seq a b => a.Closed σ acts m && b.Closed σ acts m
  | _, _, m, .assign (τ := τ) v e => (m.tan v).isSome || !τ.isDiff || !e.active σ m
  | _, _, m, .setComp v _ e => (m.tan v).isSome || !e.active σ m
  | Γ, _, m, .letMut (τ := τ) e rest =>
    match τ.isDiff && acts Γ.length with
    | true => rest.Closed σ acts (m.dual τ)
    | false => (!τ.isDiff || !e.active σ m) && rest.Closed σ acts (m.keep τ)
  | _, _, m, .ite _ t e => t.Closed σ acts m && e.Closed σ acts m
  | _, _, m, .forRange _ _ body => body.Closed σ acts (m.keep .int)
  | _, _, _, .store _ _ _ => true

/-- The variables (by the number of variables in scope at their declaration) that `Stmt.Closed` finds wrongly
without a tangent: they are active. -/
def Stmt.newActive (σ : SMap S S') (acts : Nat → Bool) : {Γ Γ' : List Ty} → VMap Γ Γ' → Stmt S Γ → List Nat
  | _, _, _, .skip => []
  | _, _, m, .seq a b => a.newActive σ acts m ++ b.newActive σ acts m
  | Γ, _, m, .assign (τ := τ) v e =>
    if (m.tan v).isSome || !τ.isDiff || !e.active σ m then [] else [Γ.length - 1 - v.idx]
  | Γ, _, m, .setComp v _ e => if (m.tan v).isSome || !e.active σ m then [] else [Γ.length - 1 - v.idx]
  | Γ, _, m, .letMut (τ := τ) e rest =>
    match τ.isDiff && acts Γ.length with
    | true => rest.newActive σ acts (m.dual τ)
    | false => (if !τ.isDiff || !e.active σ m then [] else [Γ.length]) ++ rest.newActive σ acts (m.keep τ)
  | _, _, m, .ite _ t e => t.newActive σ acts m ++ e.newActive σ acts m
  | _, _, m, .forRange _ _ body => body.newActive σ acts (m.keep .int)
  | _, _, _, .store _ _ _ => []

/-! ### Work-group programs -/

variable {shared shared' : List Ty}

/-- The maps of the code of a work item inside `d` uniform loops (`stepSig`): the local index and the counters are
kept; the shared arrays come before the buffers and before the outputs. The position of the group is not a
parameter (`Expr.gid`, `Expr.gaxis`): it is the same in the derivative program. -/
def SMap.work (σ : SMap S S') (sh : VMap shared shared') (d : Nat) : SMap (stepSig S shared d) (stepSig S' shared' d) where
  params := (VMap.pre (counters d) σ.params).keep .int
  bufs := sh.append σ.bufs
  outs := sh.append σ.outs
  rules := σ.rules

/-- The maps of a uniform expression (`uniformSig`). -/
def SMap.uniform (σ : SMap S S') (d : Nat) : SMap (uniformSig S d) (uniformSig S' d) where
  params := VMap.pre (counters d) σ.params
  bufs := σ.bufs
  outs := VMap.id
  rules := σ.rules

/-- **The derivative of the synchronised part**: the same steps and loops. -/
def Prog.fwd (σ : SMap S S') (acts : Nat → Bool) (sh : VMap shared shared') :
    {d : Nat} → {Γ Γ' : List Ty} → VMap Γ Γ' → Prog S shared d Γ → Prog S' shared' d Γ'
  | _, _, _, _, .skip => .skip
  | _, _, _, m, .seq a b => .seq (a.fwd σ acts sh m) (b.fwd σ acts sh m)
  | d, _, _, m, .step s => .step (s.fwd (σ.work sh d) acts m)
  | d, Γ, _, m, .letMut (τ := τ) e rest =>
    match τ.isDiff && acts Γ.length with
    | true =>
      .letMut (e.tan (σ.work sh d) m)
        (.letMut (e.prim (σ.work sh d) (m.weaken τ)) (rest.fwd σ acts sh (m.dual τ)))
    | false => .letMut (e.prim (σ.work sh d) m) (rest.fwd σ acts sh (m.keep τ))
  | d, _, _, m, .forRange lo hi body =>
    .forRange (lo.prim (σ.uniform d) VMap.id) (hi.prim (σ.uniform d) VMap.id) (body.fwd σ acts sh m)

/-- The choice of the active private variables is closed (`Stmt.Closed`), in every step. -/
def Prog.Closed (σ : SMap S S') (acts : Nat → Bool) (sh : VMap shared shared') :
    {d : Nat} → {Γ Γ' : List Ty} → VMap Γ Γ' → Prog S shared d Γ → Bool
  | _, _, _, _, .skip => true
  | _, _, _, m, .seq a b => a.Closed σ acts sh m && b.Closed σ acts sh m
  | d, _, _, m, .step s => s.Closed (σ.work sh d) acts m
  | d, Γ, _, m, .letMut (τ := τ) e rest =>
    match τ.isDiff && acts Γ.length with
    | true => rest.Closed σ acts sh (m.dual τ)
    | false => (!τ.isDiff || !e.active (σ.work sh d) m) && rest.Closed σ acts sh (m.keep τ)
  | _, _, _, m, .forRange _ _ body => body.Closed σ acts sh m

/-- The private variables that `Prog.Closed` finds wrongly without a tangent. -/
def Prog.newActive (σ : SMap S S') (acts : Nat → Bool) (sh : VMap shared shared') :
    {d : Nat} → {Γ Γ' : List Ty} → VMap Γ Γ' → Prog S shared d Γ → List Nat
  | _, _, _, _, .skip => []
  | _, _, _, m, .seq a b => a.newActive σ acts sh m ++ b.newActive σ acts sh m
  | d, _, _, m, .step s => s.newActive (σ.work sh d) acts m
  | d, Γ, _, m, .letMut (τ := τ) e rest =>
    match τ.isDiff && acts Γ.length with
    | true => rest.newActive σ acts sh (m.dual τ)
    | false =>
      (if !τ.isDiff || !e.active (σ.work sh d) m then [] else [Γ.length]) ++ rest.newActive σ acts sh (m.keep τ)
  | _, _, _, m, .forRange _ _ body => body.newActive σ acts sh m

/-- Every position is active. -/
def allActive : Nat → Bool := fun _ => true

/-- The signature of the derivative program. -/
def Sig.fwd (S : Sig) (pa ba : Nat → Bool) : Sig :=
  { params := dualList pa S.params, bufs := dualList ba S.bufs, outs := dualList allActive S.outs }

/-- The maps of a signature to its derivative signature. -/
def SMap.ofMasks (S : Sig) (pa ba : Nat → Bool) (rules : List PrimRule := []) : SMap S (S.fwd pa ba) where
  params := VMap.ofMask pa S.params
  bufs := VMap.ofMask ba S.bufs
  outs := VMap.ofMask allActive S.outs
  rules := rules

/-- The maps of the body of a work-group program for the flags `pa` and `ba` and the rules `rules`. -/
def Kernel.amap (k : Kernel) (pa ba : List Bool) (rules : List PrimRule) :
    SMap k.sig (k.sig.fwd (maskOf pa) (maskOf ba)) :=
  SMap.ofMasks k.sig (maskOf pa) (maskOf ba) rules

/-- The active private variables found from the set `l`, in at most `fuel` rounds: a variable that is wrongly
without a tangent joins the set, until none is. -/
def Kernel.activityFrom (k : Kernel) (pa ba : List Bool) (rules : List PrimRule) : Nat → List Nat → List Nat
  | 0, l => l
  | fuel + 1, l =>
    let vs := k.body.newActive (k.amap pa ba rules) (fun i => l.contains i) (VMap.ofMask allActive k.shared) VMap.id
    if vs.isEmpty then l else k.activityFrom pa ba rules fuel (vs ++ l)

/-- **The active private variables of the program** for the flags `pa`, `ba`: the least choice that is closed
(a variable is active when something active is assigned to it), found by iteration. It is only a proposal: the
theorems ask for `Kernel.Closed` of the choice, which is checked by evaluation. -/
def Kernel.activity (k : Kernel) (pa ba : List Bool) (rules : List PrimRule) : Nat → Bool :=
  fun i => (k.activityFrom pa ba rules 64 []).contains i

/-- **The choice `acts` of the active private variables is closed** for the flags `pa`, `ba`. -/
def Kernel.Closed (k : Kernel) (pa ba : List Bool := []) (rules : List PrimRule := [])
    (acts : Nat → Bool := k.activity pa ba rules) : Bool :=
  k.body.Closed (k.amap pa ba rules) acts (VMap.ofMask allActive k.shared) VMap.id

/-- **The derivative program** of a work-group program with respect to the parameters and the buffers that the
lists `params` and `bufs` mark, by position (`false` beyond a list). A marked parameter or buffer is followed by
its tangent, and so is every output and every shared array of reals. `rules` are the derivative rules of the
primitives that the program calls (`PrimRule`); a call without a rule has the tangent zero. `acts` says which
private variables are active (by the number of variables in scope at the declaration) and get a tangent: by
default the ones the analysis finds (`Kernel.activity`). -/
def Kernel.fwd (k : Kernel) (params bufs : List Bool := []) (rules : List PrimRule := [])
    (acts : Nat → Bool := k.activity params bufs rules) : Kernel :=
  { sig := k.sig.fwd (maskOf params) (maskOf bufs)
    shared := dualList allActive k.shared
    sharedSizes := dualSizes allActive k.shared k.sharedSizes
    groupAxes := k.groupAxes
    body := k.body.fwd (k.amap params bufs rules) acts (VMap.ofMask allActive k.shared) VMap.id }

end NumLean.KernelLang
