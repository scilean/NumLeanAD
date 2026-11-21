import NumLeanADKernel.Fwd.Map

/-!
# Forward mode of work-group programs: the transformation

`WKernel.fwd k params bufs` is the derivative program of the work-group program `k` with respect to the parameters
and the buffers that the two lists of flags mark (by position; `false` beyond a list). It is a `WKernel`:

* a marked parameter or buffer of a type that carries a derivative is followed by its tangent (`dualList`), so
  `(a : real) (n : int) [x, y]` differentiated in `a` and `x` is `(a da : real) (n : int) [x, dx, y]`;
* every output of reals and every shared array of reals has a tangent (an output `[z]` is `[z, dz]`); a private
  variable of reals has one when it is active (`Expr.active`: it may depend on something that is differentiated);
* the steps, the barriers and the loops are those of `k`: a loop bound is an integer, and is not differentiated.

The transformation is total. It is the derivative under the proposition `WKernel.Smooth` (`Fwd/Smooth.lean`), which
says that the run does not meet a point where an operation has no derivative (a division by zero, `sqrt` at zero,
a comparison of equal reals, …).

**Expressions.** `Expr.prim` is the expression in the derivative program (a renaming) and `Expr.tan` is its
tangent. For an expression of a type without a derivative (`int`, `bool`, …) the tangent is never used; it is the
expression itself, or any expression of the type.

**Primitives.** The tangent of a call of a primitive is given by a rule (`PrimRule`, found by the name of the
primitive in the list `rules` of `WKernel.fwd`), so the derivative of a primitive is supplied where a program is
differentiated, not where the primitive is defined. A call without a rule has the tangent zero, which `Smooth`
accepts only when no argument carries a derivative.

Not done: the primal subexpressions are printed again in every tangent that uses them (no sharing).
-/

namespace KernelLang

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

/-- The statement assigns to the variable `v` (the whole of it or a component). -/
def Stmt.assigns : {Γ : List Ty} → Stmt S Γ → {τ : Ty} → Var Γ τ → Bool
  | _, .skip, _, _ => false
  | _, .seq a b, _, v => a.assigns v || b.assigns v
  | _, .assign u _, _, v => u.idx == v.idx
  | _, .setComp u _ _, _, v => u.idx == v.idx
  | _, .letMut _ rest, _, v => rest.assigns (.there v)
  | _, .ite _ t e, _, v => t.assigns v || e.assigns v
  | _, .forRange _ _ body, _, v => body.assigns (.there v)
  | _, .store _ _ _, _, _ => false

/-- **The derivative of a statement**: every assignment to a variable with a tangent is preceded by the assignment
to the tangent (which reads the variables before the assignment), a declaration of a type that carries a
derivative declares the tangent first, and a store to an output with a tangent is followed by the store of the
tangent. **A declared variable has a tangent only when it is active**: its initial value is active, or the rest
assigns to it. A `let` of something that is not differentiated stays one variable. -/
def Stmt.fwd (σ : SMap S S') : {Γ Γ' : List Ty} → VMap Γ Γ' → Stmt S Γ → Stmt S' Γ'
  | _, _, _, .skip => .skip
  | _, _, m, .seq a b => .seq (a.fwd σ m) (b.fwd σ m)
  | _, _, m, .assign v e =>
    match m.tan v with
    | some dv => .seq (.assign dv (e.tan σ m)) (.assign (m.prim v) (e.prim σ m))
    | none => .assign (m.prim v) (e.prim σ m)
  | _, _, m, .setComp v k e =>
    match m.tan v with
    | some dv => .seq (.setComp dv (k.prim σ m) (e.tan σ m)) (.setComp (m.prim v) (k.prim σ m) (e.prim σ m))
    | none => .setComp (m.prim v) (k.prim σ m) (e.prim σ m)
  | _, _, m, .letMut (τ := τ) e rest =>
    match τ.isDiff && (e.active σ m || rest.assigns .here) with
    | true => .letMut (e.tan σ m) (.letMut (e.prim σ (m.weaken τ)) (rest.fwd σ (m.dual τ)))
    | false => .letMut (e.prim σ m) (rest.fwd σ (m.keep τ))
  | _, _, m, .ite c t e => .ite (c.prim σ m) (t.fwd σ m) (e.fwd σ m)
  | _, _, m, .forRange lo hi body => .forRange (lo.prim σ m) (hi.prim σ m) (body.fwd σ (m.keep .int))
  | _, _, m, .store b i e =>
    match σ.outs.tan b with
    | some db => .seq (.store (σ.outs.prim b) (i.prim σ m) (e.prim σ m)) (.store db (i.prim σ m) (e.tan σ m))
    | none => .store (σ.outs.prim b) (i.prim σ m) (e.prim σ m)

/-! ### Work-group programs -/

variable {shared shared' : List Ty}

/-- The maps of the code of a work item inside `d` uniform loops (`wsig`): the local index, the group index and
the counters are kept; the shared arrays come before the buffers and before the outputs. -/
def SMap.work (σ : SMap S S') (sh : VMap shared shared') (d : Nat) : SMap (wsig S shared d) (wsig S' shared' d) where
  params := ((VMap.pre (counters d) σ.params).keep .int).keep .int
  bufs := sh.append σ.bufs
  outs := sh.append σ.outs
  rules := σ.rules

/-- The maps of a uniform expression (`usig`). -/
def SMap.uniform (σ : SMap S S') (d : Nat) : SMap (usig S d) (usig S' d) where
  params := (VMap.pre (counters d) σ.params).keep .int
  bufs := σ.bufs
  outs := VMap.id
  rules := σ.rules

/-- A step of the program assigns to the private variable `v`. -/
def WStmt.assigns : {d : Nat} → {Γ : List Ty} → WStmt S shared d Γ → {τ : Ty} → Var Γ τ → Bool
  | _, _, .skip, _, _ => false
  | _, _, .seq a b, _, v => a.assigns v || b.assigns v
  | _, _, .step s, _, v => s.assigns v
  | _, _, .letMut _ rest, _, v => rest.assigns (.there v)
  | _, _, .forRange _ _ body, _, v => body.assigns v

/-- **The derivative of the synchronised part**: the same steps and loops. -/
def WStmt.fwd (σ : SMap S S') (sh : VMap shared shared') :
    {d : Nat} → {Γ Γ' : List Ty} → VMap Γ Γ' → WStmt S shared d Γ → WStmt S' shared' d Γ'
  | _, _, _, _, .skip => .skip
  | _, _, _, m, .seq a b => .seq (a.fwd σ sh m) (b.fwd σ sh m)
  | d, _, _, m, .step s => .step (s.fwd (σ.work sh d) m)
  | d, _, _, m, .letMut (τ := τ) e rest =>
    match τ.isDiff && (e.active (σ.work sh d) m || rest.assigns .here) with
    | true =>
      .letMut (e.tan (σ.work sh d) m) (.letMut (e.prim (σ.work sh d) (m.weaken τ)) (rest.fwd σ sh (m.dual τ)))
    | false => .letMut (e.prim (σ.work sh d) m) (rest.fwd σ sh (m.keep τ))
  | d, _, _, m, .forRange lo hi body =>
    .forRange (lo.prim (σ.uniform d) VMap.id) (hi.prim (σ.uniform d) VMap.id) (body.fwd σ sh m)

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

/-- The maps of the body of a work-group program (`WKernel.asig`: the indices of the group, then the parameters)
for the flags `pa` and `ba` and the rules `rules`. -/
def WKernel.amap (k : WKernel) (pa ba : List Bool) (rules : List PrimRule) :
    SMap k.asig { k.sig.fwd (maskOf pa) (maskOf ba) with
      params := counters k.laxes.length ++ (k.sig.fwd (maskOf pa) (maskOf ba)).params } where
  params := VMap.pre (counters k.laxes.length) (VMap.ofMask (maskOf pa) k.sig.params)
  bufs := VMap.ofMask (maskOf ba) k.sig.bufs
  outs := VMap.ofMask allActive k.sig.outs
  rules := rules

/-- **The derivative program** of a work-group program with respect to the parameters and the buffers that the
lists `params` and `bufs` mark, by position (`false` beyond a list). A marked parameter or buffer is followed by
its tangent, and so is every output and every shared array of reals. `rules` are the derivative rules of the
primitives that the program calls (`PrimRule`); a call without a rule has the tangent zero. -/
def WKernel.fwd (k : WKernel) (params bufs : List Bool := []) (rules : List PrimRule := []) : WKernel :=
  { sig := k.sig.fwd (maskOf params) (maskOf bufs)
    shared := dualList allActive k.shared
    ssize := dualSizes allActive k.shared k.ssize
    laxes := k.laxes
    body := k.body.fwd (k.amap params bufs rules) (VMap.ofMask allActive k.shared) VMap.id }

end KernelLang
