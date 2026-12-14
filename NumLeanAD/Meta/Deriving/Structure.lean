/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public import NumLeanAD.Meta.Deriving.ProdEquiv
public import NumLeanAD.Rules.NumLean.SimpAttr
public meta import NumLeanAD.Meta.Tactic.DataSynth.Struct
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# `derive_ad_structure`: the AD support of a structure

```
structure Vector3 (R : Type) where (x y z : R)
derive_ad_structure Vector3 (scalar := R)

structure Particle (X : Type) where (pos vel : X)
derive_ad_structure Particle (scalar := R)
```

For a structure `S` with type parameters and fields whose types are the parameters or concrete
types, the command generates (`docs/design/autodiff.md`):

1. the Ops-tier instances `S.instAdd`, `instSub`, `instNeg`, `instZero`, `instSMul`,
   `instInhabited`, componentwise, over `[Add P]`, … for the parameters `P` that are field types
   (`[Mul R]` for a field of the scalar's type, `[SMul R P]` otherwise), with `add_def`,
   `zero_def`, `smul_def` and the `@[ops_simp]` lemmas `<field>_zero : (0 : S …).field = 0`;
2. `S.prodEquiv : ProdEquiv R (S …) (T₁ × … × Tₙ)` (all `rfl`) and from it the Mathlib tier
   `instNormedAddCommGroup`, `instNormedSpace`, `instInnerProductSpace` (`AdjointSpace` follows),
   stated over `[RCLike R]` and `[NormedAddCommGroup P] [NormedSpace R P] [Inner R P] [AdjointSpace R P]`
   for every non-scalar parameter `P` that is a field type;
3. the `@[data_synth]` rules `S.<field>.arg_self.<Rel>_simple_rule` and
   `S.mk.arg_a0…aₙ₋₁.<Rel>_comp_rule` for `HasFwdFDeriv`, `HasRevFDeriv`, `HasRevFDerivUpdate`,
   proved by `comp_rule` from the `Prod` rules and `ProdEquiv.has*_toFun`/`_invFun`.

The scalar is named explicitly, `(scalar := R)`: a parameter of `S` (`Vector3 (R : Type)`), or
a fresh name, in which case every generated declaration takes `{R : Type} [RCLike R]` (for the
Ops tier, `{R : Type}` with the `[SMul R P]` binders only). With a single parameter the scalar
may be omitted (it is that parameter). A concrete scalar (`Float64`) is not supported here.
-/

public meta section

namespace NumLeanAD.Derive

open Lean Elab Command Meta

/-- `derive_ad_structure S (scalar := R)`: make a structure usable as a variable or a value of a
differentiable program.

```
structure Particle (X : Type) where
  pos : X
  vel : X
derive_ad_structure Particle (scalar := R)

-- now `Particle (R^[3])` is a vector space over `R`, and programs over it are differentiated:
-- `revFDeriv R (fun p : Particle (R^[3]) => p.pos.dot p.vel)`
```

AD needs the type of every variable to be a vector space with an inner product (to define the
derivative and the pullback). The command gives `S` that structure by treating it as the product
of its fields, `S ≃ T₁ × … × Tₙ`:

* the arithmetic `+ - 0 •`, field by field, at the operations tier (what runs at `Float64`);
* the analysis instances (normed space, inner product space: `⟪a, b⟫ = Σ ⟪a.fᵢ, b.fᵢ⟫`) at a
  lawful real scalar;
* the AD rules of the projections `s.pos` and of the constructor `⟨p, v⟩`, so the engine
  differentiates through them.

`(scalar := R)` names the scalar: a parameter of `S` (`structure Vector3 (R : Type)`), or a fresh
name, in which case every generated declaration takes `{R : Type} [RCLike R]`. It may be omitted
when `S` has a single parameter. Fields must be the parameters or concrete types. -/
syntax (name := deriveAdStructure)
  "derive_ad_structure " ident (" (" &"scalar" " := " ident ")")? : command

/-- One field of the structure: its name, its type as syntax, and its kind. -/
structure Field where
  name : Name
  type : Term
  /-- The field's type is the scalar. -/
  isScalar : Bool
  /-- The field's type is a type parameter (its name), other than the scalar. -/
  param? : Option Name
  deriving Inhabited

/-- What the command works with: the structure, its parameters, the scalar, the fields. -/
structure Info where
  struct : Name
  params : Array Name
  scalar : Name
  scalarIsParam : Bool
  fields : Array Field

/-- The structure's parameters (all of type `Type`), the scalar, and the fields with their types
as syntax (the parameters by their names). -/
def getInfo (S : Name) (scalar? : Option Name) : TermElabM Info := do
  let some sinfo := getStructureInfo? (← getEnv) S
    | throwError "derive_ad_structure: {S} is not a structure"
  let ind ← getConstInfoInduct S
  let ctor := getStructureCtor (← getEnv) S
  let (params, fields) ← forallTelescope ctor.type fun xs _ => do
    let params := xs[:ind.numParams].toArray
    let fieldVars := xs[ind.numParams:].toArray
    for p in params do
      unless (← whnf (← inferType p)).isType do
        throwError "derive_ad_structure: the parameter {p} is not of type `Type`"
    let names ← params.mapM fun p => p.fvarId!.getUserName
    let fields ← fieldVars.mapM fun f => do
      let ty ← instantiateMVars (← inferType f)
      if ty.hasAnyFVar (fun x => fieldVars.any (·.fvarId! == x)) then
        throwError "derive_ad_structure: the field {f} depends on another field"
      let stx ← PrettyPrinter.delab ty
      let param? := params.findIdx? (· == ty) |>.map (names[·]!)
      return (← f.fvarId!.getUserName, stx, param?)
    return (names, fields)
  if fields.size < 2 then
    throwError "derive_ad_structure: {S} needs at least two fields"
  let scalar ← match scalar? with
    | some r => pure r
    | none =>
      if h : params.size = 1 then pure params[0]
      else throwError "derive_ad_structure: name the scalar, `(scalar := R)`"
  let scalarIsParam := params.contains scalar
  let fields := fields.map fun (n, ty, p?) =>
    let isScalar := p? == some scalar
    { name := n, type := ty, isScalar, param? := if isScalar then none else p? }
  return { struct := S, params, scalar, scalarIsParam, fields }

/-- The parameters that are field types other than the scalar, each once. -/
def Info.fieldParams (i : Info) : Array Name :=
  i.fields.foldl (init := #[]) fun acc f =>
    match f.param? with
    | some p => if acc.contains p then acc else acc.push p
    | none => acc

/-- Whether a field has the scalar's type. -/
def Info.hasScalarField (i : Info) : Bool := i.fields.any (·.isScalar)

/-- Binders `{P : Type}` for the parameters. -/
def Info.paramBinders (i : Info) : CommandElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) :=
  i.params.mapM fun p => `(bracketedBinder| {$(mkIdent p) : Type})

/-- The type `S P₁ … Pₖ`. -/
def Info.selfType (i : Info) : CommandElabM Term :=
  let S := mkIdent ((privateToUserName? i.struct).getD i.struct)
  `($S $(i.params.map fun p => (mkIdent p : Term))*)

/-- The scalar as a term. -/
def Info.scalarTerm (i : Info) : Ident := mkIdent i.scalar

/-- `{R : Type}` when the scalar is fresh. -/
def Info.freshScalarBinders (i : Info) :
    CommandElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  if i.scalarIsParam then return #[] else return #[← `(bracketedBinder| {$(i.scalarTerm) : Type})]

/-- The Ops-tier binders of a class `C` on the parameters that are field types (the scalar
included when it is one of them). -/
def Info.opsBinders (i : Info) (C : Term) :
    CommandElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let mut bs := #[]
  if i.scalarIsParam && i.hasScalarField then
    bs := bs.push (← `(bracketedBinder| [$C $(i.scalarTerm)]))
  for p in i.fieldParams do
    bs := bs.push (← `(bracketedBinder| [$C $(mkIdent p)]))
  return bs

/-- The Ops-tier binders of `SMul`: `[Mul R]` for a scalar field, `[SMul R P]` for a field of
parameter type `P`. -/
def Info.smulBinders (i : Info) : CommandElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let mut bs ← i.freshScalarBinders
  if i.scalarIsParam && i.hasScalarField then
    bs := bs.push (← `(bracketedBinder| [Mul $(i.scalarTerm)]))
  for p in i.fieldParams do
    bs := bs.push (← `(bracketedBinder| [SMul $(i.scalarTerm) $(mkIdent p)]))
  return bs

/-- The Mathlib-tier binders: `[RCLike R]` and the four classes of each non-scalar parameter
that is a field type. -/
def Info.mathlibBinders (i : Info) :
    CommandElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let R := i.scalarTerm
  let mut bs ← i.freshScalarBinders
  bs := bs.push (← `(bracketedBinder| [RCLike $R]))
  for p in i.fieldParams do
    let P := mkIdent p
    bs := bs.push (← `(bracketedBinder| [NormedAddCommGroup $P]))
    bs := bs.push (← `(bracketedBinder| [NormedSpace $R $P]))
    bs := bs.push (← `(bracketedBinder| [Inner $R $P]))
    bs := bs.push (← `(bracketedBinder| [NumLean.AdjointSpace $R $P]))
  return bs

/-- `_root_.S.n`: a generated name, absolute (the command may run inside a namespace) and
without the private prefix of `S` (a structure of a `module` outside a `public section`; the
generated declarations are then private as well). -/
def Info.nm (i : Info) (n : Name) : Ident :=
  mkIdent (`_root_ ++ ((privateToUserName? i.struct).getD i.struct) ++ n)

/-- `(S.prodEquiv : ProdEquiv R (S …) _)`: the equivalence with its scalar fixed by an ascription
(the scalar is not determined by the structure's type when it is fresh). -/
def Info.prodEquivApp (i : Info) : CommandElabM Term := do
  `(($(i.nm `prodEquiv) : ProdEquiv $(i.scalarTerm) $(← i.selfType) _))

/-- `v.field` as the projection function applied. -/
def Info.proj (i : Info) (f : Field) (v : Term) : CommandElabM Term :=
  `($(i.nm f.name) $v)

/-- `⟨a₁, …, aₙ⟩`. -/
def lit (args : Array Term) : CommandElabM Term := `(⟨$args,*⟩)

/-- `T₁ × … × Tₙ`, right-nested. -/
def Info.prodType (i : Info) : CommandElabM Term := do
  let tys := i.fields.map (·.type)
  tys.foldrM (init := tys.back!) (start := tys.size - 1) fun t acc => `($t × $acc)

/-- `p.2.….2.1` (or `.2` for the last field): the `k`-th component of the right-nested
product. -/
def prodProj (p : Term) (k n : Nat) : CommandElabM Term := do
  let mut t := p
  for _ in [0:k] do
    t ← `(Prod.snd $t)
  if k + 1 < n then `(Prod.fst $t) else pure t

/-- `<Rel>_<kind>`, the last component of a rule's name. -/
def ruleName (rel : Name) (kind : String) : Name :=
  Name.mkSimple (rel.lastComponentAsString ++ "_" ++ kind)

/-- The `simple` rule of the `k`-th component of a right-nested product of `n`, composed from
the `Prod` rules: `Rel ∈ {HasFwdFDeriv, HasRevFDeriv}`. -/
def prodProjRule (rel : Name) (k n : Nat) : CommandElabM Term := do
  let suffix := ruleName rel (if rel == ``HasFwdFDeriv then "proj_rule" else "simple_rule")
  let fst := mkIdent (`Prod.fst.arg_self ++ suffix)
  let snd := mkIdent (`Prod.snd.arg_self ++ suffix)
  let comp := mkIdent (rel ++ `comp_rule)
  -- the chain, outermost first: `fst` (unless last) after `k` times `snd`
  let mut chain : Array Term := #[]
  if k + 1 < n then chain := chain.push fst
  for _ in [0:k] do chain := chain.push snd
  let mut r := chain.back!
  for j in [1:chain.size] do
    let outer := chain[chain.size - 1 - j]!
    r ← if rel == ``HasFwdFDeriv then `($comp $outer $r) else `($comp _ _ $r $outer)
  return r

/-- `comp_rule` of `f ∘ g` from the rules of `f` (`hf`) and `g` (`hg`). -/
def compRule (rel : Name) (hf hg : Term) : CommandElabM Term :=
  let comp := mkIdent (rel ++ `comp_rule)
  if rel == ``HasFwdFDeriv then `($comp $hf $hg) else `($comp _ _ $hg $hf)

/-- The Ops-tier declarations. -/
def emitOps (i : Info) : CommandElabM Unit := do
  let self ← i.selfType
  let pbs ← i.paramBinders
  let a := mkIdent `a
  let b := mkIdent `b
  let c := mkIdent `c
  let R := i.scalarTerm
  let binop (op : Term → Term → CommandElabM Term) := do
    let args ← i.fields.mapM fun f => do op (← i.proj f a) (← i.proj f b)
    lit args
  let addLit ← binop fun x y => `($x + $y)
  let subLit ← binop fun x y => `($x - $y)
  let negLit ← lit (← i.fields.mapM fun f => do `(-$(← i.proj f a)))
  let zeroLit ← lit (← i.fields.mapM fun _ => `((0 : _)))
  let smulLit ← lit (← i.fields.mapM fun f => do
    let v ← i.proj f a
    if f.isScalar then `($c * $v) else `($c • $v))
  let dfltLit ← lit (← i.fields.mapM fun _ => `(default))
  let addBs ← i.opsBinders (← `(Add))
  let subBs ← i.opsBinders (← `(Sub))
  let negBs ← i.opsBinders (← `(Neg))
  let zeroBs ← i.opsBinders (← `(Zero))
  let inhBs ← i.opsBinders (← `(Inhabited))
  let smulBs ← i.smulBinders
  elabCommand (← `(instance $(i.nm `instAdd):ident $pbs* $addBs* : Add $self :=
    ⟨fun $a $b => $addLit⟩))
  elabCommand (← `(instance $(i.nm `instSub):ident $pbs* $subBs* : Sub $self :=
    ⟨fun $a $b => $subLit⟩))
  elabCommand (← `(instance $(i.nm `instNeg):ident $pbs* $negBs* : Neg $self :=
    ⟨fun $a => $negLit⟩))
  elabCommand (← `(instance $(i.nm `instZero):ident $pbs* $zeroBs* : Zero $self := ⟨$zeroLit⟩))
  elabCommand (← `(instance $(i.nm `instSMul):ident $pbs* $smulBs* : SMul $R $self :=
    ⟨fun $c $a => $smulLit⟩))
  elabCommand (← `(instance $(i.nm `instInhabited):ident $pbs* $inhBs* : Inhabited $self :=
    ⟨$dfltLit⟩))
  elabCommand (← `(theorem $(i.nm `add_def):ident $pbs* $addBs* ($a $b : $self) :
    $a + $b = $addLit := rfl))
  elabCommand (← `(theorem $(i.nm `zero_def):ident $pbs* $zeroBs* : (0 : $self) = $zeroLit := rfl))
  elabCommand (← `(theorem $(i.nm `smul_def):ident $pbs* $smulBs* ($c : $R) ($a : $self) :
    $c • $a = $smulLit := rfl))
  for f in i.fields do
    let nm := i.nm (Name.mkSimple (f.name.toString ++ "_zero"))
    elabCommand (← `(@[ops_simp] theorem $nm:ident $pbs* $zeroBs* :
      $(← i.proj f (← `((0 : $self)))) = 0 := rfl))

/-- The equivalence with the product and the Mathlib-tier instances. The equivalence is built here
(projections out, the anonymous constructor back, every law by `rfl`) rather than taken from
NumLean's `ensureProxyEquivExposed`, whose structure path packs as `Sigma` whatever the configured
proxy (a NumLean gap); the AD rules need the product. -/
def emitMathlib (i : Info) : CommandElabM Unit := do
  let self ← i.selfType
  let bs := (← i.paramBinders) ++ (← i.mathlibBinders)
  let R := i.scalarTerm
  let prod ← i.prodType
  let v := mkIdent `v
  let p := mkIdent `p
  let n := i.fields.size
  let toFun ← i.fields.foldrM (init := ← i.proj i.fields.back! v) (start := n - 1)
    fun f acc => do `(($(← i.proj f v), $acc))
  let invFun ← lit (← (Array.range n).mapM fun k => prodProj p k n)
  let pe := i.nm `prodEquiv
  elabCommand (← `(def $pe:ident $bs* : ProdEquiv $R $self $prod where
    toFun := fun $v => $toFun
    invFun := fun $p => $invFun
    left_inv _ := rfl
    right_inv _ := rfl
    map_add _ _ := rfl
    map_zero := rfl
    map_neg _ := rfl
    map_sub _ _ := rfl
    map_smul _ _ := rfl))
  let peApp ← i.prodEquivApp
  elabCommand (← `(noncomputable instance $(i.nm `instNormedAddCommGroup):ident $bs* :
    NormedAddCommGroup $self := ProdEquiv.normedAddCommGroup $peApp))
  elabCommand (← `(noncomputable instance $(i.nm `instNormedSpace):ident $bs* :
    NormedSpace $R $self := ProdEquiv.normedSpace $peApp))
  elabCommand (← `(noncomputable instance $(i.nm `instInnerProductSpace):ident $bs* :
    InnerProductSpace $R $self := ProdEquiv.innerProductSpace $peApp))

/-- The rules of the projections. -/
def emitProjRules (i : Info) : CommandElabM Unit := do
  let self ← i.selfType
  let bs := (← i.paramBinders) ++ (← i.mathlibBinders)
  let R := i.scalarTerm
  let pe ← i.prodEquivApp
  let v := mkIdent `v
  let dv := mkIdent `dv
  let dr := mkIdent `dr
  let n := i.fields.size
  for h : k in [0:n] do
    let f := i.fields[k]
    let pv ← i.proj f v
    let pdv ← i.proj f dv
    let name (rel : Name) := i.nm (f.name ++ `arg_self ++ ruleName rel "simple_rule")
    -- forward
    let fwdOut ← `(fun $v $dv => ($pv, $pdv))
    let fwdPrf ← `(hasFwdFDeriv_from_hasFwdFDeriv
      $(← compRule ``HasFwdFDeriv (← prodProjRule ``HasFwdFDeriv k n)
        (← `(ProdEquiv.hasFwdFDeriv_toFun $pe))) rfl)
    elabCommand (← `(@[data_synth] theorem $(name ``HasFwdFDeriv):ident $bs* :
      HasFwdFDeriv $R (fun $v : $self => $pv) $fwdOut := $fwdPrf))
    -- reverse: the one-hot
    let oneHot ← lit (← (Array.range n).mapM fun j =>
      if j == k then pure (dr : Term) else `((0 : _)))
    let revOut ← `(fun $v => ($pv, fun $dr => $oneHot))
    let revPrf ← `(hasRevFDeriv_from_hasRevFDeriv
      $(← compRule ``HasRevFDeriv (← prodProjRule ``HasRevFDeriv k n)
        (← `(ProdEquiv.hasRevFDeriv_toFun $pe))) rfl)
    elabCommand (← `(@[data_synth] theorem $(name ``HasRevFDeriv):ident $bs* :
      HasRevFDeriv $R (fun $v : $self => $pv) $revOut := $revPrf))
    -- update: the field written
    let upd ← lit (← i.fields.mapIdxM fun j g => do
      let g ← i.proj g dv
      if j == k then `($g + $dr) else pure g)
    let updOut ← `(fun $v => ($pv, fun $dr $dv => $upd))
    let updPrf ← `(hasRevFDerivUpdate_of_hasRevFDeriv $(name ``HasRevFDeriv) (fun _ => rfl)
      (fun _ _ _ => by simp only [$(i.nm `add_def):ident, add_zero]))
    elabCommand (← `(@[data_synth] theorem $(name ``HasRevFDerivUpdate):ident $bs* :
      HasRevFDerivUpdate $R (fun $v : $self => $pv) $updOut := $updPrf))

/-- The engine sees through the structure (`Meta/Tactic/DataSynth/Struct.lean`): the structure
registered, and per field its lens, transported from the product's along the equivalence, and from it
the restriction and the lens step the engine finds by name (`HasRevFDerivUpdate.restrict.<proj>`,
`Lens.step.<proj>`). A read of an entry of a field writes that entry of the field's cotangent. -/
def emitStructLemmas (i : Info) : CommandElabM Unit := do
  let self ← i.selfType
  let R := i.scalarTerm
  let W := mkIdent `W
  let bs := (← i.paramBinders) ++ (← i.mathlibBinders) ++ #[← `(bracketedBinder| {$W : Type}),
    ← `(bracketedBinder| [NormedAddCommGroup $W]), ← `(bracketedBinder| [NormedSpace $R $W]),
    ← `(bracketedBinder| [Inner $R $W]), ← `(bracketedBinder| [NumLean.AdjointSpace $R $W])]
  let bs₀ := (← i.paramBinders) ++ (← i.mathlibBinders)
  let pe ← i.prodEquivApp
  let (v, a, g, g', hg, h, s₀, dw, dg, dv, w) := (mkIdent `v, mkIdent `a, mkIdent `g, mkIdent `g',
    mkIdent `hg, mkIdent `h, mkIdent `s, mkIdent `dw, mkIdent `dg, mkIdent `dv, mkIdent `w)
  let n := i.fields.size
  for h' : k in [0:n] do
    let f := i.fields[k]
    let pv ← i.proj f v
    -- the structure with the field `k` replaced, the others read off `base`
    let withField (base : Ident) (val : Term) : CommandElabM Term := do
      lit (← i.fields.mapIdxM fun j fj => if j == k then pure val else i.proj fj base)
    -- the product's lens of the entry `k`
    let mut pl : Term ← `(Lens.self $R _)
    if k + 1 < n then pl ← `(Lens.fst $pl _)
    for _ in [0:k] do pl ← `(Lens.snd $pl _)
    let lensName := i.nm (f.name ++ `lens)
    let setOut ← withField v a
    elabCommand (← `(theorem $lensName:ident $bs₀* :
        Lens $R (fun $v : $self => $pv) (fun $a $v => $setOut) :=
      ProdEquiv.lens $pe $pl))
    let proj := i.struct ++ f.name
    let rname := mkIdent (DataSynth.structLemmaName `_root_.NumLeanAD.HasRevFDerivUpdate.restrict proj)
    let upd ← withField dv (← `($dg $dw $(← i.proj f dv)))
    elabCommand (← `(theorem $rname:ident $bs* {F : Type} [NormedAddCommGroup F] [NormedSpace $R F]
        [Inner $R F] [NumLean.AdjointSpace $R F] ($g : _ → F) {$g':ident} ($hg : HasRevFDerivUpdate $R $g $g') :
        HasRevFDerivUpdate $R (fun $v : $self => $g $pv)
          (fun $v => let' ($w, $dg) := $g' $pv; ($w, fun $dw $dv => $upd)) :=
      HasRevFDerivUpdate.restrictLens $lensName $g $hg))
    let sname := mkIdent (DataSynth.structLemmaName `_root_.NumLeanAD.Lens.step proj)
    let stepOut ← withField v (← `($s₀ $a $pv))
    elabCommand (← `(theorem $sname:ident $bs* {$g $s₀ : _} ($h : Lens $R $g $s₀) :
        Lens $R (fun $v : $self => ($g : _ → $W) $pv) (fun $a $v => $stepOut) :=
      Lens.compose $lensName $h))
  elabCommand (← `(attribute [data_synth_struct] $(mkIdent i.struct):ident))

/-- The rules of the constructor. -/
def emitCtorRules (i : Info) : CommandElabM Unit := do
  let R := i.scalarTerm
  let W := mkIdent `W
  let bs := (← i.paramBinders) ++ (← i.mathlibBinders) ++ #[← `(bracketedBinder| {$W : Type}),
    ← `(bracketedBinder| [NormedAddCommGroup $W]), ← `(bracketedBinder| [NormedSpace $R $W]),
    ← `(bracketedBinder| [Inner $R $W]), ← `(bracketedBinder| [NumLean.AdjointSpace $R $W])]
  let pe ← i.prodEquivApp
  let n := i.fields.size
  let w := mkIdent `w
  let dw := mkIdent `dw
  let dv := mkIdent `dv
  let fs := (Array.range n).map fun k => mkIdent (Name.mkSimple s!"f{k}")
  let fs' := (Array.range n).map fun k => mkIdent (Name.mkSimple s!"f{k}'")
  let hfs := (Array.range n).map fun k => mkIdent (Name.mkSimple s!"hf{k}")
  let ys := (Array.range n).map fun k => mkIdent (Name.mkSimple s!"y{k}")
  let dys := (Array.range n).map fun k => mkIdent (Name.mkSimple s!"dy{k}")
  let fnBinders ← (Array.range n).mapM fun k =>
    `(bracketedBinder| ($((fs[k]! : Ident)) : $W → $(i.fields[k]!.type)))
  let outBinders ← (Array.range n).mapM fun k => `(bracketedBinder| {$((fs'[k]! : Ident))})
  let args := (Array.range n).map fun k => `($((fs[k]! : Ident)) $w)
  let body ← `($(i.nm `mk) $(← args.mapM id)*)
  let argSuffix := String.join ((List.range n).map fun k => s!"a{k}")
  let name (rel : Name) :=
    i.nm (`mk ++ Name.mkSimple ("arg_" ++ argSuffix) ++ ruleName rel "comp_rule")
  let premise (rel : Name) (k : Nat) :=
    let (h, f, f') : Ident × Ident × Ident := (hfs[k]!, fs[k]!, fs'[k]!)
    `(bracketedBinder| ($h : $(mkIdent rel) $R $f $f'))
  -- the nested `Prod.mk` rule over the premises `h₀ … hₙ₋₁`
  let nest (mkRule : Nat → Term → Term → CommandElabM Term) : CommandElabM Term := do
    let mut r : Term := hfs.back!
    for j in [1:n] do
      let k := n - 1 - j
      r ← mkRule k hfs[k]! r
    return r
  -- forward
  let fwdPrem ← (Array.range n).mapM (premise ``HasFwdFDeriv)
  let fwdBody ← (Array.range n).foldrM (init := ← `(($(← lit ys), $(← lit dys))))
    fun k acc => do
      let (y, dy, f') : Ident × Ident × Ident := (ys[k]!, dys[k]!, fs'[k]!)
      `(let' ($y, $dy) := $f' $w $dw; $acc)
  let fwdOut ← `(fun $w $dw => $fwdBody)
  let fwdInner ← nest fun _ h r => `(Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule $h $r)
  let fwdPrf ← `(hasFwdFDeriv_from_hasFwdFDeriv
    (HasFwdFDeriv.comp_rule (f := ($pe).invFun) (ProdEquiv.hasFwdFDeriv_invFun $pe)
      $fwdInner) rfl)
  elabCommand (← `(@[data_synth] theorem $(name ``HasFwdFDeriv):ident $bs* $fnBinders* $outBinders*
    $fwdPrem* : HasFwdFDeriv $R (fun $w => $body) $fwdOut := $fwdPrf))
  -- reverse: the first premise plain, the others update
  let revPrem ← (Array.range n).mapM fun k =>
    premise (if k == 0 then ``HasRevFDeriv else ``HasRevFDerivUpdate) k
  let revPull ← (Array.range n).foldrM (init := dw) fun k acc => do
    let dvk ← i.proj i.fields[k]! dv
    let dy : Ident := dys[k]!
    if k == 0 then `(let $dw := $dy $dvk; $acc) else `(let $dw := $dy $dvk $dw; $acc)
  let revBody ← (Array.range n).foldrM (init := ← `(($(← lit ys), fun $dv => $revPull)))
    fun k acc => do
      let (y, dy, f') : Ident × Ident × Ident := (ys[k]!, dys[k]!, fs'[k]!)
      `(let' ($y, $dy) := $f' $w; $acc)
  let revOut ← `(fun $w => $revBody)
  let revInner ← nest fun k h r =>
    if k == 0 then `(Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule _ _ $h $r)
    else `(Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule _ _ $h $r)
  let revPrf ← `(hasRevFDeriv_from_hasRevFDeriv
    (HasRevFDeriv.comp_rule _ (($pe).invFun) $revInner (ProdEquiv.hasRevFDeriv_invFun $pe))
    rfl)
  elabCommand (← `(@[data_synth] theorem $(name ``HasRevFDeriv):ident $bs* $fnBinders* $outBinders*
    $revPrem* : HasRevFDeriv $R (fun $w => $body) $revOut := $revPrf))
  -- update
  let updPrem ← (Array.range n).mapM (premise ``HasRevFDerivUpdate)
  let updPull ← (Array.range n).foldrM (init := dw) fun k acc => do
    let dvk ← i.proj i.fields[k]! dv
    `(let $dw := $((dys[k]! : Ident)) $dvk $dw; $acc)
  let updBody ← (Array.range n).foldrM (init := ← `(($(← lit ys), fun $dv $dw => $updPull)))
    fun k acc => do
      let (y, dy, f') : Ident × Ident × Ident := (ys[k]!, dys[k]!, fs'[k]!)
      `(let' ($y, $dy) := $f' $w; $acc)
  let updOut ← `(fun $w => $updBody)
  let updInner ← nest fun _ h r => `(Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule _ _ $h $r)
  let updPrf ← `(hasRevFDerivUpdate_from_hasRevFDerivUpdate
    (HasRevFDerivUpdate.comp_rule _ (($pe).invFun) $updInner
      (ProdEquiv.hasRevFDeriv_invFun $pe)) rfl)
  elabCommand (← `(@[data_synth] theorem $(name ``HasRevFDerivUpdate):ident $bs* $fnBinders*
    $outBinders* $updPrem* : HasRevFDerivUpdate $R (fun $w => $body) $updOut := $updPrf))

@[command_elab deriveAdStructure] def elabDeriveAdStructure : CommandElab := fun stx => do
  match stx with
  | `(derive_ad_structure $S:ident $[(scalar := $R?)]?) =>
    let S ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo S
    let i ← liftTermElabM <| getInfo S (R?.map (·.getId))
    emitOps i
    emitMathlib i
    emitProjRules i
    emitCtorRules i
    emitStructLemmas i
  | _ => throwUnsupportedSyntax

end NumLeanAD.Derive
