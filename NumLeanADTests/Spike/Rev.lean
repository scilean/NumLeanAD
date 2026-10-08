module

public import Lean
public import NumLeanADTests.Spike.Packing
import NumLeanAD

/-!
# Phase 4 spike: reverse mode over packed contexts

Same input class as `Packing` (`fun x : ℝ => let y₁ := a₁ ⊙ b₁; …; let yₙ := aₙ ⊙ bₙ; yₚ`), through
`HasRevFDerivUpdate.let_rule`, whose continuation is differentiated over the packed context `Y × X`.
The proof is a telescope from `k = n` down to `0` of `Fₖ : T (ctx k) → ℝ` (the body after `k`
lets as a function of its context), its output `Fₖ'` and `hₖ : HasRevFDerivUpdate ℝ Fₖ Fₖ'`, with
the operator of each binding (`Gₖ`, `Gₖ'`, `hGₖ`) bound beside it. Every declaration is a `let`
(`have` for a proof) except the continuations `Fₖ`, `k < n`, which are opaque binders
`(fun Fₖ (dFₖ : Fₖ = valueₖ) => …) valueₖ (Eq.refl valueₖ)` with `valueₖ` the let rule's conclusion
function and `hₖ` the let rule's instance transported along `dFₖ` by `Eq.mpr (congrArg _ dFₖ)`.
The kernel substitutes let values (`infer_let`), so a let-bound `Fₖ` is a lambda at the head of
`Fₖ c` and `whnf_core` reduces the chain of continuations to the bottom at every level (the
planner's kernel-only probe of this shape: 26 / 139 / 980 / 7367 ms at n = 16 / 32 / 64 / 128 and a
timeout at 256, against 9 / 16 / 37 / 86 ms and then 624 / 1381 / 4699 ms at n = 256 / 512 / 1024
with the opaque binders); a lambda-bound `Fₖ` cannot be unfolded, the application is checked
syntactically (`Eq.refl valueₖ : valueₖ = valueₖ` against the binder type with `Fₖ := valueₖ`),
and the let rule's continuation check is one eta expansion and one structure eta. Two context
shapes: full (`restrict := false`, every variable in scope, `ctx k = #[k, …, 0]`; `h_{k+1}` is the
let rule's continuation premise directly, the kernel identifying `fun yc => f yc.1 yc.2` with the
opaque `F_{k+1}` by eta) and proj (`restrict := true`, only the variables the rest of the program uses;
where the shapes differ, `F_{k+1}` is lifted to `ℝ × T (ctx k)` by `HasRevFDerivUpdate.proj_rule`,
one more declaration `F''_{k+1}` with its `h''`). The root is `HasRevFDerivUpdate.toHasRevFDeriv h₀ : HasRevFDeriv ℝ F₀ out₀`, transported to
the statement by `Eq.mp (congrArg₂ (HasRevFDeriv ℝ) hf (Eq.refl out₀))` with `hf : F₀ = f` proved
under `funext fun x =>` by a telescope of the source lets, the context tuples `lₖ` and
`eₖ : Fₖ lₖ = yₚ`, each `eₖ` derived from `congrFun dFₖ lₖ` (one beta, zeta and two betas), the
operator's `Eq.refl y_{k+1} : Gₖ lₖ = y_{k+1}` (one unfolding of `Gₖ`, projections of the explicit
tuple) and `e_{k+1}`, so no continuation is ever unfolded; the output side, `out₀` against
`rawOut`, is left to the kernel; `rawOut` is the un-normalized
output with every rule output substituted in place, the emitter's input in the next steps. All
terms are built with explicit de Bruijn indices and `mkAppN`: no unification and no instance
synthesis per binding. The full candidate's raw output is quadratic on the let chain (`x` is at
depth `k`, 8 lets per projection of its chain); the proj candidate's is linear.
-/

namespace NumLeanADTests.Spike.Rev

open Lean Meta Packing

/-- `fun T i₁ i₂ i₃ => inst` for the three instances of `ℝ × T`, from instance synthesis on a
free `T`, once per call. -/
public def prodInsts3 (R : Expr) : MetaM (Expr × Expr × Expr) :=
  withLocalDeclD `T (mkSort 1) fun T => do
  withLocalDeclD `i₁ (← mkAppOptM ``NormedAddCommGroup #[T]) fun i₁ => do
  withLocalDeclD `i₂ (← mkAppOptM ``NormedSpace #[R, T, none, none]) fun i₂ => do
  withLocalDeclD `i₃ (← mkAppOptM ``AdjointSpace #[R, T, none, none, none]) fun i₃ => do
    let P ← mkAppM ``Prod #[R, T]
    let a ← synthInstance (← mkAppOptM ``NormedAddCommGroup #[P])
    let b ← synthInstance (← mkAppOptM ``NormedSpace #[R, P, none, none])
    let c ← synthInstance (← mkAppOptM ``AdjointSpace #[R, P, none, none, none])
    let vs := #[T, i₁, i₂, i₃]
    return (← mkLambdaFVars vs a, ← mkLambdaFVars vs b, ← mkLambdaFVars vs c)

/-- A context shape: the positions (`0` is `x`, `j` is `yⱼ`) from the outer `Prod` component
inward, so that `T ctx = ℝ × T ctx.tail` and the last entry is the innermost. -/
public abbrev Ctx := Array Nat

/-- The index of position `j` in `ctx`. -/
public def Ctx.idx (ctx : Ctx) (j : Nat) : Nat := (ctx.findIdx? (· == j)).getD 0

/-- `ctx 0 … ctx n`. Full: `ctx k = #[k, …, 0]`. Restricted: the positions the body after `k` lets
uses, decreasing, with `ctx 0 = #[0]`, `ctx n = #[p]` and `ctx (k+1) ⊆ {k+1} ∪ ctx k`. -/
public def shapes (bs : Array Binding) (p : Nat) (restrict : Bool) : Array Ctx := Id.run do
  let n := bs.size
  unless restrict do return (Array.range (n + 1)).map fun k => (Array.range (k + 1)).reverse
  -- backwards: `live k = (live (k+1) \ {k+1}) ∪ operands of let k+1`
  let mut ctxs : Array Ctx := Array.replicate (n + 1) #[]
  let mut live : Array Bool := (Array.replicate (n + 1) false).set! p true
  for i in [0:n+1] do
    let k := n - i
    if k < n then live := live.set! (k + 1) false |>.set! bs[k]!.a true |>.set! bs[k]!.b true
    ctxs := ctxs.set! k (if k == 0 then #[0] else (Array.range (k + 1)).reverse.filter (live[·]!))
  return ctxs

/-- The rules at universe level zero, the context types and their instances: `T[m]` is the
context type with `m + 1` components (`T[0] = ℝ`, `T[m+1] = ℝ × T[m]`) with its three instances;
`projTy` is the type of `proj_rule`, for the type of its `hp₁` argument; `zero` is `(0 : ℝ)`. -/
public structure Env where
  (R rc nagR nsR adjR : Expr)
  (T nag ns adj : Array Expr)
  (idR compR letR projR convR fstR sndR mulR addR : Rule)
  (projTy : Expr)
  /-- The scalar `0`, `+` and `conj y • dy` exactly as the rules state them at `ℝ`: the let rule's
  `(0, dx)`, the id rule's `dx' + dx` (its head `@HAdd.hAdd ℝ ℝ ℝ _`), and the `HMul` rule's
  `dy₁ := conj y • dy`, `dy₂ := conj z • dy` as templates with `#1` the operand and `#0` `dy`;
  `mulOp`, `addOp` are the heads of the `HMul`/`HAdd` rules' primal `y * z`, `y + z`. -/
  (zero addH smul₁ smul₂ mulOp addOp : Expr)

/-- `@OfNat.ofNat _ 0 _`. -/
public def isZero (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).rawNatLit? == some 0

/-- A variable, a literal or a numeral, as `Oracle.isAtom`. -/
public def isAtom (e : Expr) : Bool :=
  match e with
  | .fvar _ | .bvar _ | .lit _ => true
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit _)) _ => true
  | _ => false

/-- The value of the first `let` named `nm` in `e` with the names of its enclosing binders,
outermost first. -/
partial def findLet (e : Expr) (nm : Name) (stack : Array Name := #[]) :
    Option (Expr × Array Name) :=
  match e with
  | .letE n t v b _ => if n == nm then some (v, stack) else
      findLet t nm stack <|> findLet v nm stack <|> findLet b nm (stack.push n)
  | .lam n t b _ | .forallE n t b _ => findLet t nm stack <|> findLet b nm (stack.push n)
  | .app f a => findLet f nm stack <|> findLet a nm stack
  | .mdata _ e | .proj _ _ e => findLet e nm stack
  | _ => none

/-- The value of the `let` named `nm` in a rule output as a template over the binders `y` (`#1`)
and `dy` (`#0`); it must mention no other binder. -/
def template (o : Expr) (nm y : Name) : MetaM Expr := do
  let some (v, stack) := findLet o nm | throwError "rev: no `let {nm}` in{indentExpr o}"
  let ms := (Array.range stack.size).map fun i => mkFVar ⟨.num `revTmpl i⟩
  let some iy := stack.findIdx? (· == y) | throwError "rev: no binder {y}"
  let some idy := stack.findIdx? (· == `dy) | throwError "rev: no binder dy"
  let t := (v.instantiateRev ms).abstract #[ms[iy]!, ms[idy]!]
  if t.hasFVar then throwError "rev: `let {nm}` mentions other binders:{indentExpr v}"
  return t

/-- `@HasRevFDeriv ℝ _ ℝ _ _ _ ℝ _ _ _ f` with its instances synthesized, as `Bench.mkPre`. -/
public def realPre (f : Expr) : MetaM Expr := do
  let R := mkConst ``Real
  mkAppOptM ``NumLeanAD.HasRevFDeriv #[R, none, R, none, none, none, R, none, none, none, f]

/-- The environment for contexts of up to `n + 1` components; the level-1 instances are taken
from `pre` (`K`, `RCLike K` and the three instances of `X`; reverse `pre` has eleven arguments). -/
public def mkEnv (pre : Expr) (n : Nat) : MetaM Env := do
  let R := pre.getArg! 0
  let (nagB, nsB, adjB) ← prodInsts3 R
  let mut T := #[R]
  let mut nag := #[pre.getArg! 3]
  let mut ns := #[pre.getArg! 4]
  let mut adj := #[pre.getArg! 5]
  for k in [0:n] do
    let vs := #[T[k]!, nag[k]!, ns[k]!, adj[k]!]
    T := T.push (mkApp2 (prodConst ``Prod) R T[k]!)
    nag := nag.push (nagB.beta vs)
    ns := ns.push (nsB.beta vs)
    adj := adj.push (adjB.beta vs)
  let ci ← getConstInfo ``NumLeanAD.HasRevFDerivUpdate.proj_rule
  let rc := pre.getArg! 1
  let XR := #[R, nag[0]!, ns[0]!, adj[0]!]
  let idR ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.id_rule
  let letR ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.let_rule
  let mulR ← Rule.mk' ``HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule
  let dummy := mkConst `NumLeanADTests.Spike.Rev.unused
  let letOut := letR.concl.appArg!.instantiateRev
    (#[R, rc] ++ XR ++ XR ++ XR ++ Array.replicate 6 dummy)
  let some zero := letOut.find? isZero | throwError "rev: no zero in the let rule's output"
  let idOut := (idR.app (#[R, rc] ++ XR)).2
  let addH := idOut.bindingBody!.getArg! 3 |>.bindingBody!.bindingBody!.appFn!.appFn!
  let mulOut := (mulR.app (#[R, rc] ++ XR ++ Array.replicate 6 dummy)).2
  let addR ← Rule.mk' ``HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule
  let addOut := (addR.app (#[R, rc] ++ XR ++ XR ++ Array.replicate 6 dummy)).2
  -- the primal `y * z` / `y + z`: the first component of the output pair, under the lets
  let primal := fun (o : Expr) => Id.run do
    let mut e := o.bindingBody!
    while e.isLet do e := e.letBody!
    return (e.getArg! 2).appFn!.appFn!
  return {
    R := R, rc := rc, nagR := nag[0]!, nsR := ns[0]!, adjR := adj[0]!,
    T := T, nag := nag, ns := ns, adj := adj,
    idR := idR, letR := letR, mulR := mulR,
    compR := ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.comp_rule,
    projR := ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.proj_rule,
    convR := ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.toHasRevFDeriv,
    fstR := ← Rule.mk' ``Prod.fst.arg_self.HasRevFDeriv_simple_rule,
    sndR := ← Rule.mk' ``Prod.snd.arg_self.HasRevFDeriv_simple_rule,
    addR := addR,
    projTy := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero),
    zero := zero, addH := addH,
    smul₁ := ← template mulOut `dy₁ `y, smul₂ := ← template mulOut `dy₂ `z,
    mulOp := primal mulOut, addOp := primal addOut }

/-- `T[s-1]` with its three instances: the type of a context of `s` entries. -/
public def Env.X (E : Env) (s : Nat) : Array Expr := #[E.T[s-1]!, E.nag[s-1]!, E.ns[s-1]!, E.adj[s-1]!]

/-- `ℝ` with its three instances. -/
public def Env.XR (E : Env) : Array Expr := #[E.R, E.nagR, E.nsR, E.adjR]

/-- `snd^i c : T[s-1-i]` for `i < s`, `c : T[s-1]`. -/
def Env.snds (E : Env) (s : Nat) (c : Expr) : Array Expr := Id.run do
  let mut r := #[c]
  for i in [0:s-1] do r := r.push (mkApp3 (prodConst ``Prod.snd) E.R E.T[s-2-i]! r[i]!)
  return r

/-- The chains of the entries of `c : T[s-1]`: `Prod.fst (Prod.snd^i c)`, or `Prod.snd^i c` last. -/
public def Env.chains (E : Env) (s : Nat) (c : Expr) : Array Expr :=
  let snds := E.snds s c
  (Array.range s).map fun i =>
    if i == s - 1 then snds[i]! else mkApp3 (prodConst ``Prod.fst) E.R E.T[s-2-i]! snds[i]!

/-- The projection chain of entry `j` of `c : T ctx`. -/
public def Env.chain (E : Env) (ctx : Ctx) (j : Nat) (c : Expr) : Expr :=
  (E.chains ctx.size c)[ctx.idx j]!

/-- The right-nested tuple of `es` (`es.size ≥ 1`), of type `T[es.size - 1]`. -/
public def Env.tuple (E : Env) (es : Array Expr) : Expr := Id.run do
  let s := es.size
  let mut r := es[s-1]!
  for i in [0:s-1] do
    let m := s - 2 - i
    r := mkApp4 (prodConst ``Prod.mk) E.R E.T[s-2-m]! es[m]! r
  return r

/-- `(fun c => chain ctx j c, hU, U')` with `hU : HasRevFDerivUpdate ℝ (fun c => chain) U'`:
`id_rule`, then one `comp_rule` per projection whose `hf` is the `Prod.fst`/`Prod.snd`
`HasRevFDeriv` simple rule (the Update comp rule takes `hf : HasRevFDeriv`), as `Packing.Env.path`. -/
public def Env.path (E : Env) (ctx : Ctx) (j : Nat) : Expr × Expr × Expr := Id.run do
  let s := ctx.size
  let i := ctx.idx j
  let T := E.T
  let snds := E.snds s (.bvar 0)
  let lam := fun (b : Expr) => Expr.lam `c T[s-1]! b .default
  let mut acc := E.idR.app (#[E.R, E.rc] ++ E.X s)
  -- compose the chain `g : T[s-1] → T[m]` with the projection out of `T[m]`
  let step := fun (acc : Expr × Expr) (g : Expr) (fst : Bool) (m : Nat) =>
    let (pf, g') := acc
    let (rule, nm, Z) := if fst then (E.fstR, ``Prod.fst, E.XR) else (E.sndR, ``Prod.snd, E.X m)
    let fn := Expr.lam `p T[m]! (mkApp3 (prodConst nm) E.R T[m-1]! (.bvar 0)) .default
    let (spf, sf') := rule.app (#[E.R, E.rc] ++ E.XR ++ E.X m)
    E.compR.app (#[E.R, E.rc] ++ E.X s ++ E.X (m + 1) ++ Z ++ #[g, fn, g', sf', pf, spf])
  for t in [1:i+1] do
    acc := step acc (lam snds[t-1]!) false (s - t)
  if i < s - 1 then acc := step acc (lam snds[i]!) true (s - 1 - i)
  return (lam (E.chains s (.bvar 0))[i]!, acc)

/-- Declaration `d` seen from the type or value of declaration `j` under `off` binders. -/
public def ref (j d off : Nat) : Expr := .bvar (j - 1 - d + off)

/-- `#L` at depth `D` for the variable of level `L`. -/
def lv (D L : Nat) : Expr := .bvar (D - 1 - L)

/-- A declaration of the telescope: a let (`have` when non-dependent), one level; or an opaque
binder `(fun (F : ty) (dF : F = value) => rest) value (Eq.refl value)`, two consecutive levels
(`F`, then `dF`), with `value` at the depth of `F` (the depth of the two arguments; the type of
`dF` lifts it by one). -/
public inductive Decl where
  | letB (name : Name) (ty value : Expr) (nondep : Bool)
  | opaqueB (name : Name) (ty value : Expr)

public def tele (ds : Array Decl) (body : Expr) : Expr :=
  ds.foldr (init := body) fun d e => match d with
    | .letB nm ty v nd => .letE nm ty v e nd
    | .opaqueB nm ty v =>
      let dTy := mkApp3 (mkConst ``Eq [1]) (ty.liftLooseBVars 0 1) (.bvar 0) (v.liftLooseBVars 0 1)
      mkApp2 (.lam nm ty (.lam (nm.appendBefore "d") dTy e .default) .default) v
        (mkApp2 (mkConst ``Eq.refl [1]) ty v)

/-- Binder `i` of the forall telescope `ty`, instantiated with the `i` earlier arguments
(`autoParam` stripped). -/
def binderTy (ty : Expr) (i : Nat) (args : Array Expr) : Expr :=
  let d := (ty.getForallBodyMaxDepth i).bindingDomain!.instantiateRev args
  if d.isAppOfArity ``autoParam 2 then d.appFn!.appArg! else d

/-- The telescope by level; its root under it, `Eq.mp (congrArg₂ (HasRevFDeriv ℝ) hf (Eq.refl out₀))
(toHasRevFDeriv h₀)` with `hf : F₀ = f` by the primal telescope `A` of per-binding equalities
derived from the definitional hypotheses `dFₖ` (the output side `out₀` against `rawOut` is left to
the kernel); and the closed output `rawOut`, `out₀` with every `F'`, `F''` and `G'` value
substituted in place. -/
public structure Result where
  decls : Array Decl
  root : Expr
  rawOut : Expr

/-- The telescope for `f`; `restrict` selects the proj shapes. The output side is instantiated
bottom-up with the closed values, so `rawOut` is built once. `L` is the next level (an opaque
entry takes two). -/
public def build (pre f : Expr) (restrict : Bool) : MetaM Result := do
  let (bs, _, p) ← parse f
  let n := bs.size
  let E ← mkEnv pre n
  let ctxs := shapes bs p restrict
  let R := E.R
  let hasU := mkConst ``NumLeanAD.HasRevFDerivUpdate [0, 0, 0]
  let hasU := fun (s : Nat) (F F' : Expr) => mkAppN hasU (#[R, E.rc] ++ E.X s ++ E.XR ++ #[F, F'])
  let fnT := fun (s : Nat) => Expr.forallE `c E.T[s-1]! R .default
  let fnT' := fun (s : Nat) =>
    let D := E.T[s-1]!
    Expr.forallE `c D (mkApp2 (prodConst ``Prod) R
      (.forallE `dy R (.forallE `dx D D .default) .default)) .default
  let dummy := mkConst `NumLeanADTests.Spike.Rev.unused
  -- the closed values of the output-side declarations (`F'`, `F''`, `G'`) by level; `refO` reads them
  let mut closed : Std.HashMap Nat Expr := {}
  let refO := fun (closed : Std.HashMap Nat Expr) (d _ : Nat) => closed.getD d dummy
  let mut decls : Array Decl := #[]
  let mut L := 0
  -- level `n`: the result's projection
  let sTop := ctxs[n]!.size
  let (fnN, hN, outN) := E.path ctxs[n]! p
  let mut lF := L
  decls := decls.push (.letB `F (fnT sTop) fnN false)
  L := L + 1
  let mut lF' := L
  decls := decls.push (.letB `F' (fnT' sTop) outN false)
  L := L + 1
  let mut lh := L
  decls := decls.push (.letB `h (hasU sTop (ref lh lF 0) (ref lh lF' 0)) hN true)
  L := L + 1
  closed := closed.insert lF' outN
  -- for the primal telescope: the levels of `Fₖ` (`k = n … 0`) and `Gₖ`, the proj candidate's
  -- `p₁` of level `k`, and `valueₖ` as a function of the depth
  let mut lFs : Array Nat := Array.replicate (n + 1) lF
  let mut lGs : Array Nat := Array.replicate n 0
  let mut p1s : Array (Option Expr) := Array.replicate n none
  let mut vals : Array (Nat → Expr) := Array.replicate n fun _ => dummy
  for i in [0:n] do
    let k := n - 1 - i
    let b := bs[k]!
    let ctx := ctxs[k]!
    let s := ctx.size
    let ctxN := ctxs[k+1]!
    let sN := ctxN.size
    let ctxE : Ctx := #[k+1] ++ ctx
    let sE := s + 1
    -- the operator `Gₖ = fun c => chain a c ⊙ chain b c` (the rule's conclusion) and its rule
    let (fa, hA, A') := E.path ctx b.a
    let (fb, hB, B') := E.path ctx b.b
    let mul := b.head.getAppFn.constName? == some ``HMul.hMul
    let opR := if mul then E.mulR else E.addR
    let opArgs := (if mul then #[R, E.rc] ++ E.X s else #[R, E.rc] ++ E.X s ++ E.XR)
      ++ #[fa, fb, A', B', hA, hB]
    let (hG, G') := opR.app opArgs
    let lG := L
    decls := decls.push (.letB `G (fnT s) (opR.concl.appFn!.appArg!.instantiateRev opArgs) false)
    L := L + 1
    let lG' := L
    decls := decls.push (.letB `G' (fnT' s) G' false)
    L := L + 1
    let lhG := L
    decls := decls.push (.letB `hG (hasU s (ref lhG lG 0) (ref lhG lG' 0)) hG true)
    L := L + 1
    closed := closed.insert lG' G'
    lGs := lGs.set! k lG
    -- the continuation: `h_{k+1}` directly, or lifted to `ℝ × T (ctx k)` by the proj rule
    let direct := ctxN == ctxE
    let mut lF'c := lF'
    let mut lhc := lh
    let mut p₁ := dummy
    unless direct do
      let yc := Expr.bvar 0
      p₁ := Expr.lam `yc E.T[sE-1]! (E.tuple (ctxN.map fun j => E.chain ctxE j yc)) .default
      let p₂ := Expr.lam `yc E.T[sE-1]! E.zero .default
      let q := Expr.lam `l E.T[sN-1]! (.lam `d R (E.tuple (ctxE.map fun j =>
        if ctxN.contains j then E.chain ctxN j (.bvar 1) else .bvar 0)) .default) .default
      let lFp := L
      decls := decls.push (.letB `Fp (fnT sE)
        (Expr.lam `yc E.T[sE-1]! (.app (ref lFp lF 1) (.app p₁ (.bvar 0))) .default) false)
      L := L + 1
      let projArgs := fun (r : Nat → Nat → Expr) =>
        let a := #[R, E.rc] ++ E.X sE ++ E.XR ++ E.X sN ++ E.XR ++
          #[r lFp 0, r lF 0, p₁, p₂, q, r lF' 0, r lh 0,
            mkApp2 (mkConst ``Eq.refl [1]) (fnT sE) (r lFp 0)]
        a.push (mkApp2 (mkConst ``sorryAx [0]) (binderTy E.projTy 26 a) (mkConst ``Bool.false))
      let lF'' := L
      decls := decls.push (.letB `F'' (fnT' sE)
        (E.projR.concl.appArg!.instantiateRev (projArgs (ref lF''))) false)
      L := L + 1
      let lh'' := L
      decls := decls.push (.letB `h'' (hasU sE (ref lh'' lFp 0) (ref lh'' lF'' 0))
        (mkAppN E.projR.const (projArgs (ref lh''))) true)
      L := L + 1
      closed := closed.insert lF'' (E.projR.concl.appArg!.instantiateRev (projArgs (refO closed)))
      lF'c := lF''
      lhc := lh''
      p1s := p1s.set! k (some p₁)
    -- the let rule: `g := Gₖ`, `f := fun y c => F_{k+1} (y, c)` (through `p₁` when lifted)
    let letArgs := fun (r : Nat → Nat → Expr) =>
      let yc := mkApp4 (prodConst ``Prod.mk) R E.T[s-1]! (.bvar 1) (.bvar 0)
      let fK := Expr.lam `y R (.lam `c E.T[s-1]!
        (.app (r lF 2) (if direct then yc else .app p₁ yc)) .default) .default
      #[R, E.rc] ++ E.X s ++ E.XR ++ E.XR ++ #[r lG 0, fK, r lG' 0, r lF'c 0, r lhG 0, r lhc 0]
    -- `Fₖ`, opaque: `(fun F dF => …) valueₖ (Eq.refl valueₖ)`, `valueₖ` the rule's conclusion function
    let value := fun (j : Nat) => E.letR.concl.appFn!.appArg!.instantiateRev (letArgs (ref j))
    let lFk := L
    decls := decls.push (.opaqueB `F (fnT s) (value lFk))
    L := L + 2
    let lF'k := L
    decls := decls.push (.letB `F' (fnT' s)
      (E.letR.concl.appArg!.instantiateRev (letArgs (ref lF'k))) false)
    L := L + 1
    -- `hₖ : HasRevFDerivUpdate ℝ Fₖ Fₖ'`: the let rule's instance transported along `dFₖ`
    let lhk := L
    let Fv := ref lhk lFk 0
    let F'v := ref lhk lF'k 0
    let α := hasU s Fv F'v
    let β := hasU s (value lhk) F'v
    let cong := mkAppN (mkConst ``congrArg [1, 1]) #[fnT s, mkSort 0, Fv, value lhk,
      .lam `F (fnT s) (hasU s (.bvar 0) (ref lhk lF'k 1)) .default, ref lhk (lFk + 1) 0]
    decls := decls.push (.letB `h α
      (mkApp4 (mkConst ``Eq.mpr [0]) α β cong (mkAppN E.letR.const (letArgs (ref lhk)))) true)
    L := L + 1
    closed := closed.insert lF'k (E.letR.concl.appArg!.instantiateRev (letArgs (refO closed)))
    lF := lFk
    lF' := lF'k
    lh := lhk
    lFs := lFs.set! k lFk
    vals := vals.set! k value
  -- the root: `toHasRevFDeriv h₀ : HasRevFDeriv ℝ F₀ out₀`
  let convArgs := fun (r : Nat → Nat → Expr) =>
    #[R, E.rc] ++ E.XR ++ E.XR ++ #[r lF 0, r lF' 0, r lh 0]
  let N := L
  let hRoot := mkAppN E.convR.const (convArgs (ref N))
  let out₀ := E.convR.concl.appArg!.instantiateRev (convArgs (ref N))
  let rawOut := E.convR.concl.appArg!.instantiateRev (convArgs (refO closed))
  /- The primal telescope `A` under `funext fun x =>`, by levels: `x = N`, `l₀ = N + 1`,
  `yᵢ = N + 2i`, `lᵢ = N + 2i + 1` (the context tuple of level `i` over the let variables),
  `eₖ = N + 2n + 2 + (n - k)` with `eₖ : Fₖ lₖ = yₚ`. -/
  let eq := fun (a b : Expr) => mkApp3 (mkConst ``Eq [1]) R a b
  let refl := fun (a : Expr) => mkApp2 (mkConst ``Eq.refl [1]) R a
  let lvY := fun (i : Nat) => N + 2 * i
  let lvL := fun (i : Nat) => N + 2 * i + 1
  let lvE := fun (k : Nat) => N + 2 * n + 2 + (n - k)
  -- position `j`'s variable (`x` or `yⱼ`) at depth `D`
  let pos := fun (D j : Nat) => lv D (if j == 0 then N else lvY j)
  let mut ea : Array Decl := #[.letB `l E.T[0]! (lv (lvL 0) N) false]
  for i in [1:n+1] do
    let b := bs[i-1]!
    let D := lvY i
    ea := ea.push (.letB `y R (mkApp2 b.head (pos D b.a) (pos D b.b)) false)
    let D := lvL i
    let s := ctxs[i]!.size
    let value := if restrict then E.tuple (ctxs[i]!.map (pos D))
      else mkApp4 (prodConst ``Prod.mk) R E.T[i-1]! (pos D i) (lv D (lvL (i - 1)))
    ea := ea.push (.letB `l E.T[s-1]! value false)
  let Fl := fun (D k : Nat) => Expr.app (lv D lFs[k]!) (lv D (lvL k))
  let D := lvE n
  ea := ea.push (.letB `e (eq (Fl D n) (pos D p)) (refl (pos D p)) true)
  for i in [0:n] do
    let k := n - 1 - i
    let D := lvE k
    let s := ctxs[k]!.size
    -- `argₖ y`: `(y, lₖ)`, through `p₁` when the level was lifted; at depth `D`
    let arg := fun (D : Nat) (y : Expr) =>
      let t := mkApp4 (prodConst ``Prod.mk) R E.T[s-1]! y (lv D (lvL k))
      match p1s[k]! with
      | some p₁ => Expr.app p₁ t
      | none => t
    let F₁ := fun (D : Nat) => lv D lFs[k+1]!
    let Gl := Expr.app (lv D lGs[k]!) (lv D (lvL k))
    let y := pos D (k + 1)
    let yp := pos D p
    -- `eₖ := Eq.trans (congrFun dFₖ lₖ : Fₖ lₖ = valueₖ lₖ)
    --   (Eq.trans (congrArg (fun y => F_{k+1} (argₖ y)) (Eq.refl y_{k+1})) e_{k+1})`
    let step := mkAppN (mkConst ``congrFun [1, 1]) #[E.T[s-1]!, .lam `_ E.T[s-1]! R .default,
      lv D lFs[k]!, vals[k]! D, lv D (lFs[k]! + 1), lv D (lvL k)]
    let mid := Expr.app (F₁ D) (arg D Gl)
    let cong := mkAppN (mkConst ``congrArg [1, 1]) #[R, R, Gl, y,
      .lam `y R (.app (F₁ (D + 1)) (arg (D + 1) (.bvar 0))) .default, refl y]
    let inner := mkAppN (mkConst ``Eq.trans [1]) #[R, mid, Fl D (k + 1), yp, cong, lv D (lvE (k + 1))]
    let v := mkAppN (mkConst ``Eq.trans [1]) #[R, Fl D k, mid, yp, step, inner]
    ea := ea.push (.letB `e (eq (Fl D k) yp) v true)
  -- `hf : F₀ = f`, then `Eq.mp (congrArg₂ (HasRevFDeriv ℝ) hf (Eq.refl out₀)) hRoot`
  let fT := Expr.forallE `x R R .default
  let f'T := Expr.forallE `x R (mkApp2 (prodConst ``Prod) R (.forallE `dy R R .default)) .default
  let F₀ := lv N lFs[0]!
  let hf := mkAppN (mkConst ``funext [1, 1]) #[R, .lam `x R R .default, F₀, f,
    .lam `x R (tele ea (lv (lvE 0 + 1) (lvE 0))) .default]
  let rel := pre.appFn!
  let relEq := mkAppN (mkConst ``congrArg₂ [1, 1, 1])
    #[fT, f'T, mkSort 0, rel, F₀, f, out₀, rawOut, hf, mkApp2 (mkConst ``Eq.refl [1]) f'T out₀]
  return {
    decls := decls,
    root := mkAppN (mkConst ``Eq.mp [0]) #[mkApp2 rel F₀ out₀, mkApp pre rawOut, relEq, hRoot],
    rawOut := rawOut }

/-- The closed un-normalized output for `f` alone (`pre` is built here): the emitter's input. -/
public def rawOut (f : Expr) (restrict : Bool) : MetaM Expr := do
  return (← build (← realPre f) f restrict).rawOut

/-- `(rawOut, proof)` with `proof : pre rawOut`: the telescope ending in the root; the kernel
identifies `F₀` with `f` and `out₀` with `rawOut` by unfolding it. -/
public def synth (pre f : Expr) (restrict : Bool) : MetaM (Expr × Expr) := do
  let r ← build pre f restrict
  return (r.rawOut, tele r.decls r.root)

/-!
## The tape

The expected normalized output of the Phase 4 engine on this fragment, as a pure term with no
proof: `fun x => let y₁ := …; …; let yₙ := …; (yₚ, fun dz => <tape>)`. It is pinned to the oracle:
`Oracle.normalizeCore` on `rawOut` keeps the tuple-valued sums of the context cotangents and their
projections (`dx := (0, 0, 0) + (dz, 0); dy := dx.1; dx := dx.2`), so the pin is `normalizeCore`
followed by `sparse`, the plan's "context cotangents as virtual tuples with sparse updates":
a let-bound value of a product type is a virtual tuple of scalars, a sum of two of them is
component-wise and binds `aᵢ + bᵢ` only where `bᵢ` is not the atom `0`, and a projection of a
virtual tuple is its entry. Under it the full and the proj raw outputs normalize to the same
tape, `tape (keepZeros := true)` (`RevTest`).
-/

/-- `Oracle.normalizeCore`'s output with the virtual-tuple rules applied (see `## The tape`):
`(a, b)`, `(0 : α × β)` (as `(0, 0)`), the `Prod.snd` of a virtual tuple and a sum of two virtual
tuples (component-wise with the scalar `+` `addH`, a new `let` for every entry whose summand is
not the atom `0`) are virtual tuples; a let whose value is a projection of a virtual tuple is
inlined; a virtual tuple used anywhere else is an error. `views` maps the eliminated let
variables to their entries. -/
public partial def sparse (addH zero : Expr) (views : Std.HashMap FVarId (Array Expr))
    (e : Expr) : MetaM Expr := do
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => do
      mkLambdaFVars #[x] (← sparse addH zero views (b.instantiate1 x))
  | .letE n t v b _ =>
    if t.isAppOfArity ``Prod 2 then
      bindPending (← tupleOf views v (arity t)) #[] fun vw => withLocalDeclD n t fun x => do
        let r ← sparse addH zero (views.insert x.fvarId! vw) (b.instantiate1 x)
        if r.containsFVar x.fvarId! then throwError "sparse: the tuple {n} is used opaquely"
        return r
    else
      let v := projOf views v
      if isAtom v then sparse addH zero views (b.instantiate1 v)
      else withLetDecl n t v fun x => do
        mkLetFVars #[x] (← sparse addH zero views (b.instantiate1 x)) (usedLetOnly := false)
  | .app .. => e.withApp fun f args => return mkAppN f (← args.mapM (sparse addH zero views))
  | .fvar id => if views.contains id then throwError "sparse: a tuple escapes" else return e
  | e => return e
where
  arity (t : Expr) : Nat := if t.isAppOfArity ``Prod 2 then 1 + arity (t.getArg! 1) else 1
  /-- The entry of a virtual tuple that a scalar projection denotes, else the value itself. -/
  projOf (views : Std.HashMap FVarId (Array Expr)) (v : Expr) : Expr := Id.run do
    let fst := v.isAppOfArity ``Prod.fst 3
    unless fst || v.isAppOfArity ``Prod.snd 3 do return v
    let .fvar id := v.appArg! | return v
    let some vw := views[id]? | return v
    if fst then vw[0]! else if vw.size == 2 then vw[1]! else v
  /-- The entries of a product-typed value: ready, or a binding still to be made. -/
  tupleOf (views : Std.HashMap FVarId (Array Expr)) (v : Expr) (ar : Nat) :
      MetaM (Array (Expr ⊕ (Name × Expr))) := do
    if ar == 1 then return #[.inl (projOf views v)]
    if v.isAppOfArity ``Prod.mk 4 then
      return #[.inl (v.getArg! 2)] ++ (← tupleOf views (v.getArg! 3) (ar - 1))
    if isZero v then return Array.replicate ar (.inl zero)
    if let .fvar id := v then
      if let some vw := views[id]? then return vw.map .inl
    if v.isAppOfArity ``Prod.snd 3 then
      if let .fvar id := v.appArg! then
        if let some vw := views[id]? then return (vw.extract 1).map .inl
    if v.isAppOfArity ``HAdd.hAdd 6 then
      let ready := fun (es : Array (Expr ⊕ (Name × Expr))) => es.mapM fun
        | .inl e => pure e
        | .inr _ => throwError "sparse: a sum of a sum"
      let va ← ready (← tupleOf views (v.getArg! 4) ar)
      let vb ← ready (← tupleOf views (v.getArg! 5) ar)
      return (va.zip vb).map fun (a, b) => if isZero b then .inl a else .inr (`d, mkApp2 addH a b)
    throwError "sparse: not a virtual tuple:{indentExpr v}"
  /-- Binds the pending entries in order, then continues with the ready view. -/
  bindPending (es : Array (Expr ⊕ (Name × Expr))) (acc : Array Expr)
      (k : Array Expr → MetaM Expr) : MetaM Expr := do
    if h : acc.size < es.size then
      match es[acc.size] with
      | .inl e => bindPending es (acc.push e) k
      | .inr (nm, v) => withLetDecl nm (← inferType v) v fun x => do
        mkLetFVars #[x] (← bindPending es (acc.push x) k) (usedLetOnly := false)
    else k acc

/-- A cotangent accumulator: the atom `0`, or the variable of a level. -/
inductive Acc where
  | zero
  | var (level : Nat)
  deriving Inhabited

/-- The tape under construction: the bindings (name, value at its own depth) and the
accumulators by position. -/
structure Tape where
  binds : Array (Name × Expr) := #[]
  acc : Array Acc

/-- The tape of `fun x => let y₁ := …; …; let yₙ := …; yₚ` (`bs`, `p`, `n = bs.size` from
`parse`): the primal lets, then `(yₚ, fun dz => …)` whose body is built with sparse accumulators,
a map from position to the current cotangent, initially the atom `0` everywhere (the `(0, dx)`
of `let_rule` and the `0` of `toHasRevFDeriv`). `yₚ`'s accumulator receives `dz` first (`Fₙ`'s
projection chain, `0 + dz`); then for `k = n … 1` with `yₖ := y_a ⊙ y_b` and `dy := acc[k]`: for
`*`, `dy₁ := conj y_a • dy` and `dy₂ := conj y_b • dy` are bound, then `acc[b] += dy₁`, then
`acc[a] += dy₂`; for `+`, `acc[a] += dy`, then `acc[b] += dy`; the result is `acc[0]`. The primal
values use the rules' `*` and `+` (`rawOut`'s primal part is the rules' output, not the input).
`acc[j] += v` binds `d := acc[j] + v` when `keepZeros` or `acc[j]` is not the atom `0`;
otherwise the accumulator becomes `v` without a binding (`0 + v`, as the Phase 3 tier would do
with `zero_add`). `0`, `+` and `conj y • dy` are the rules' terms (`Env`). Built with loose bound
variables and levels: `x = 0`, `yᵢ = i`, `dz = n + 1`, then one per binding. Pinned to the
oracle as described in `## The tape`. -/
public def tape (bs : Array Binding) (p n : Nat) (keepZeros : Bool) : MetaM Expr := do
  let R := mkConst ``Real
  let E ← mkEnv (← realPre (.lam `x R (.bvar 0) .default)) 0
  -- `depth t` is the depth (and the level) of the next binding
  let depth := fun (t : Tape) => n + 2 + t.binds.size
  let get := fun (t : Tape) (a : Acc) => match a with
    | .zero => E.zero
    | .var L => lv (depth t) L
  let push := fun (t : Tape) (nm : Name) (v : Expr) =>
    ({ t with binds := t.binds.push (nm, v) }, depth t)
  let addTo := fun (t : Tape) (j : Nat) (v : Acc) =>
    match t.acc[j]! with
    | .zero =>
      if keepZeros then
        let (t', L) := push t `d (mkApp2 E.addH E.zero (get t v))
        { t' with acc := t'.acc.set! j (.var L) }
      else { t with acc := t.acc.set! j v }
    | .var L' =>
      let (t', L) := push t `d (mkApp2 E.addH (lv (depth t) L') (get t v))
      { t' with acc := t'.acc.set! j (.var L) }
  let mut t : Tape := { acc := Array.replicate (n + 1) .zero }
  t := addTo t p (.var (n + 1))
  for i in [0:n] do
    let k := n - i
    let b := bs[k-1]!
    let dy := t.acc[k]!
    if b.head.getAppFn.constName? == some ``HMul.hMul then
      let (t₁, L₁) := push t `dy₁ (E.smul₁.instantiateRev #[lv (depth t) b.a, get t dy])
      let (t₂, L₂) := push t₁ `dy₂ (E.smul₂.instantiateRev #[lv (depth t₁) b.b, get t₁ dy])
      t := addTo (addTo t₂ b.b (.var L₁)) b.a (.var L₂)
    else
      t := addTo (addTo t b.a dy) b.b dy
  let body := t.binds.foldr (init := get t t.acc[0]!) fun (nm, v) e => .letE nm R v e false
  let mut e := mkApp4 (prodConst ``Prod.mk) R (.forallE `dz R R .default) (lv (n + 1) p)
    (.lam `dz R body .default)
  for i in [0:n] do
    let k := n - 1 - i
    let b := bs[k]!
    -- let `k + 1` at depth `k + 1`: position `j` is `#(k - j)`; the operator is the rule's
    let op := if b.head.getAppFn.constName? == some ``HMul.hMul then E.mulOp else E.addOp
    e := .letE (Name.mkSimple s!"y{k+1}") R (mkApp2 op (.bvar (k - b.a)) (.bvar (k - b.b))) e false
  return .lam `x R e .default

/-- `Bench.countLets (tape bs p n false)` in closed form: the `n` primal lets plus the tape's.
Let chain (`y₁ := x * x`, `yₖ := yₖ₋₁ ⊙ x`, `*` for odd `k`, `+` for even) and diamond
(`yₖ := yₖ₋₁ ⊙ yₖ₋₂`, `y₂ := y₁ ⊙ x`): a `+` adds one accumulation into the already touched
accumulator (`x`'s, or `yₖ₋₁`'s in the diamond; every let touches `x` on the let chain) and
none into the untouched one, a `*` adds `dy₁`, `dy₂` and the same one accumulation, except the
last let, where both accumulators are untouched (`2` for a `*`, `0` for a `+`), and `y₁ := x * x`,
whose two accumulations both bind (`4`): `2n + n % 2` tape lets, `3n + n % 2` in all. Repeated
squaring (`yₖ := yₖ₋₁ * yₖ₋₁`): every let adds `dy₁`, `dy₂` and the second accumulation into
`yₖ₋₁`'s accumulator: `3n` tape lets, `4n` in all. -/
public def expectedLets (family : String) (n : Nat) : Nat :=
  if family == "repeated squaring" then 4 * n else 3 * n + n % 2

end NumLeanADTests.Spike.Rev
