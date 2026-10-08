module

public import Lean
public import NumLeanADTests.Spike.Packing
import NumLeanAD

/-!
# Phase 4 spike: reverse mode over packed contexts

Same input class as `Packing` (`fun x : ℝ => let y₁ := a₁ ⊙ b₁; …; let yₙ := aₙ ⊙ bₙ; yₚ`), through
`HasRevFDerivUpdate.let_rule`, whose continuation is differentiated over the packed context `Y × X`.
The proof is a let telescope from `k = n` down to `0` of `Fₖ : T (ctx k) → ℝ` (the body after `k`
lets as a function of its context), its output `Fₖ'` and `hₖ : HasRevFDerivUpdate ℝ Fₖ Fₖ'`, with
the operator of each binding (`Gₖ`, `Gₖ'`, `hGₖ`) bound beside it. Two context shapes: full
(`restrict := false`, every variable in scope, `ctx k = #[k, …, 0]`; `h_{k+1}` is the let rule's
continuation premise directly, the kernel identifying `fun yc => f yc.1 yc.2` with `F_{k+1}` by
beta and `Prod` eta) and proj (`restrict := true`, only the variables the rest of the program uses;
where the shapes differ, `F_{k+1}` is lifted to `ℝ × T (ctx k)` by `HasRevFDerivUpdate.proj_rule`,
one more declaration `F''_{k+1}` with its `h''`). The root is `HasRevFDerivUpdate.toHasRevFDeriv h₀`,
connected to the statement by kernel def-eq as `Packing.synth` is; `rawOut` is the un-normalized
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
  (projTy zero : Expr)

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
  return {
    R := R, rc := pre.getArg! 1, nagR := nag[0]!, nsR := ns[0]!, adjR := adj[0]!,
    T := T, nag := nag, ns := ns, adj := adj,
    idR := ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.id_rule,
    compR := ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.comp_rule,
    letR := ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.let_rule,
    projR := ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.proj_rule,
    convR := ← Rule.mk' ``NumLeanAD.HasRevFDerivUpdate.toHasRevFDeriv,
    fstR := ← Rule.mk' ``Prod.fst.arg_self.HasRevFDeriv_simple_rule,
    sndR := ← Rule.mk' ``Prod.snd.arg_self.HasRevFDeriv_simple_rule,
    mulR := ← Rule.mk' ``HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule,
    addR := ← Rule.mk' ``HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule,
    projTy := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero),
    zero := ← mkAppOptM ``OfNat.ofNat #[R, mkRawNatLit 0, none] }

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

/-- A let-bound declaration: name, type, value, non-dependent (`have`). -/
public abbrev Decl := Name × Expr × Expr × Bool

public def tele (ds : Array Decl) (body : Expr) : Expr :=
  ds.foldr (init := body) fun (nm, ty, v, nd) e => .letE nm ty v e nd

/-- Binder `i` of the forall telescope `ty`, instantiated with the `i` earlier arguments
(`autoParam` stripped). -/
def binderTy (ty : Expr) (i : Nat) (args : Array Expr) : Expr :=
  let d := (ty.getForallBodyMaxDepth i).bindingDomain!.instantiateRev args
  if d.isAppOfArity ``autoParam 2 then d.appFn!.appArg! else d

/-- The telescope by level, its root `toHasRevFDeriv h₀` under it, and the closed output `out₀`
with every `F'`, `F''` and `G'` value substituted in place. -/
public structure Result where
  decls : Array Decl
  root : Expr
  rawOut : Expr

/-- The telescope for `f`; `restrict` selects the proj shapes. The output side is instantiated
bottom-up with the closed values, so `rawOut` is built once. -/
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
  -- level `n`: the result's projection
  let sTop := ctxs[n]!.size
  let (fnN, hN, outN) := E.path ctxs[n]! p
  let mut lF := decls.size
  decls := decls.push (`F, fnT sTop, fnN, false)
  let mut lF' := decls.size
  decls := decls.push (`F', fnT' sTop, outN, false)
  let mut lh := decls.size
  decls := decls.push (`h, hasU sTop (ref lh lF 0) (ref lh lF' 0), hN, true)
  closed := closed.insert lF' outN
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
    let lG := decls.size
    decls := decls.push (`G, fnT s, opR.concl.appFn!.appArg!.instantiateRev opArgs, false)
    let lG' := decls.size
    decls := decls.push (`G', fnT' s, G', false)
    let lhG := decls.size
    decls := decls.push (`hG, hasU s (ref lhG lG 0) (ref lhG lG' 0), hG, true)
    closed := closed.insert lG' G'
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
      let lFp := decls.size
      decls := decls.push (`Fp, fnT sE,
        Expr.lam `yc E.T[sE-1]! (.app (ref lFp lF 1) (.app p₁ (.bvar 0))) .default, false)
      let projArgs := fun (r : Nat → Nat → Expr) =>
        let a := #[R, E.rc] ++ E.X sE ++ E.XR ++ E.X sN ++ E.XR ++
          #[r lFp 0, r lF 0, p₁, p₂, q, r lF' 0, r lh 0,
            mkApp2 (mkConst ``Eq.refl [1]) (fnT sE) (r lFp 0)]
        a.push (mkApp2 (mkConst ``sorryAx [0]) (binderTy E.projTy 26 a) (mkConst ``Bool.false))
      let lF'' := decls.size
      decls := decls.push (`F'', fnT' sE,
        E.projR.concl.appArg!.instantiateRev (projArgs (ref lF'')), false)
      let lh'' := decls.size
      decls := decls.push (`h'', hasU sE (ref lh'' lFp 0) (ref lh'' lF'' 0),
        mkAppN E.projR.const (projArgs (ref lh'')), true)
      closed := closed.insert lF'' (E.projR.concl.appArg!.instantiateRev (projArgs (refO closed)))
      lF'c := lF''
      lhc := lh''
    -- the let rule: `g := Gₖ`, `f := fun y c => F_{k+1} (y, c)` (through `p₁` when lifted)
    let letArgs := fun (r : Nat → Nat → Expr) =>
      let yc := mkApp4 (prodConst ``Prod.mk) R E.T[s-1]! (.bvar 1) (.bvar 0)
      let fK := Expr.lam `y R (.lam `c E.T[s-1]!
        (.app (r lF 2) (if direct then yc else .app p₁ yc)) .default) .default
      #[R, E.rc] ++ E.X s ++ E.XR ++ E.XR ++ #[r lG 0, fK, r lG' 0, r lF'c 0, r lhG 0, r lhc 0]
    let lFk := decls.size
    decls := decls.push (`F, fnT s,
      E.letR.concl.appFn!.appArg!.instantiateRev (letArgs (ref lFk)), false)
    let lF'k := decls.size
    decls := decls.push (`F', fnT' s, E.letR.concl.appArg!.instantiateRev (letArgs (ref lF'k)), false)
    let lhk := decls.size
    decls := decls.push (`h, hasU s (ref lhk lFk 0) (ref lhk lF'k 0),
      mkAppN E.letR.const (letArgs (ref lhk)), true)
    closed := closed.insert lF'k (E.letR.concl.appArg!.instantiateRev (letArgs (refO closed)))
    lF := lFk
    lF' := lF'k
    lh := lhk
  -- the root: `toHasRevFDeriv h₀ : HasRevFDeriv ℝ F₀ out₀`
  let convArgs := fun (r : Nat → Nat → Expr) =>
    #[R, E.rc] ++ E.XR ++ E.XR ++ #[r lF 0, r lF' 0, r lh 0]
  return {
    decls := decls,
    root := mkAppN E.convR.const (convArgs (ref decls.size)),
    rawOut := E.convR.concl.appArg!.instantiateRev (convArgs (refO closed)) }

/-- The closed un-normalized output for `f` alone (`pre` is built here): the emitter's input. -/
public def rawOut (f : Expr) (restrict : Bool) : MetaM Expr := do
  let R := mkConst ``Real
  let pre ← mkAppOptM ``NumLeanAD.HasRevFDeriv
    #[R, none, R, none, none, none, R, none, none, none, f]
  return (← build pre f restrict).rawOut

/-- `(rawOut, proof)` with `proof : pre rawOut`: the telescope ending in the root; the kernel
identifies `F₀` with `f` and `out₀` with `rawOut` by unfolding it. -/
public def synth (pre f : Expr) (restrict : Bool) : MetaM (Expr × Expr) := do
  let r ← build pre f restrict
  return (r.rawOut, tele r.decls r.root)

end NumLeanADTests.Spike.Rev
