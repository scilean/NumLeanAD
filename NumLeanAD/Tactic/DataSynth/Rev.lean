module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Fwd
public import NumLeanAD.Tactic.DataSynth.Attr

/-!
# Reverse engine

`synthRev goal` for `goal = @R K _ X _ _ Y _ _ f` with `R` a reverse relation (`HasRevFDeriv`,
`HasRevFDerivUpdate`) returns `f'` and a proof of `goal f'`, for `f = fun x => let y₁ := v₁; …;
let yₙ := vₙ; body` (top-level `let`s only: a `let` anywhere else is `unsupported` for now).
The node machinery is the forward engine's (`Fwd.lean`), generalized to outputs with one binder
(`Pre.arity`, `Ctx.dx` optional). Every node is synthesized in the accumulating relation
`HasRevFDerivUpdate` (the one whose `comp` rule composes with itself); a `simple` rule on an
argument other than `x` goes through the `comp` rule with the `simple` rule of the relation of its
`f` premise (`HasRevFDeriv`), looked up with that relation's prefix for the slot (`Ctx.fRel?`,
`fSlot`); for a `HasRevFDeriv` goal the conversion `toHasRevFDeriv` is applied to the root as one
more declaration (`convNode`, not counted in `Stats.nodes`).

The output of a reverse node is `(y, D)`: the emitter returns a pair whose second component is a
closure, kept as a value and never materialized by the node (`emitOutRev`: the node's `p` is
`(y, d)` with a placeholder `d`, under whose pointer the value is registered, so the next node's
output body finds the closure and replays it only where it applies it). On the proof side `B` binds
the kernel-only `D := raw.2`, the raw pullback lambda over the slots' `qv`, and `qv := (y, D)`, so
every proof term is O(1) per node (`outputRev`).

The root is finished in two parts behind one interface, the `Tape`, so that the proof shape can
be replaced without touching the emitter and tape code (the owner's guidance of 2026-10-14: the
shape below, opaque continuation binders, `hf'`, the `v` equalities, is provisional and is
revisited before Phase 5):

* the data side (`forceClosure`, `closeOut`): the root's closure is forced once, under fresh
  binders `dy` (and `dx` for an Update goal), with the tier on and the primal atoms declared, its
  body emitted into the cotangent scope (the inner closures replayed by the emitter, every value
  through the smart constructor and the tier), giving the tape `r` with its bindings, twins and
  `H`s; `f'` is closed as `fun x => <primal bindings>; (y_root, fun dy … => <tape without its
  dead bindings>)`;
* the proof side (`rootEq`, `revProof`): `t : D_root dy (dx) = r` is `Eq.refl` through the
  twins' proof as `eqOut` does (the kernel identifies `D_root dy …` with the twins' raw term by
  δβζ of the let-bound `D`s), `e'' : F'_root x = (y_root, fun dy … => tape)` comes from
  `e'_root : F'_root x = qv_root` by `congrArg (Prod.mk y_root)` of `funext (fun dy … => C)`, `C`
  the cotangent telescope under the binders ending in `t`, identified with `D_root dy … = tape
  dy …` by zeta, and the proof ends in `revTransport R h A B`, `A` as in forward and `B` ending
  in `e''`.

A let telescope (`letChain`) is the chain of the Update `let_rule` over the full context, the
value of each `let` and the body synthesized by the node machinery over the context tuple
(`withDomain`; the context variables are registered with the emitter as virtual pairs, so the
primal bindings are emitted over the atoms and the pullback chain stays lazy until the root is
forced); the chain's declarations are let-bound and the root's `e`, `e'` are `Eq.refl`, so the
kernel identifies the two chains by δβζ (quadratic in n: the per-level equalities and the live
restriction of the context come in the next steps).

There is no raw output (`normalize := false`): a node's output is a closure value, not a term.
`Stats` as forward; `emitNanos` includes the cotangent scope. A reverse node's emission is not
compiled and instantiated (`emitNode`): the closure's environment is not a term (`emitCached`
stays `0`).
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

/-- The conversion `cr` applied to the root `nu : S F F'_u` as the goal's root: `F' := out[f' := F'_u]`,
`h := thm … h_u`, `e` the root's, `e' : F' x = qv` by `congrSlots₁ G e'_u` with `G` the output body
as a function of the slot's output; the output through `emitOutRev`/`outputRev` as a node's. -/
def convNode (cr : ConvRule) (goalPre : Expr) (nu : Node) : FwdM Node := do
  let c ← read
  let (args, ls) := bare cr.rule.numArgs #[(cr.rule.pre, goalPre)]
  let some us := levelsOf cr.rule ls | unsupported goalPre
  let t ← getTmpl cr.rule us
  let args := (args.map (·.getD default)).set! cr.f nu.F |>.set! cr.f' nu.F' |>.set! cr.h nu.h
  let pre ← getPre goalPre
  let (F', h, e', a) := (← newVar, ← newVar, ← newVar, ← newVar)
  let F'x ← mkAppNS F' c.xs
  -- the output body as a function `G` of the slot's output (a marker for `f'`), at the slot's `qv`
  -- (the raw output) and at its `p` (what is emitted)
  let body := instBeta (outBody t.out c.xs.size)
    ((args.set! cr.f' (← mkLambdaS `x .default c.X a)) ++ c.xs)
  let G ← closeTelescope #[{ fvarId := a.fvarId!, name := `a, type := nu.pre.P }] body
    (share := false)
  let raw := G.bindingBody!.instantiate1 nu.qv
  let eB ← mkAppNS (← congrSlots [nu.pre.uP, pre.uP] #[nu.pre.P, pre.P])
    #[G, nu.F'xdx, nu.qv, nu.e']
  let (p, a, bs, eqs?) ← emitOutRev pre (raw.replaceFVar nu.qv nu.p)
  let (qv, bsB, e'v) ← outputRev pre F'x raw a eB #[nu] bs eqs?
  let dF' := bind F' `F' pre.f'T (t.out.instantiateRev args)
  let dh := bind h `h (← mkAppS₂ pre.pre nu.F F') (← mkAppNS t.thm args) true
  let de' := bind e' `e (← mkAppS₂ pre.eqP F'x qv) e'v true
  modify fun s => { s with
    decls := s.decls.push dF' |>.push dh, outs := s.outs ++ bs, eqB := s.eqB ++ bsB |>.push de' }
  return { nu with p, qv, F', h, F'xdx := F'x, e', pre }

/-! ## The data side: the let telescope -/

/-- `α × β` and its `Prod.mk` head, shared, at the levels of `α` and `β`. -/
def mkProd (α β : Expr) : FwdM (Expr × Expr) := do
  let (some u, some v) := ((← Sym.getLevel α).dec, (← Sym.getLevel β).dec) | unsupported α
  return (← mkAppNS (← mkConstS ``Prod [u, v]) #[α, β],
    ← mkAppNS (← mkConstS ``Prod.mk [u, v]) #[α, β])

/-- `Prod.fst`/`Prod.snd` (`i = 0`/`1`) of `e : α × β`, a shared open term. -/
def mkProj (α β e : Expr) (i : Nat) : FwdM Expr := do
  let (some u, some v) := ((← Sym.getLevel α).dec, (← Sym.getLevel β).dec) | unsupported α
  mkAppNS (← mkConstS (if i == 0 then ``Prod.fst else ``Prod.snd) [u, v]) #[α, β, e]

/-- The top-level `let`s of a body (`mdata` too): their values, and the body after them. -/
partial def peelLets (e : Expr) (acc : Array Expr := #[]) : Array Expr × Expr :=
  match e with
  | .letE _ _ v b _ => peelLets b (acc.push v)
  | .mdata _ e => peelLets e acc
  | e => (acc, e)

/-- The let telescope `fun x => let y₁ := v₁; …; let yₙ := vₙ; body` as the root node over `x`
(module doc). Levels k = 0…n over the full context `c_k : T_k` (`c₀ := x`, `T_{k+1} := Y_{k+1} ×
T_k`): `v_{k+1}` with its source variables replaced by projection chains of `c_k` is synthesized
by the node machinery under `withDomain` (the node `G_k`), the body the same way over `c_n` (the
node `N`); `c_{k+1}` is let-bound in `A` to `(y_{k+1}, c_k)` over the atoms, in `B` to
`(a_{k+1}, c_k)` over the emitted primals, and registered with the emitter as the virtual pair of
their values. Then the chain of Update `let_rule` instances is let-bound from `N` outward:
`F_k := fun c => let y := F^G_k c; F_{k+1} (y, c)`, `F'_k` the rule's output, `h_k` its instance
(the kernel identifies the premise with the let-bound `F_{k+1}`), and the level's output is the
rule's output body at `c_k` over the slots' pairs, through `emitOutRev` (a registered pair whose
closure is the pullback chain) and `bindOut` (`D_k`, `qv_k` in `B`). The root's `e`, `e'` are
`Eq.refl`: the kernel identifies both chains by δβζ and projection reduction. -/
def letChain (x X body : Expr) (vals : Array Expr) : FwdM Node := do
  let c ← read
  let n := vals.size
  let lr ← letRule
  let some idR ← getLambdaRule? c.rel.name .id
    | throwError "data_synth: {c.rel.name} has no rule of the kind id"
  let mut cs := #[x]
  let mut Ts := #[X]
  let mut Ys : Array Expr := #[]
  let mut mks : Array Expr := #[]
  let mut pres := #[c.goalPre]
  let mut Gs : Array Node := #[]
  let mut env := #[x]
  for k in [0:n] do
    let G ← withDomain cs[k]! Ts[k]! pres[k]! (visit vals[k]! env)
    Gs := Gs.push G
    let Y := G.pre.Y
    let (T', mk) ← mkProd Y Ts[k]!
    let c' ← newVar
    let s ← get
    let some valA := (s.pairs[(⟨G.p⟩ : ExprPtr)]?).bind (·.proj? 0) | unsupported G.p
    let valC := if k == 0 then .atom x else s.pairs[(⟨cs[k]!⟩ : ExprPtr)]!
    modify fun s => { s with
      lctx := s.lctx.mkLocalDecl c'.fvarId! `c T'
      eqA := s.eqA.push (bind c' `c T' (mkApp2 mk G.atom cs[k]!))
      eqB := s.eqB.push (bind c' `c T' (mkApp2 mk (G.p.getArg! 2) cs[k]!))
      pairs := s.pairs.insert ⟨c'⟩ (.pair mk valA valC) }
    -- the next level's `id` prefix: its domain block (`T'` with the instances the let rule
    -- states for `Y × X`) read off the rule's `hf` premise prefix at the arguments of `hg`
    let (args, ls) := bare lr.rule.numArgs #[(lr.pg, G.pre.pre)]
    let lps := lr.rule.levelParams.map fun v => (ls.lookup (.param v)).getD (.param v)
    let pfInst := (lr.pf.instantiateLevelParams lr.rule.levelParams lps).instantiateRev
      (args.map (·.getD default))
    let (iargs, ils) := bare idR.numArgs #[(idR.pre, pfInst)]
    let (some ius, some iargs) := (levelsOf idR ils, iargs.mapM id) | unsupported pfInst
    let it ← getTmpl idR (ius.map (·.normalize))
    pres := pres.push (← instantiateRevS it.pre iargs)
    cs := cs.push c'
    Ts := Ts.push T'
    Ys := Ys.push Y
    mks := mks.push mk
    -- the chains over `c'`: `y_{k+1} = c'.1`, `y_j = c'.2 … .1`, `x` the innermost
    let mut t := c'
    env := Array.replicate (k + 2) x
    for i in [0:k+1] do
      let j := k + 1 - i
      env := env.set! j (← mkProj Ys[j-1]! Ts[j-1]! t 0)
      t ← mkProj Ys[j-1]! Ts[j-1]! t 1
    env := env.set! 0 t
  let N ← withDomain cs[n]! Ts[n]! pres[n]! (visit body env)
  if n == 0 then return N
  -- the chain, from the body outward; `zPre` the goal-domain prefix of the result type (the
  -- goal's for its codomain), whose codomain block every level's prefix takes
  let Yp := N.pre.Y
  let zPre := (← preOf Yp).pre
  let mut cur := N
  for i in [0:n] do
    let k := n - 1 - i
    let (G, ck, Tk, Y, mk) := (Gs[k]!, cs[k]!, Ts[k]!, Ys[k]!, mks[k]!)
    let (args, ls) := bare lr.rule.numArgs #[(lr.pg, G.pre.pre), (lr.pf, zPre)]
    let some us := levelsOf lr.rule ls | unsupported zPre
    let t ← getTmpl lr.rule us
    let (F, F', h) := (← newVar, ← newVar, ← newVar)
    let fArg := Expr.lam `y Y
      (.lam `c Tk (mkApp cur.F (mkApp2 mk (.bvar 1) (.bvar 0))) .default) .default
    let args := (args.map (·.getD default)).set! lr.g G.F |>.set! lr.f fArg |>.set! lr.g' G.F'
      |>.set! lr.f' cur.F' |>.set! lr.hg G.h |>.set! lr.hf cur.h
    let pre ← getPre (← instantiateRevS t.pre args)
    let dF := bind F `F pre.fT (instBeta t.fn args)
    let dF' := bind F' `F' pre.f'T (t.out.instantiateRev args)
    let dh := bind h `h (← mkAppS₂ pre.pre F F') (← mkAppNS t.thm args) true
    -- the output: the rule's output body at `c_k` with the slots' `qv` as markers, emitted over
    -- their registered pairs
    let margs := args.set! lr.g' (.lam `_ Tk G.qv .default)
      |>.set! lr.f' (.lam `_ Ts[k+1]! cur.qv .default)
    let raw := instBeta (outBody t.out 1) (margs ++ #[ck])
    let (p, a, bs, eqs?) ← emitOutRev pre (raw.replaceFVars #[G.qv, cur.qv] #[G.p, cur.p])
    let (qv, _, _, bsB) ← bindOut pre raw a #[G, cur] bs eqs?
    modify fun s => { s with
      decls := s.decls.push dF |>.push dF' |>.push dh, outs := s.outs ++ bs, eqB := s.eqB ++ bsB }
    cur := { cur with F, F', h, p, qv, pre, Fx := mkApp F ck, F'xdx := mkApp F' ck }
  -- the root's equations, by `rfl`
  let refl (u : Level) (α a : Expr) := mkApp2 (mkConst ``Eq.refl [u]) α a
  let (e, e') := (← newVar, ← newVar)
  let de := bind e `e (← mkAppS₂ cur.pre.eqY cur.Fx N.atom) (refl cur.pre.uY cur.pre.Y N.atom) true
  let de' := bind e' `e (← mkAppS₂ cur.pre.eqP cur.F'xdx cur.qv) (refl cur.pre.uP cur.pre.P cur.qv)
    true
  modify fun s => { s with eqA := s.eqA.push de, eqB := s.eqB.push de' }
  return { cur with e, e', atom := N.atom, slot := N.atom }

/-! ## The data side: the tape -/

/-- The root's pullback forced once (the interface between the emitter and the proof side): the
cotangent binders `dy` (and `dx`), the bindings of the cotangent scope, the result `r : X` and the
emission's equalities (twins, `H`s, `praw = r`) if a rewrite fired. -/
structure Tape where
  lams : Array Binder
  binders : Array Binder
  r : Expr
  eqs? : Option NodeEqs

/-- The root's closure (registered under the pointer of its `p`) emitted under fresh binders for
its parameters into the cotangent scope, with the tier on and the primal atoms declared; the inner
closures are replayed by the emitter. -/
def forceClosure (root : Node) (X : Expr) : FwdM Tape := do
  let c ← read
  let s ← get
  let some (.pair _ _ (.closure ps body env) _) := s.pairs[(⟨root.p⟩ : ExprPtr)]?
    | unsupported root.p
  let pairs ← modifyGet fun s => (s.pairs, { s with pairs := {} })
  let t0 ← IO.monoNanosNow
  let ((lams, r, bs, eqs?), es) ← (show EmitM _ from do
      let (lams, env) ← lamBinders ps env
      let (_, r, bs, eqs?) ← withTwins (pure X) do return ((), ← emitTerm body env)
      return (lams, r, bs, eqs?)).run {
        varBase := c.varBase, nextVar := s.nextVar, pairs, simp? := c.simp?
        lctx? := c.simp?.map fun _ => s.lctx }
  let t1 ← IO.monoNanosNow
  modify fun s => { s with
    nextVar := es.nextVar, pairs := es.pairs, lctx := es.lctx?.getD s.lctx
    stats.emitNanos := s.stats.emitNanos + (t1 - t0)
    stats.emitVisits := s.stats.emitVisits + es.visits
    stats.rewrites := s.stats.rewrites + es.rewrites }
  return { lams, binders := bs, r, eqs? }

/-- `f'` and the root's output as a term: `o = (y_root, fun dy … => <tape without its dead
bindings>)` and `f' = fun x => <primal bindings without the dead ones>; o`, hash-consed once. -/
def closeOut (bx : Binder) (root : Node) (tape : Tape) : FwdM (Expr × Expr) := do
  let s ← get
  let lam ← closeTelescope (tape.lams ++ tape.binders) tape.r (share := false) (dropUnused := true)
  let o := mkApp2 root.p.appFn!.appFn! (root.p.getArg! 2) lam
  return (← closeTelescope (#[bx] ++ s.outs) o (dropUnused := true), o)

/-! ## The proof side (provisional: the owner's guidance of 2026-10-14) -/

/-- The last equation of `B`, `e'' : F'_root x = o` (`o = (y_root, fun dy … => tape)` from
`closeOut`), from `e'_root : F'_root x = qv_root` with `qv_root := (y_root, D_root)` bound in `B`:
`Eq.trans e'_root (congrArg (Prod.mk y_root) (funext fun dy … => C))`, where `C` is the cotangent
telescope (the tape's bindings, the twins and the `H`s) ending in `t : D_root dy … = r`, `Eq.refl`
through the twins' proof (the kernel identifies `D_root dy …` with the twins' raw term by δβζ of
the let-bound `D`s), and `C`'s type with `D_root dy … = tape dy …` by zeta. -/
def rootEq (gPre : Pre) (X : Expr) (root : Node) (tape : Tape) (o : Expr) : FwdM Binder := do
  let uX ← Sym.getLevel X
  let refl (α e : Expr) (u : Level) := mkApp2 (mkConst ``Eq.refl [u]) α e
  let fe (u v : Level) (α β f g h : Expr) := mkApp5 (mkConst ``funext [u, v]) α β f g h
  -- `D_root`, the second component of `qv_root`'s value in `B`
  let some dq := (← get).eqB.findRev? (·.fvarId == root.qv.fvarId!) | unsupported root.qv
  let D := dq.value?.get!.getArg! 3
  let (mk, a, lam) := (o.appFn!.appFn!, o.getArg! 2, o.getArg! 3)
  let lhs := mkAppN D (tape.lams.map (Expr.fvar ·.fvarId))
  let t := match tape.eqs? with
    | none => refl X tape.r uX
    | some e => mkApp6 (mkConst ``Eq.trans [uX]) X lhs e.praw tape.r (refl X e.praw uX) e.proof
  let C ← closeTelescope
    (tape.lams ++ tape.binders ++ (tape.eqs?.elim #[] fun e => e.twins ++ e.eqs)) t (share := false)
  let PbT := gPre.P.getArg! 1
  let hFun ← match tape.lams.size with
    | 1 => pure (fe gPre.uY uX gPre.Y (.lam `_ gPre.Y X .default) D lam C)
    | 2 =>
      let XX := Expr.forallE `_ X X .default
      pure (fe gPre.uY (← Sym.getLevel XX) gPre.Y (.lam `_ gPre.Y XX .default) D lam
        (.lam `dy gPre.Y (fe uX uX X (.lam `_ X X .default) (mkApp D (.bvar 0))
          (mkApp lam (.bvar 0)) C.bindingBody!) .default))
    | _ => unsupported root.p
  let cong := mkApp6 (mkConst ``congrArg [← Sym.getLevel PbT, gPre.uP]) PbT gPre.P D lam
    (mkApp mk a) hFun
  let v := mkApp6 (mkConst ``Eq.trans [gPre.uP]) gPre.P root.F'xdx root.qv o root.e' cong
  return bind (← newVar) `e (← mkAppS₂ gPre.eqP root.F'xdx o) v true

/-- The proof of `goalPre f'`: `revTransport R h A B` under the declarations, `A` the primal
telescope ending in the root's `e`, `B` the output telescope ending in `eRoot` (`rootEq`); kernel-only,
not hash-consed. -/
def revProof (bx : Binder) (goalPre f f' : Expr) (gPre : Pre) (root : Node) (eRoot : Binder) :
    FwdM Expr := do
  let s ← get
  let X := bx.type
  let N := s.decls.size
  let A ← closeTelescope (s.decls ++ #[bx] ++ s.eqA) root.e N (share := false)
  let B ← closeTelescope (s.decls ++ #[bx] ++ s.eqB ++ #[eRoot]) (.fvar eRoot.fvarId) N
    (share := false)
  let head ← mkAppNS (← mkConstS ``revTransport [← Sym.getLevel X, gPre.uY, gPre.uP])
    #[X, gPre.Y, gPre.P, goalPre, root.F, f, root.F', f', root.h]
  closeTelescope s.decls (mkApp2 (← closeTelescope s.decls head N (share := false)) A B)
    (share := false)

/-- `f'` and a proof of `goal f'` for `goal = @R K _ X _ _ Y _ _ f`, `R` a reverse relation (the
module doc); `simp` is the tier. There is no raw output (`normalize := false` is an error): a
reverse node's output is a closure value, not a term. Nothing is checked: the consumer's kernel
check is the only check. -/
def synthRev (goal : Expr) (normalize := true) (simp := true) : MetaM Result := SymM.run do
  unless normalize do throwError "data_synth: the reverse engine has no raw output"
  let insts ← instCacheSize
  let goal ← shareCommon goal
  let .app goalPre f := goal | throwError "data_synth: not a goal{indentExpr goal}"
  let some goalRel ← getRelDecl? goalPre.getAppFn.constName
    | throwError "data_synth: not a registered relation{indentExpr goal}"
  let (xn, X, body) ← match f with
    | .lam xn X body _ => pure (xn, X, body)
    | _ =>
      let .forallE xn X _ _ ← Sym.inferType f
        | throwError "data_synth: not a function{indentExpr f}"
      pure (xn, X, ← mkAppS f (← mkBVarS 0))
  let varBase ← mkFreshId
  let x ← mkFVarS ⟨.num varBase 0⟩
  let lctx := (← getLCtx).mkLocalDecl x.fvarId! xn X
  let simp? ← if simp && normalize then some <$> getSimpTheorems else pure none
  let ctx : Ctx :=
    { rel := goalRel, instArgs := ← goalRel.instArgs, goalPre, X, x, dx := none, xs := #[x]
      fRel? := none, varBase, normalize, simp? }
  -- under the engine's relation, with the conversion of the root if the goal is of another
  let core (conv? : Option ConvRule) (g : Pre) : FwdM Result := do
    let (vals, body) := peelLets body
    let nu ← letChain x X body vals
    let (nr, gPre) ← match conv? with
      | none => pure (nu, g)
      | some cr => pure (← convNode cr goalPre nu, ← getPre goalPre)
    let bx : Binder := { fvarId := x.fvarId!, name := xn, type := X }
    -- the data side, then the proof side on the tape
    let tape ← forceClosure nr X
    let (f', o) ← closeOut bx nr tape
    let eRoot ← rootEq gPre X nr tape o
    let proof ← revProof bx goalPre f f' gPre nr eRoot
    let s ← get
    let stats := { s.stats with
      templates := s.instTmpls.size, isDefEqFallbacks := (← getThe Sym.State).defEqI.toList.length
      instSyntheses := (← instCacheSize) - insts }
    return { «out» := f', proof, stats }
  let run : FwdM Result := do
    -- the engine's relation, the accumulating one: its `comp` rule composes it (`g`) with the
    -- sibling relation (`f`), as `HasRevFDerivUpdate.comp_rule` does; the goal's if it is one,
    -- else the source of the goal's conversion. `fRel?` is that sibling.
    let accumulating (c : CompRule) (rel : RelDecl) := c.gRel == rel.name && c.fRel != rel.name
    let cg ← compRuleOf goalRel
    let (rel, conv?) ← if accumulating cg goalRel then pure (goalRel, none) else do
      let some cv ← getLambdaRule? goalRel.name .conv
        | throwError "data_synth: {goalRel.name}: no accumulating relation to synthesize in"
      let some rel ← (cv.slotRels[0]?.map getRelDecl?).getD (pure none) | unsupported cv.fn
      pure (rel, some (← convRuleOf rel.name goalRel.name))
    let ce ← compRuleOf rel
    unless accumulating ce rel do
      throwError "data_synth: {rel.name}: its `comp` rule does not compose it with a sibling relation"
    let fRel? := some (ce.fRel, ← convRuleOf rel.name ce.fRel)
    let pre ← match conv? with
      | some cr => convPrefix cr cr.rule.pre cr.pf goalPre
      | none => pure goalPre
    let instArgs ← rel.instArgs
    withReader (fun c => { c with rel, instArgs, goalPre := pre, fRel? }) do
      core conv? (← canon (← getPre pre))
  (run ctx).run' { lctx }

end NumLeanAD.DataSynth
