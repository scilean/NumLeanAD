/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Fwd
public import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Reverse engine

`synthRev goal` for `goal = @R K _ X _ _ Y _ _ f` with `R` a reverse relation (`HasRevFDeriv`,
`HasRevFDerivUpdate`) returns `f'` and a proof of `goal f'`, for `f = fun x => let y₁ := v₁; …;
let yₙ := vₙ; body` (a `let` elsewhere: `letIn`, below).
The node machinery is the forward engine's (`Fwd.lean`), generalized to outputs with one binder
(`Pre.arity`, `Ctx.dx` optional). Every node is synthesized in the accumulating relation
`HasRevFDerivUpdate` (the one whose `comp` rule composes with itself); a `simple` rule on an
argument other than `x` goes through the `comp` rule with the `simple` rule of the relation of its
`f` premise (`HasRevFDeriv`), looked up with that relation's prefix for the slot (`Ctx.fRel?`,
`fSlot`), unless the argument is a projection chain of `x`, where the Update `simple` rule applies
at the component through `HasRevFDerivUpdate.restrict.<proj>` (`Fwd.restrictPieces`:
the context tuples of a let telescope and the packed pair of a fold are such chains); for a
`HasRevFDeriv` goal the conversion `toHasRevFDeriv` is applied to the root as one
more declaration (`convNode`, not counted in `Stats.nodes`).

The output of a reverse node is `(y, D)`: the emitter returns a pair whose second component is a
closure, kept as a value and never materialized by the node (`emitOutRev`: the node's `p` is
`(y, d)` with a placeholder `d`, under whose pointer the value is registered, so the next node's
output body finds the closure and replays it only where it applies it). On the proof side `B` binds
the kernel-only `D := raw.2`, the raw pullback lambda over the slots' `qv`, and `qv := (y, D)`, so
every proof term is O(1) per node (`outputRev`).

The root is finished in two parts behind one interface, the `Tape`, so that the proof shape can
be replaced without touching the emitter and tape code (the owner's guidance of 2026-10-14: the
shape below, opaque continuations, `hf'`, the `v` equalities, is provisional; revisited on
2026-11-10, `docs/design/engine.md`, "The kernel's cost"):

* the data side (`forceLevel`, `forceChain`, `closeOut`): the chain is forced level by level
  under fresh binders `dz` (and `dx` for an Update goal), with the tier on and the primal atoms
  declared, the cotangents passed as values (`(0, dc_k)` a virtual pair, `p₁`/`p₂`/`q` of a lift
  replayed on values, nothing bound for them) and each level's pullback `D^G_k` (the body root's
  `D_N` at the top) replayed once in its own `withTwins`, so that the tape is the levels' bindings in
  forcing order with per-level results `r_k`, twins and `H`s; `f'` is closed as `fun x => <primal
  bindings>; (y_root, fun dy … => <tape without its dead bindings>)`;
* the proof side (`cotangent`, `rootEq`, `revProof`): the kernel-only `dc_k` (`dc₀ := dx` or the
  conversion's `0`, `dc_{k+1} := p₁ (0, dc_k)` un-reduced) and per level `t_k : Prod.snd qv_k dz dc_k
  = r_k` from `Eq.refl D_k` at `Prod.snd qv_k = D_k`, the bridge `congrArg (Prod.snd qv_{k+1} dz)
  (Eq.refl dc_{k+1})`, `congrArg C_k t_{k+1}` and the level's twins' proof `s_k : C_k r_{k+1} = r_k`
  (`C_k` the context `D_k`'s body gives the continuation's result), whose junctions the kernel
  closes by one beta/zeta of `D_k` or of the lifted `D''` against syntactically equal terms (the
  invariant below; in particular `Prod.snd qv_j …` is never compared with `Prod.snd qv_i …` for
  `i ≠ j`, whose same-head argument comparison would compare the primals); `e'' : F'_root x =
  (y_root, fun dy … => tape)` comes from `e'_root : F'_root x = qv_root` by `congrArg (Prod.mk
  y_root)` of `funext (fun dy … => C)`, `C` the cotangent telescope ending in `t_root` (`t₀`, or
  stated at `D₀ dz dc₀` for an Update root), identified with `D_root dy … = tape dy …` by beta
  of the conversion's `D` and zeta, and the proof ends in `revTransport R h A B`, `A` as in
  forward and `B` ending in `e''`. `A`, `B` and `C` are split telescopes (`closeTelescope`'s
  `split`): the data their last equation's statement mentions first, the proofs and the kernel-only
  data in an inner block, so that the kernel removes no dead let from a type that mentions the tape.

Before the telescope is built, a value that depends on the variables and is used more than once is
let-bound (`shareLets`, E16): the reverse rules compose the pullbacks along the rule tree, so a
shared node is pulled back once per use (a fold whose result is consumed as `a.1` and `a.2` through
the `comp` rule with `Prod.fst`/`Prod.snd` ran its backward loop twice), while a `let` level sums
the cotangents of its variable and pulls back once; a value used once is left inlined, whose output
is the same.

A let telescope (`letChain`) is the chain of the Update `let_rule` over the live context of
each level (`liveSets`: the variables the rest of the program uses, the plan's domain
restriction), the value of each `let` and the body synthesized by the node machinery over the
context tuple (`withDomain`; the context variables are registered with the emitter as virtual
tuples, so the primal bindings are emitted over the atoms and the pullback chain stays lazy until
the root is forced), the continuation lifted from its live context to `Y × T(L_k)` by the
`proj_rule` where they differ (`liftCont`: `p₁`, `p₂`, `q` closed lambdas the emitter replays on
virtual tuples, `hp₁ : IsContinuousLinearMap K p₁` proved over the projection chains, `clmProof`,
and `hdec : Decomposition K p₁ p₂ q` by the `Decomposition` lemmas, `nextLayout`). The context
tuple `T(L_k)` is bracketed as a tree (`Layout`): the right-nested tuple, newest entry first, up to
three entries, and from the fourth on the new entry is pushed from the front down into the smaller
component (`Layout.push`, a `Reassoc`), a dead entry leaves along its path (`Layout.split`), and a
subtree that does not change is one node in both levels' layouts: one projection chain in `p₁`,
`p₂`, `q`, one tuple term, one set of instances (`blockInstsOf`). The depth of an entry is the
logarithm of the width, and a level costs that much, not the width (all bindings live, 32 of
them: synthesis 68.4 → 8.9 million heartbeats, kernel 34.9 → 5.3; 2026-11-12,
`docs/performance/engine.md`).
Proof side of the chain (the
plan's `### Spike` choice): each continuation `F_k` is an opaque alias `let F := (sealed value).1`
with `let dF : F = value := (sealed value).2` (`sealed` an `opaque` constant, `Binder.sealed`; a
continuation let-bound to its value is beta-reduced by the kernel through the whole chain, and the
nest `(fun F dF => …) value (Eq.refl value)` of the first design made the kernel instantiate the
rest of the proof once per level), `h_k` the let rule's instance at `value` transported by
`Eq.mpr (congrArg _ dF_k)`, and
`A` holds per level `e_k : F_k c_k = y_p := Eq.trans (congrFun dF_k c_k) (Eq.trans (congrArg (fun
y => Fc (y, c_k)) G_k.e) e_{k+1})`, whose junctions the kernel closes by βζ and projection
reduction without unfolding any `F` (`Fc` the lifted continuation `Fp_{k+1}`, let-bound, or
`F_{k+1}`); `F'_k`, `Fp`, `F''`, `h''` and the nodes stay let-bound. `B` holds per level
`e'_k : F'_k c_k = qv_k := Eq.trans (congrArg C₁ e'_G) (Eq.trans (congrArg C₂ (congrArg Fc'
(Eq.refl c'))) (congrArg C₂ e'_c))` (the spike's `vₖ`): `C₁` is the let rule's output body at `c_k`
as a function of its first let's value `G.F' c_k`, `C₂` the body after its first three lets (`x :=
qv_G`) as a function of the continuation's output `Fc' A`, `A = (qv_G.1, c_k)` the argument `C₁
qv_G` zeta-reduces to, `c'` the argument `e'_c` is stated at (`c_{k+1}`, or `(a_{k+1}, c_k)` when
the level is lifted, where `e''_{k+1} : F''_{k+1} (a_{k+1}, c_k) = qv''_{k+1}` comes the same way
from the proj rule's body: `Eq.trans (congrArg Cp (congrArg F'_{k+1} (Eq.refl c_{k+1}))) (congrArg
Cp e'_{k+1})` at `F'_{k+1} (p₁ (a_{k+1}, c_k)) = F'_{k+1} c_{k+1}`), and `D_k`'s value is stated in
the form `C₂ qv_c` reduces to (`df' := qv_c.2`, `dg' := qv_G.2`; the contexts and `D` are plain
instantiations of the rule's output, as the kernel's reducts of the let-bound `F'` are). Invariant,
kept by every equation of `A` and `B`: at every `Eq.trans` junction and in every `have`'s declared
type the two terms are syntactically equal after the kernel's top-level beta and zeta, or differ
only in a let-bound variable against its value or a projection of a known pair; in particular a
continuation's output `Fc' t` appears with the same `t` on both sides, since `whnf_core` reduces a
projection of `Fc' t` by unfolding the whole chain. The root's `e'` is `e'₀`. Measured (s5.4,
2026-10-15, two interleaved A/B cycles against the s5.3 root `e'₀ := Eq.refl` through `Bench.fast`,
kernel ms at n = 128 / 256 / 512, load 1–2, medians of three averaged over the cycles): let chain
623 / 2908 / 10815 against 525 / 1800 / 5661, diamond 743 / 2309 / 10277 against 580 / 1631 / 7189,
repeated squaring 783 / 2245 / 7269 against 661 / 1994 / 5646; synthesis within noise. The chain
costs ×1.3–1.9 at 512 and both shapes are superlinear (kernel exponents about 1.7 and 2.0): the
root `Eq.refl` is one linear def-eq of the output chain, and the telescope's body type refers to
its lets (the s3.1.2 diagnosis), which the chain's extra binders make worse. The superlinear part
of the chain was the kernel's and is gone since 2026-11-10 (the split telescopes and the flat
aliases: kernel heartbeats of the let chain at 64 / 128 / 256 / 512 from 1544 / 4022 / 11988 /
40011 thousand to 1066 / 2068 / 4100 / 8307, `docs/performance/engine.md`).

Premises under binders (Phase 5, s5): a `fn` rule's binder slot (the sum) and the `pi` rule use
the forward engine's scopes and families (`Fwd.lean`: `binderSlot`, `famNode`, `piNode`) with the
reverse output: the child body's root `(a, D)` is forced inside its scope under fresh binders
`dz dx` (`forceFam`, as `forceChain`'s `run` forces the body root, the tier on), the child's
program for the emitter is `fun ps => (a-program; (a, fun dz dx => tape))` (registered under the
family `qv`, whose replay inside the rule's pullback `fun dy dx => Fin.foldl n (fun dx i => let
ydf := qv i; ydf.2 (dy i) dx) dx` gives the fold with the tape inlined), and `B` holds the
families `tape := fun ps dz dx => <tape>`, `t : ∀ ps dz dx, Prod.snd (qv ps) dz dx = tape ps dz
dx` (`Eq.refl` at `Prod.snd qv = D` and the child's twins' proof) and the slot's family `qv' :=
fun ps => (qv.1, tape ps)`, with `F' ps x = qv' ps` by `t` under `funext`: no kernel comparison
goes through a child's chain, and the twin run, which keeps the family opaque inside a lambda, is
identified with the real one by beta, zeta and `qv'`'s binding. The rules' primal `∑ i, f x i` /
`fun i => f x i` is the family's primal `(qv i).1` for the emitter, bridged to `F x i` by the
relation's `val` (`nodePieces`' `hA`, `piNode`). A fold (s7, a packed slot, `Fwd.packedSlot`) forces
the body's pullback over the packed domain `X × A` (`forceFam` inside the scope: the tape takes
`dz : A` and `dxa : X × A`, whose projections it binds), and the rule's fold lambda replays it at
`(dx, 0)` (the tier is off inside the materialized lambda, so a `0 + …` of the accumulator's first
update stays).

A `let` under a binder (`visit`) is the application `letIn v (fun y => b)` (`AD/HasRevFDeriv.lean`)
through two ordinary rules. A value that depends on the variable goes through `letIn_rule`, the body
at a packed slot over `X × Y`, so that the cotangent of `y` is summed before it is pulled back
through the value, once; a constant value through `letIn_const_rule`, the body at a binder slot, so
that it is a parameter of the body and no cotangent of it exists. An alias and `let y := v; y` (what
`do` notation elaborates to) are no levels at all.

Raw output (`normalize := false`, the oracle's input): every node's and level's output is bound
as `let p := <the rule's output body over the slots' p>` (`outputRaw`, the forward engine's raw
path), the context tuples `c_k` are bound in `f'` too, nothing is forced, `f' = fun x => <raw
lets>; p₀` and `B` ends in the root's `e'`. `Stats` as forward; `emitNanos` includes the cotangent scope. A reverse node's emission is not
compiled and instantiated (`emitNode`): the closure's environment is not a term (`emitCached`
stays `0`).
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

/-- The reverse output side without normalization (`normalize := false`, the oracle's input, as the
forward engine's `emitOut` raw path): the raw body `raw`, over the slots' `qv` (which are their `p`
in this mode), bound as `let p := raw` in `f'` and `B`; `qv := p` and `e' := eB`. Returns `p`, the
binding and `e'`'s value. -/
def outputRaw (pre : Pre) (raw eB : Expr) : FwdM (Expr × Array Binder × Expr) := do
  let p ← newVar
  return (p, #[bind p `p pre.P raw], eB)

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
  let (p, qv, D, bs, bsB, e'v) ← if c.normalize then
      let (p, a, bs, eqs?) ← emitOutRev pre (raw.replaceFVar nu.qv nu.p)
      let (qv, D, bsB, e'v) ← outputRev pre F'x raw a eB #[nu] bs eqs?
      pure (p, qv, D, bs, bsB, e'v)
    else
      let (p, bs, e'v) ← outputRaw pre raw eB
      pure (p, p, p, bs, bs, e'v)
  let dF' := bind F' `F' pre.f'T (t.out.instantiateRev args)
  let dh := bind h `h (← mkAppS₂ pre.pre nu.F F') (← mkAppNS t.thm args) true
  let de' := bind e' `e (← mkAppS₂ pre.eqP F'x qv) e'v true
  modify fun s => { s with
    decls := s.decls.push dF' |>.push dh, outs := s.outs ++ bs, eqB := s.eqB ++ bsB |>.push de' }
  return { nu with p, qv, F', h, F'xdx := F'x, e', pre, D }

/-! ## The data side: the let telescope -/

/-- The top-level `let`s of a body (`mdata` too): their values, and the body after them. -/
partial def peelLets (e : Expr) (acc : Array Expr := #[]) : Array Expr × Expr :=
  match e with
  | .letE _ _ v b _ => peelLets b (acc.push v)
  | .mdata _ e => peelLets e acc
  | e => (acc, e)

/-! ## Sharing: a value used more than once is let-bound (E16) -/

/-- Whether `e` is a projection chain (of registered structures, possibly empty) of one of `vars`. -/
partial def isVarChain (st : StructTable) (vars : Array Expr) (e : Expr) : Bool :=
  if e.isFVar then vars.contains e
  else match st.projOf? e with
    | some (_, p) => isVarChain st vars p
    | none => false

/-- The state of `countShared`: the candidates with their occurrence count and the ordinal of
their first occurrence, the next ordinal, and per head constant which of its arguments are proofs
(`Prop`-typed binders), read once per run. -/
structure ShareCount where
  counts : Std.HashMap Expr (Nat × Nat) := {}
  next : Nat := 0
  propArgs : Std.HashMap Name (Array Bool) := {}

/-- Which of the first `n` binders of the constant `c` are propositions (the validity proof of
`getElem`, the membership proof of a loop body): a shared value inside a proof is never let-bound
(the rules hole their proof arguments, `Rule.proofArgs`, and the engine would visit the value). -/
def propArgMask (ref : IO.Ref ShareCount) (c : Name) (n : Nat) : FwdM (Array Bool) := do
  if let some m := (← ref.get).propArgs[c]? then return m
  let info ← getConstInfo c
  let m ← inCtx <| forallBoundedTelescope info.type n fun xs _ =>
    xs.mapM fun x => do Meta.isProp (← Meta.inferType x)
  ref.modify fun s => { s with propArgs := s.propArgs.insert c m }
  return m

/-- The occurrences of the candidate subterms of `e` for `shareLets`: an application without loose
bound variables that mentions one of the telescope's variables `vars` and is not a projection chain
of one, counted at every occurrence (the term is hash-consed, so a traversal by pointer would see
a shared subterm once) with the ordinal of its first occurrence; an application's spine is one
node, its head and its arguments that are not proofs (`propArgMask`) are visited. Returns whether
`e` mentions a variable outside a proof. -/
partial def countShared (vars : Array Expr) (ref : IO.Ref ShareCount) (e : Expr) : FwdM Bool := do
  match e with
  | .fvar _ => return vars.contains e
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let mask ← match f with
      | .const c _ => propArgMask ref c args.size
      | _ => pure #[]
    let mut dep ← countShared vars ref f
    for h : j in [0:args.size] do
      if mask[j]?.getD false then continue
      dep := (← countShared vars ref args[j]) || dep
    if dep && !e.hasLooseBVars && !isVarChain (← getStructTable) vars e then
      ref.modify fun s => match s.counts[e]? with
        | some (c, o) => { s with counts := s.counts.insert e (c + 1, o) }
        | none => { s with counts := s.counts.insert e (1, s.next), next := s.next + 1 }
    return dep
  | .lam _ t b _ | .forallE _ t b _ =>
    let d₁ ← countShared vars ref t
    let d₂ ← countShared vars ref b
    return d₁ || d₂
  | .letE _ t v b _ =>
    let d₁ ← countShared vars ref t
    let d₂ ← countShared vars ref v
    let d₃ ← countShared vars ref b
    return d₁ || d₂ || d₃
  | .mdata _ e | .proj _ _ e => countShared vars ref e
  | _ => return false

/-- Whether a shared value may be let-bound: its type is a `Type` that is not a function type (a
proposition, a function or a type is never a `let` level of the chain). -/
def shareOk (e : Expr) : FwdM Bool := do
  let ty ← inCtx (Sym.inferType e)
  if ty.isSort || ty.isForall then return false
  return !(← Sym.getLevel ty).isZero

/-- The let telescope `x; vals; body` (the values under `x` and the lets before them, the body
under all, as loose bound variables, `peelLets`) with every value that depends on the telescope's
variables and is used more than once let-bound (E16, `docs/design/engine-limits.md`): the reverse
rules compose the pullbacks along the rule tree, so a shared node (a fold whose result is consumed
as `a.1` and `a.2`, a residual `r` in `r * r`) is pulled back once per use, while the `let_rule`
sums the cotangents of a let-bound variable first and pulls back once. Rounds to a fixpoint: the
candidates (`countShared`: applications without loose bound variables, so a term under a binder
that reads the binder stays, one that does not is hoisted) that occur at least twice, are not
inside another such candidate and may be let-bound (`shareOk`), each bound right before the first
value or the body that mentions it, in order of first occurrence; a value used once is left
inlined (the engine's output of a single-use `let` is the inlined one). The telescope is worked on
with fresh variables declared in the engine's context, abstracted back at the end. -/
def shareLets (x : Expr) (vals₀ : Array Expr) (body₀ : Expr) : FwdM (Array Expr × Expr) := do
  let mut vars : Array Expr := #[x]
  let mut vals : Array Expr := #[]
  for v in vals₀ do
    let v := v.instantiateRev vars
    let y ← mkFVarS (← mkFreshFVarId)
    let ty ← inCtx (Sym.inferType v)
    modify fun s => { s with lctx := s.lctx.mkLocalDecl y.fvarId! `y ty }
    vals := vals.push v
    vars := vars.push y
  let mut body := body₀.instantiateRev vars
  let mut changed := false
  let ref ← IO.mkRef ({} : ShareCount)
  repeat
    let comps := vals.push body
    ref.modify fun s => { s with counts := {}, next := 0 }
    for c in comps do discard <| countShared vars ref c
    let mut all : Array (Expr × Nat) := #[]
    for (e, (c, o)) in (← ref.get).counts do
      if c ≥ 2 && (← shareOk e) then all := all.push (e, o)
    let maximal := all.filter fun (e, _) =>
      !all.any fun (e', _) => e' != e && (e'.find? (· == e)).isSome
    if maximal.isEmpty then break
    changed := true
    let cands := maximal.qsort (·.2 < ·.2)
    -- the position of each candidate: the first component that mentions it
    let pos (e : Expr) : Nat := (comps.findIdx? fun c => (c.find? (· == e)).isSome).getD vals.size
    let mut vars' : Array Expr := #[x]
    let mut vals' : Array Expr := #[]
    let mut comps := comps
    for k in [0:comps.size] do
      for (e, _) in cands do
        if pos e == k then
          let y ← mkFVarS (← mkFreshFVarId)
          let ty ← inCtx (Sym.inferType e)
          modify fun s => { s with lctx := s.lctx.mkLocalDecl y.fvarId! `y ty }
          vals' := vals'.push e
          vars' := vars'.push y
          comps := comps.map fun c => c.replace fun e' => if e' == e then some y else none
      if k + 1 < comps.size then
        vals' := vals'.push comps[k]!
        vars' := vars'.push vars[k + 1]!
    vars := vars'
    vals := vals'
    body := comps.back!
  unless changed do return (vals₀, body₀)
  let mut res : Array Expr := #[]
  for k in [0:vals.size] do
    res := res.push (← shareCommon (vals[k]!.abstract (vars.extract 0 (k + 1))))
  return (res, ← shareCommon (body.abstract vars))

/-- Whether `v` is a variable or a projection chain of one (`p.1`, `p.2.1`, `Prod.fst p`): an alias,
which costs nothing to substitute. -/
partial def isAliasValue (v : Expr) : Bool :=
  match v with
  | .bvar _ | .fvar _ => true
  | .proj _ _ e => isAliasValue e
  | .mdata _ e => isAliasValue e
  | _ =>
    (v.isAppOfArity ``Prod.fst 3 || v.isAppOfArity ``Prod.snd 3 ||
      v.isAppOfArity ``MProd.fst 3 || v.isAppOfArity ``MProd.snd 3) && isAliasValue v.appArg!

/-- The top-level `let`s of `e` inlined when they are no level of the chain: a value whose type is no
normed group (a `let nw : ℕ := d + m + 1`; the `let_rule` states levels over normed groups, and such
a value does not depend on the variable, else no rule applies to it at all), and an alias, a
variable or a projection chain of one (`let mut s := st` in a primitive over the tuple of its
arguments, `have s := p.1`): as a level it got a cotangent of its own, seeded with `0` and added
back into the variable's at the end, a whole-tensor add per call (`writeLayer`,
`docs/performance/primals.md`, 2026-11-17, E12); substituted, its uses pull back through the projection
directly. -/
partial def inlineDiscrete (e : Expr) : FwdM Expr := do
  match e with
  | .letE n T v b nd =>
    unless (← isDiscrete T) || isAliasValue v do return .letE n T v (← inlineDiscrete b) nd
    inlineDiscrete (b.instantiate1 v)
  | .mdata _ e => inlineDiscrete e
  | e => return e

/-! ## The bracketing of the context tuple -/

/-- The bracketing of the context tuple of a let level: a tree over the positions of its entries
(`0` is `x`, `j` the `j`-th `let`), a node with its type and, for a pair, `Prod.mk` at its
components' types. `id` identifies a node: a leaf's is its position, a pair's is fresh
(`Layout.mkNode`), and the layouts of consecutive levels share the subtrees they have in common, so
that an unchanged part of the context is one projection chain, one term and one identity whatever
its size. Up to three entries the tree is the right-nested tuple, newest entry first; a fourth and
later one is pushed from the front down into the smaller component (`Layout.push`), so the depth of
an entry is logarithmic in the largest width the telescope has had
(`docs/design/engine.md`: a right-nested context made an access as deep as the tuple). -/
inductive Layout where
  | leaf (j : Nat) (ty : Expr)
  | node (id : Nat) (l r : Layout) (ty mk : Expr) (size : Nat)
  deriving Inhabited

namespace Layout

def id : Layout → Nat
  | leaf j _ => j
  | node i .. => i

def ty : Layout → Expr
  | leaf _ t => t
  | node _ _ _ t _ _ => t

def size : Layout → Nat
  | leaf .. => 1
  | node _ _ _ _ _ n => n

/-- The pair of `l` and `r`, with a fresh identity (the state: the next one). -/
def mkNode (l r : Layout) : StateT Nat FwdM Layout := do
  let (ty, mk) ← mkProd l.ty r.ty
  -- the pair's instances from its components' (`blockInstsOf`), before a lemma asks for them
  discard <| blockInstsOf ty
  let i ← modifyGet fun i => (i, i + 1)
  return .node i l r ty mk (l.size + r.size)

/-- `Prod.fst`/`Prod.snd` (`i = 0`/`1`) of `e : n.ty` for a pair `n` (a plain term). -/
def proj (n : Layout) (i : Nat) (e : Expr) : Expr :=
  match n with
  | node _ l r _ mk _ =>
    mkApp3 (mkConst (if i == 0 then ``Prod.fst else ``Prod.snd) mk.getAppFn.constLevels!) l.ty r.ty e
  | leaf .. => e

/-- The projection chains of all the subtrees of `L` from `e : L.ty`, by identity (shared open
terms). -/
partial def chainsFrom (L : Layout) (e : Expr) (acc : Std.HashMap Nat Expr := {}) :
    FwdM (Std.HashMap Nat Expr) := do
  let acc := acc.insert L.id e
  match L with
  | leaf .. => return acc
  | node _ l r _ _ _ =>
    let acc ← l.chainsFrom (← mkProj l.ty r.ty e 0) acc
    r.chainsFrom (← mkProj l.ty r.ty e 1) acc

/-- The tuple of `L` with the subtrees `src` has taken whole (by identity) and the others paired
(plain `Prod.mk` applications): the reassembly of a context from the parts of others. -/
partial def termFrom (L : Layout) (src : Nat → Option Expr) : FwdM Expr := do
  if let some e := src L.id then return e
  match L with
  | leaf j _ => throwError "data_synth: the context entry {j} has no source"
  | node _ l r _ mk _ => return mkApp2 mk (← l.termFrom src) (← r.termFrom src)

/-- The tuples of `L` over the entries' `leaf j` (in `A` the atoms, in `B` the emitted primals),
cached by node: a level's tuple shares the unchanged subtrees' with the level before. -/
partial def tuples (L : Layout) (leaf : Nat → Expr × Expr)
    (cache : Std.HashMap Nat (Expr × Expr)) : (Expr × Expr) × Std.HashMap Nat (Expr × Expr) :=
  match L with
  | .leaf j _ => (leaf j, cache)
  | .node i l r _ mk _ =>
    match cache[i]? with
    | some v => (v, cache)
    | none =>
      let ((la, lb), cache) := l.tuples leaf cache
      let ((ra, rb), cache) := r.tuples leaf cache
      let v := (mkApp2 mk la ra, mkApp2 mk lb rb)
      (v, cache.insert i v)

/-- The value of the tuple of `L` over the entries' values, cached by node. -/
partial def value (L : Layout) (leaf : Nat → Value) (cache : Std.HashMap Nat Value) :
    Value × Std.HashMap Nat Value :=
  match L with
  | .leaf j _ => (leaf j, cache)
  | .node i l r _ mk _ =>
    match cache[i]? with
    | some v => (v, cache)
    | none =>
      let (lv, cache) := l.value leaf cache
      let (rv, cache) := r.value leaf cache
      let v := Value.ctor mk #[lv, rv]
      (v, cache.insert i v)

end Layout

/-- The positions (`d - i` for the loose bound variable `i`: `0` is `x`, `j` the `j`-th `let`) of
the source variables that `e`, under `x` and `d` lets, uses. -/
partial def usedPositions (e : Expr) (d : Nat) : Std.HashSet Nat := go e 0 {}
where
  go (e : Expr) (under : Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
    if !e.hasLooseBVars then acc else
    match e with
    | .bvar i => if under ≤ i then acc.insert (d - (i - under)) else acc
    | .app f a => go a under (go f under acc)
    | .lam _ t b _ | .forallE _ t b _ => go b (under + 1) (go t under acc)
    | .letE _ t v b _ => go b (under + 1) (go v under (go t under acc))
    | .mdata _ e | .proj _ _ e => go e under acc
    | _ => acc

/-- The live sets `L₀ … Lₙ` of a telescope (module doc): `Lₙ` the body's variables, `L_k` those
of `v_{k+1}, …, body` among `x, y₁ … y_k` (`(L_{k+1} \ {k+1}) ∪ used(v_{k+1})`), each in decreasing
position, never empty (`{x}` then), `L₀ = {x}`. -/
def liveSets (vals : Array Expr) (body : Expr) : Array (Array Nat) := Id.run do
  let n := vals.size
  let mut Ls : Array (Array Nat) := Array.replicate (n + 1) #[]
  let mut live := usedPositions body n
  for i in [0:n+1] do
    let k := n - i
    if k < n then
      live := live.erase (k + 1)
      for j in usedPositions vals[k]! k do live := live.insert j
    let L := if k == 0 || live.isEmpty then #[0] else live.toArray.qsort (· > ·)
    Ls := Ls.set! k L
    live := Std.HashSet.ofArray L
  return Ls

/-! ## The proof side of the let telescope: the output contexts (module doc) -/

/-- `e` with its first `n` leading `let`s zeta-reduced (`mdata` stripped). -/
def zetaLets (e : Expr) (n : Nat) : Expr := Id.run do
  let mut e := e.consumeMData
  for _ in [0:n] do
    e := (e.letBody!.instantiate1 e.letValue!).consumeMData
  return e

/-- `fun q => let x := q; rest` from `let x := v; rest`: the body as a function of its first let's
value (the spike's `abstractLet`); `e` is closed. -/
def abstractLet (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE nm ty _ rest nd =>
    .lam `q ty (.letE nm ty (.bvar 0) (rest.liftLooseBVars 1 1) nd) .default
  | e => e

/-- The primal of a reverse node's output: the emitted primal `a` of `p = (a, d)`, or in raw mode
(`p` the variable bound to the raw pair) its `Prod.fst`. -/
def primalOf (n : Node) : FwdM Expr := do
  if (← read).normalize then return n.p.getArg! 2
  mkProj n.pre.Y (n.pre.P.getArg! 1) n.p 0

/-- A let level `k < n` of the chain as the tape and the cotangent telescope see it (module doc):
the context types `T = T(L_k)` and `T₁ = T(L_{k+1})`, the output `Gp` of the node `G_k` (whose
registered pair's closure is the pullback `D^G_k`), the level's `qv_k` and `D_k` with `D_k`'s
value (the let rule's pullback `fun dz dx => …` over `qv_c.2` and `qv_G.2`) and type `PbT`, and,
when the continuation was lifted, `(p₁, p₂, q, D''v)` with `D''v` the value of the lifted `D''`. -/
structure ChainLevel where
  (T T₁ Gp qv D Dv PbT : Expr)
  lift? : Option (Expr × Expr × Expr × Expr)
  deriving Inhabited

/-! ## The lift's `hp₁ : IsContinuousLinearMap K p₁` -/

/-- The universe levels of the constant `c` at the type arguments `tys` (its `Type _`-typed
binders, in order): each universe parameter is the level of the first type binder it is the sort
of. The index is read once per run (`State.typeLevels`). -/
def levelsOfTypes (c : Name) (tys : Array Expr) : FwdM (List Level) := do
  let idx ← match (← get).typeLevels.find? c with
    | some i => pure i
    | none =>
      let ci ← getConstInfo c
      let mut ty := ci.type
      let mut sorts : Array Name := #[]
      while ty.isForall do
        if let .sort (.succ (.param p)) := ty.bindingDomain! then sorts := sorts.push p
        ty := ty.bindingBody!
      let mut i := #[]
      for p in ci.levelParams do
        let some j := sorts.idxOf? p
          | throwError "data_synth: {c}: the universe {p} is not the sort of a type binder"
        i := i.push j
      modify fun s => { s with typeLevels := s.typeLevels.insert c i }
      pure i
  idx.toList.mapM fun j => do
    let some u := (← Sym.getLevel tys[j]!).dec | unsupported tys[j]!
    pure u

/-- The instances `TopologicalSpace T`, `AddCommMonoid T` and `Module K T` of a type of the
lift's tuples, by the pointer of `T`: synthesized once per leaf type (`synthInst`), and for a
`Prod` the product instances (`instTopologicalSpaceProd`, `Prod.instAddCommMonoid`,
`Prod.instModule`) of the components', the form the lemmas' premises have, so that inside the proof
every premise matches its hypothesis syntactically. -/
partial def clmInsts (K semK T : Expr) : FwdM (Expr × Expr × Expr) := do
  if let some r := (← get).clmInsts[(⟨T⟩ : ExprPtr)]? then return r
  -- `c` at the levels of `tys`: a kernel-only instance (`mkConst`) or a shared class type
  let inst (c : Name) (tys args : Array Expr) : FwdM Expr :=
    return mkAppN (mkConst c (← levelsOfTypes c tys)) args
  let cls (c : Name) (tys args : Array Expr) : FwdM Expr := do
    mkAppNS (← mkConstS c (← levelsOfTypes c tys)) args
  let r ← if T.isAppOfArity ``Prod 2 then
      let (A, B) := (T.appFn!.appArg!, T.appArg!)
      let (tA, aA, mA) ← clmInsts K semK A
      let (tB, aB, mB) ← clmInsts K semK B
      pure (← inst `instTopologicalSpaceProd #[A, B] #[A, B, tA, tB],
        ← inst `Prod.instAddCommMonoid #[A, B] #[A, B, aA, aB],
        ← inst `Prod.instModule #[K, A, B] #[K, A, B, semK, aA, aB, mA, mB])
    else
      let t ← synthInst (← cls `TopologicalSpace #[T] #[T])
      let a ← synthInst (← cls `AddCommMonoid #[T] #[T])
      let m ← synthInst (← cls `Module #[K, T] #[K, T, semK, a])
      pure (t, a, m)
  modify fun s => { s with clmInsts := s.clmInsts.insert ⟨T⟩ r }
  return r

/-- `IsContinuousLinearMap K (fun yc : X => b)` for the body `b` of a lift's `p₁`
(`Layout.termFrom`: `Prod.fst`/`Prod.snd` chains from the bound variable, assembled by `Prod.mk`): a
term over `IsContinuousLinearMap.{id_rule, fst_rule, snd_rule, prod_mk_rule}` with the instances of
`clmInsts`; `none` for a body of another shape. -/
partial def clmBody (K semK X : Expr) (b : Expr) : FwdM (Option Expr) := do
  let (tX, aX, mX) ← clmInsts K semK X
  let lem (c : Name) (tys : Array Expr) : FwdM Expr := return mkConst c (← levelsOfTypes c tys)
  if b == .bvar 0 then
    return some (mkApp6 (← lem `NumLeanAD.IsContinuousLinearMap.id_rule #[K, X]) K semK X tX aX mX)
  let proj := b.isAppOfArity ``Prod.fst 3 || b.isAppOfArity ``Prod.snd 3
  unless proj || b.isAppOfArity ``Prod.mk 4 do return none
  let (A, B) := (b.getArg! 0, b.getArg! 1)
  let (tA, aA, mA) ← clmInsts K semK A
  let (tB, aB, mB) ← clmInsts K semK B
  let args := #[K, semK, X, tX, aX, mX, A, tA, aA, mA, B, tB, aB, mB]
  let fn (e : Expr) : Expr := .lam `yc X e .default
  if proj then
    let some pe ← clmBody K semK X (b.getArg! 2) | return none
    let c := if b.isAppOf ``Prod.fst then `NumLeanAD.IsContinuousLinearMap.fst_rule
      else `NumLeanAD.IsContinuousLinearMap.snd_rule
    return some (mkAppN (← lem c #[K, X, A, B]) (args ++ #[fn (b.getArg! 2), pe]))
  let some pa ← clmBody K semK X (b.getArg! 2) | return none
  let some pc ← clmBody K semK X (b.getArg! 3) | return none
  return some (mkAppN (← lem `NumLeanAD.IsContinuousLinearMap.prod_mk_rule #[K, X, A, B])
    (args ++ #[fn (b.getArg! 2), pa, fn (b.getArg! 3), pc]))

/-- The proof of the lift's `hp₁ : IsContinuousLinearMap K p₁` at the rule's arguments (`ty`:
`@IsContinuousLinearMap K _ X … X₁ … p₁`), built by `clmBody` once per `p₁` (by pointer: the let
chain lifts with the same `p₁` at every level, so the kernel infers one term once). `ty`'s
instances are the rule's, derived from the normed structures; the term's are the lemmas' (the
leaves synthesized, the products structural): the kernel identifies the two forms once per type.
The term has no `sorry`, so `addDecl`'s scan of the proof for one (a quarter of the kernel column
of the Phase 6 profile) does not run. A `hp₁` of another form (another relation's `proj` rule)
goes to `discharge` as before. -/
def clmProof (ty : Expr) : FwdM Expr := do
  unless ty.isAppOfArity `NumLeanAD.IsContinuousLinearMap 11 && (ty.getArg! 10).isLambda do
    return ← discharge ty (← projRule).rule.thmName
  let (K, X, p₁) := (ty.getArg! 0, ty.getArg! 2, ty.getArg! 10)
  if let some p := (← get).clmProofs[(⟨p₁⟩ : ExprPtr)]? then return p
  let semK ← synthInst (← mkAppNS (← mkConstS `Semiring (← levelsOfTypes `Semiring #[K])) #[K])
  let some p ← clmBody K semK X p₁.bindingBody!
    | return ← discharge ty (← projRule).rule.thmName
  modify fun s => { s with clmProofs := s.clmProofs.insert ⟨p₁⟩ p }
  return p

/-- A lemma `c` applied to the arguments `assign` gives by binder name (the types, the maps and
the hypothesis of a `Decomposition` lemma), the other binders instances: one of `known` whose type
is the binder's, else synthesized (`synthInst`); the universe levels are the type arguments'
(`levelsOfTypes`). Kernel-only. -/
def instLemma (c : Name) (assign : Name → Option Expr) (known : Array Expr) : FwdM Expr := do
  let ci ← getConstInfo c
  let mut ty := ci.type
  let mut tys := #[]
  while ty.isForall do
    if let .sort (.succ (.param _)) := ty.bindingDomain! then
      let some v := assign ty.bindingName!
        | throwError "data_synth: {c}: no value for the type {ty.bindingName!}"
      tys := tys.push v
    ty := ty.bindingBody!
  let us ← levelsOfTypes c tys
  let knownTys ← known.mapM fun k => inCtx (Sym.inferType k)
  let mut rest := ci.type.instantiateLevelParams ci.levelParams us
  let mut args := #[]
  while rest.isForall do
    let d := rest.bindingDomain!
    let v ← match assign rest.bindingName! with
      | some v => pure v
      | none =>
        match knownTys.findIdx? (· == d) with
        | some i => pure known[i]!
        | none => synthInst (← shareCommon d)
    args := args.push v
    rest := rest.bindingBody!.instantiate1 v
  return mkAppN (mkConst c us) args

/-- A layout split into its live and its dead entries (`Layout.split`): the two parts (`none` if
there is none), and for a layout with both the maps `p₁`, `p₂`, `q` in the form the lemmas of
`Decomposition` state them (the parts' maps applied, not reduced: the form the kernel infers) with
the proof of `Decomposition K p₁ p₂ q`. -/
structure Split where
  live? : Option Layout
  dead? : Option Layout
  dec? : Option (Expr × Expr × Expr × Expr) := none

/-- `d` split by `live` (module doc): a subtree all live or all dead goes whole to its side, and a
pair with both is the lemma of its case on its components' splits: `Decomposition.fst`/`snd` (one
component live, the other dead), `consLive`/`consDead`/`snocLive`/`snocDead` (one component whole,
the other split), `prod` (both split). The parts are new nodes only along the paths to the entries
that changed sides. `known` holds the instance of `K`. -/
partial def Layout.split (K : Expr) (known : Array Expr) (live : Nat → Bool) (d : Layout) :
    StateT Nat FwdM Split := do
  match d with
  | .leaf j _ => return if live j then { live? := some d, dead? := none }
      else { live? := none, dead? := some d }
  | .node _ l r _ mk _ =>
    let sl ← l.split K known live
    let sr ← r.split K known live
    let asg (m : List (Name × Expr)) : Name → Option Expr := fun n => (((`K, K) :: m).lookup n)
    let lam (n : Name) (T body : Expr) : Expr := .lam n T body .default
    let lam₂ (A B body : Expr) : Expr := .lam `a A (.lam `b B body .default) .default
    let (x, a, b) : Expr × Expr × Expr := (.bvar 0, .bvar 1, .bvar 0)
    let (x₁, x₂) := (d.proj 0 x, d.proj 1 x)
    match sl.live?, sl.dead?, sr.live?, sr.dead? with
    | some _, none, some _, none => return { live? := some d, dead? := none }
    | none, some _, none, some _ => return { live? := none, dead? := some d }
    | some _, none, none, some _ =>
      let h ← instLemma `NumLeanAD.Decomposition.fst (asg [(`X, l.ty), (`Y, r.ty)]) known
      return { live? := some l, dead? := some r
               dec? := some (lam `xy d.ty x₁, lam `xy d.ty x₂, lam₂ l.ty r.ty (mkApp2 mk a b), h) }
    | none, some _, some _, none =>
      let h ← instLemma `NumLeanAD.Decomposition.snd (asg [(`X, l.ty), (`Y, r.ty)]) known
      return { live? := some r, dead? := some l
               dec? := some (lam `xy d.ty x₂, lam `xy d.ty x₁, lam₂ r.ty l.ty (mkApp2 mk b a), h) }
    | some _, none, some rl, some rd =>
      let some (p₁, p₂, q, h) := sr.dec? | unsupported d.ty
      let lv ← Layout.mkNode l rl
      let pf ← instLemma `NumLeanAD.Decomposition.consLive (asg [(`Y, l.ty), (`X, r.ty),
        (`X₁, rl.ty), (`X₂, rd.ty), (`p₁, p₁), (`p₂, p₂), (`q, q), (`h, h)]) known
      let .node _ _ _ _ mkL _ := lv | unsupported d.ty
      return { live? := some lv, dead? := some rd
               dec? := some (lam `yx d.ty (mkApp2 mkL x₁ (mkApp p₁ x₂)), lam `yx d.ty (mkApp p₂ x₂),
                 lam₂ lv.ty rd.ty (mkApp2 mk (lv.proj 0 a) (mkApp2 q (lv.proj 1 a) b)), pf) }
    | none, some _, some rl, some rd =>
      let some (p₁, p₂, q, h) := sr.dec? | unsupported d.ty
      let dd ← Layout.mkNode l rd
      let pf ← instLemma `NumLeanAD.Decomposition.consDead (asg [(`Y, l.ty), (`X, r.ty),
        (`X₁, rl.ty), (`X₂, rd.ty), (`p₁, p₁), (`p₂, p₂), (`q, q), (`h, h)]) known
      let .node _ _ _ _ mkD _ := dd | unsupported d.ty
      return { live? := some rl, dead? := some dd
               dec? := some (lam `yx d.ty (mkApp p₁ x₂), lam `yx d.ty (mkApp2 mkD x₁ (mkApp p₂ x₂)),
                 lam₂ rl.ty dd.ty (mkApp2 mk (dd.proj 0 b) (mkApp2 q a (dd.proj 1 b))), pf) }
    | some ll, some ld, some _, none =>
      let some (p₁, p₂, q, h) := sl.dec? | unsupported d.ty
      let lv ← Layout.mkNode ll r
      let pf ← instLemma `NumLeanAD.Decomposition.snocLive (asg [(`X, l.ty), (`Y, r.ty),
        (`X₁, ll.ty), (`X₂, ld.ty), (`p₁, p₁), (`p₂, p₂), (`q, q), (`h, h)]) known
      let .node _ _ _ _ mkL _ := lv | unsupported d.ty
      return { live? := some lv, dead? := some ld
               dec? := some (lam `xy d.ty (mkApp2 mkL (mkApp p₁ x₁) x₂), lam `xy d.ty (mkApp p₂ x₁),
                 lam₂ lv.ty ld.ty (mkApp2 mk (mkApp2 q (lv.proj 0 a) b) (lv.proj 1 a)), pf) }
    | some ll, some ld, none, some _ =>
      let some (p₁, p₂, q, h) := sl.dec? | unsupported d.ty
      let dd ← Layout.mkNode ld r
      let pf ← instLemma `NumLeanAD.Decomposition.snocDead (asg [(`X, l.ty), (`Y, r.ty),
        (`X₁, ll.ty), (`X₂, ld.ty), (`p₁, p₁), (`p₂, p₂), (`q, q), (`h, h)]) known
      let .node _ _ _ _ mkD _ := dd | unsupported d.ty
      return { live? := some ll, dead? := some dd
               dec? := some (lam `xy d.ty (mkApp p₁ x₁), lam `xy d.ty (mkApp2 mkD (mkApp p₂ x₁) x₂),
                 lam₂ ll.ty dd.ty (mkApp2 mk (mkApp2 q a (dd.proj 0 b)) (dd.proj 1 b)), pf) }
    | some ll, some ld, some rl, some rd =>
      let some (p₁, p₂, q, h) := sl.dec? | unsupported d.ty
      let some (r₁, r₂, t, h') := sr.dec? | unsupported d.ty
      let lv ← Layout.mkNode ll rl
      let dd ← Layout.mkNode ld rd
      let pf ← instLemma `NumLeanAD.Decomposition.prod (asg [(`X, l.ty), (`Y, r.ty),
        (`X₁, ll.ty), (`X₂, ld.ty), (`Y₁, rl.ty), (`Y₂, rd.ty), (`p₁, p₁), (`p₂, p₂), (`q, q),
        (`h, h), (`r₁, r₁), (`r₂, r₂), (`s, t), (Name.mkSimple "h'", h')]) known
      let (.node _ _ _ _ mkL _, .node _ _ _ _ mkD _) := (lv, dd) | unsupported d.ty
      return { live? := some lv, dead? := some dd
               dec? := some (lam `xy d.ty (mkApp2 mkL (mkApp p₁ x₁) (mkApp r₁ x₂)),
                 lam `xy d.ty (mkApp2 mkD (mkApp p₂ x₁) (mkApp r₂ x₂)),
                 lam₂ lv.ty dd.ty (mkApp2 mk (mkApp2 q (lv.proj 0 a) (dd.proj 0 b))
                   (mkApp2 t (lv.proj 1 a) (dd.proj 1 b))), pf) }
    | _, _, _, _ => unsupported d.ty

/-- The entry `y` in front of the tuple `s` (`src = (y, s)`) pushed down into it (`Layout`): the
new layout, and unless it is `src` the maps `r`, `r'` between the two with the proof of
`Reassoc K r r'` (`Reassoc.pushL`/`pushR` one level, `mapL`/`mapR` the rest of the way inside the
component, `comp`), in the lemmas' form. A tuple of up to two entries takes the new one in front. -/
partial def Layout.push (K : Expr) (known : Array Expr) (src y s : Layout) :
    StateT Nat FwdM (Layout × Option (Expr × Expr × Expr)) := do
  let .node _ a b _ _ _ := s | return (src, none)
  if s.size ≤ 2 then return (src, none)
  let asg (m : List (Name × Expr)) : Name → Option Expr := fun n => (((`K, K) :: m).lookup n)
  let lam (T body : Expr) : Expr := .lam `p T body .default
  let p : Expr := .bvar 0
  let mkOf (n : Layout) : Expr := match n with | .node _ _ _ _ mk _ => mk | .leaf .. => default
  let left := a.size ≤ b.size
  -- one level: `(y, (a, b)) ↦ ((y, a), b)` or `(a, (y, b))`
  let inner ← if left then Layout.mkNode y a else Layout.mkNode y b
  let mid ← if left then Layout.mkNode inner b else Layout.mkNode a inner
  let (py, ps) := (src.proj 0 p, src.proj 1 p)
  let (r₀, r₀') := if left then
      (lam src.ty (mkApp2 (mkOf mid) (mkApp2 (mkOf inner) py (s.proj 0 ps)) (s.proj 1 ps)),
        lam mid.ty (mkApp2 (mkOf src) (inner.proj 0 (mid.proj 0 p))
          (mkApp2 (mkOf s) (inner.proj 1 (mid.proj 0 p)) (mid.proj 1 p))))
    else
      (lam src.ty (mkApp2 (mkOf mid) (s.proj 0 ps) (mkApp2 (mkOf inner) py (s.proj 1 ps))),
        lam mid.ty (mkApp2 (mkOf src) (inner.proj 0 (mid.proj 1 p))
          (mkApp2 (mkOf s) (mid.proj 0 p) (inner.proj 1 (mid.proj 1 p)))))
  let h₀ ← instLemma (if left then `NumLeanAD.Reassoc.pushL else `NumLeanAD.Reassoc.pushR)
    (asg [(`Y, y.ty), (`A, a.ty), (`B, b.ty)]) known
  -- the rest of the way, inside the component
  let (inner', sub?) ← Layout.push K known inner y (if left then a else b)
  let some (ri, ri', hi) := sub? | return (mid, some (r₀, r₀', h₀))
  let res ← if left then Layout.mkNode inner' b else Layout.mkNode a inner'
  let (m, m') := if left then
      (lam mid.ty (mkApp2 (mkOf res) (mkApp ri (mid.proj 0 p)) (mid.proj 1 p)),
        lam res.ty (mkApp2 (mkOf mid) (mkApp ri' (res.proj 0 p)) (res.proj 1 p)))
    else
      (lam mid.ty (mkApp2 (mkOf res) (mid.proj 0 p) (mkApp ri (mid.proj 1 p))),
        lam res.ty (mkApp2 (mkOf mid) (res.proj 0 p) (mkApp ri' (res.proj 1 p))))
  let hm ← if left then
      instLemma `NumLeanAD.Reassoc.mapL (asg [(`A, inner.ty), (`B, b.ty),
        (Name.mkSimple "A'", inner'.ty), (`r, ri), (Name.mkSimple "r'", ri'), (`h, hi)]) known
    else
      instLemma `NumLeanAD.Reassoc.mapR (asg [(`A, a.ty), (`B, inner.ty),
        (Name.mkSimple "B'", inner'.ty), (`r, ri), (Name.mkSimple "r'", ri'), (`h, hi)]) known
  let hc ← instLemma `NumLeanAD.Reassoc.comp (asg [(`A, src.ty), (Name.mkSimple "A'", mid.ty),
    (`B, res.ty), (`r, r₀), (Name.mkSimple "r'", r₀'), (`h, h₀), (`t, m),
    (Name.mkSimple "t'", m'), (Name.mkSimple "h'", hm)]) known
  return (res, some (lam src.ty (mkApp m (mkApp r₀ p)), lam res.ty (mkApp r₀' (mkApp m' p)), hc))

/-- What `liftCont` needs of a level whose context is not the pair `(y, c)` of the `let` rule: the
maps `p₁ : Y × T(L_k) → T(L_{k+1})`, `p₂` onto the dead entries (`PUnit` if there is none) and
`q` back, as projection chains and pairs (the form the emitter replays on virtual tuples and
`clmProof` reads), the two types, and the proof of `Decomposition K p₁ p₂ q`, whose statement has
the maps in the lemmas' form: the kernel identifies the two by beta and projection reduction. -/
structure LiftData where
  (p₁ p₂ q T₁ TD hdec : Expr)
  deriving Inhabited

/-- The context of level `k + 1` from that of level `k` (`lay`) and the new entry `y`, with the
live entries `live`: `d = (y, lay)` is split (`Layout.split`), and the new entry, if it is live and
not alone, is pushed down into the live part (`Layout.push`). Returns the new layout and the
lift's data unless the layout is `d` itself (nothing dead, nothing pushed: the `let` rule's pair). -/
def nextLayout (K : Expr) (known : Array Expr) (y lay : Layout) (live : Nat → Bool) :
    StateT Nat FwdM (Layout × Option LiftData) := do
  let d ← Layout.mkNode y lay
  let sp ← d.split K known live
  let some lv := sp.live? | unsupported d.ty
  -- the push of the new entry
  let (T₁, re?) ← match lv with
    | .node _ l s _ _ _ => if l.id == y.id then Layout.push K known lv l s else pure (lv, none)
    | .leaf .. => pure (lv, none)
  if T₁.id == d.id then return (d, none)
  -- the dead part and the decomposition onto the split
  let unitT ← mkConstS ``PUnit [Level.one]
  let (TD, h₀, P₁, P₂, Q) ← match sp.dead?, sp.dec? with
    | some dd, some (p₁, p₂, q, h) => pure (dd.ty, h, p₁, p₂, q)
    | _, _ =>
      let h ← instLemma `NumLeanAD.Decomposition.id
        (fun n => [(`K, K), (`X, d.ty)].lookup n) known
      pure (unitT, h, Expr.lam `x d.ty (.bvar 0) .default,
        Expr.lam `x d.ty (mkConst ``PUnit.unit [Level.one]) .default,
        Expr.lam `a d.ty (.lam `b unitT (.bvar 1) .default) .default)
  let hdec ← match re? with
    | none => pure h₀
    | some (r, r', hr) =>
      instLemma `NumLeanAD.Decomposition.mapLive (fun n => [(`K, K), (`X, d.ty), (`X₁, lv.ty),
        (`X₂, TD), (Name.mkSimple "X₁'", T₁.ty), (`p₁, P₁), (`p₂, P₂), (`q, Q), (`h, h₀),
        (`r, r), (Name.mkSimple "r'", r'), (`hr, hr)].lookup n) known
  -- the maps as projection chains and pairs
  let chD ← d.chainsFrom (.bvar 0)
  let p₁ ← shareCommon (.lam `yc d.ty (← T₁.termFrom (chD[·]?)) .default)
  let p₂ ← match sp.dead? with
    | some dd => shareCommon (.lam `yc d.ty (← dd.termFrom (chD[·]?)) .default)
    | none => shareCommon (.lam `yc d.ty (mkConst ``PUnit.unit [Level.one]) .default)
  let ch₁ ← T₁.chainsFrom (.bvar 1)
  let chB ← match sp.dead? with
    | some dd => dd.chainsFrom (.bvar 0)
    | none => pure {}
  let q ← shareCommon (.lam `a T₁.ty (.lam `b TD
    (← d.termFrom fun i => (ch₁[i]?).orElse fun _ => chB[i]?) .default) .default)
  return (T₁, some { p₁, p₂, q, T₁ := T₁.ty, TD, hdec })

/-- The continuation `cur` over `T(L_{k+1})` lifted to `Y_{k+1} × T(L_k)` by the `proj` rule
(module doc): `p₁`, `p₂` select the live and the dead entries by projection chains, `q`
reassembles them (`ld`, the level's `LiftData` from `nextLayout`); `Fp := fun yc => F (p₁ yc)`,
`F''` the rule's output at `g' := F'`, `h''` its instance (`hf := Eq.refl Fp`, `hp₁` by
`clmProof`, `hdec` from `ld`, the instances of `X₂ := T(dead)` synthesized);
the output is the rule's output body at `x := (a, c_k)` (registered as a pair) over the
continuation's pair, and `e'' : F'' (a, c_k) = qv''` is `Eq.trans (congrArg Cp (congrArg F' (Eq.refl
c_{k+1}))) (congrArg Cp e')` with `Cp` the rule's body after `let x₁ := p₁ x` as a function of
`F' x₁` and `D''` stated as `Cp qv` reduces to it. `preXX` is the prefix at
`(Y_{k+1} × T(L_k), Y_p)`. Returns the lifted node and `(p₁, p₂, q, D''v)`. -/
def liftCont (cur : Node) (ld : LiftData) (a ck TYT mkYT preXX : Expr) :
    FwdM (Node × (Expr × Expr × Expr × Expr)) := do
  let pr ← projRule
  let (p₁, p₂, q, T₁, TD) := (ld.p₁, ld.p₂, ld.q, ld.T₁, ld.TD)
  -- the rule's arguments: the blocks of `X`, `Y` from `preXX`, of `X₁` from the continuation's
  -- prefix, then `f g p₁ p₂ q g' hg X₂`, and in binder order the rest: `hf`, `hp₁`, the instances
  let (args₀, ls) := bare pr.rule.numArgs #[(pr.rule.pre, preXX), (pr.pg, cur.pre.pre)]
  let types ← argTypes pr.rule
  let Fp ← newVar
  let mut args := args₀.set! pr.f Fp |>.set! pr.g cur.F |>.set! pr.p₁ p₁ |>.set! pr.p₂ p₂
    |>.set! pr.q q |>.set! pr.g' cur.F' |>.set! pr.hg cur.h |>.set! pr.X₂ TD
  let us ← levelsFromArgs pr.rule ls types args
  let t ← getTmpl pr.rule us
  for h in [0:pr.rule.numArgs] do
    if args[h]!.isSome then continue
    let ty := ((types[h]!.instantiateLevelParams pr.rule.levelParams us).instantiateRev
      (args.map (·.getD default))).consumeTypeAnnotations
    let v ← if h == pr.hf then
        pure (mkApp2 (mkConst ``Eq.refl [← Sym.getLevel (ty.getArg! 0)]) (ty.getArg! 0) Fp)
      else if h == pr.hp₁ then clmProof (← shareCommon ty)
      else if pr.hdec? == some h then pure ld.hdec
      else synthInst (← shareCommon ty)
    args := args.set! h v
  let args' := args.map (·.getD default)
  let pre ← getPre (← instantiateRevS t.pre args')
  let (F'', h'') := (← newVar, ← newVar)
  let dFp := bind Fp `Fp pre.fT (.lam `yc TYT (mkApp cur.F (mkApp p₁ (.bvar 0))) .default)
  let dF'' := bind F'' `F' pre.f'T (t.out.instantiateRev args')
  let dh'' := bind h'' `h (← mkAppS₂ pre.pre Fp F'') (← mkAppNS t.thm args') true
  -- the output at `(a, c_k)`, registered as the pair of their values; the continuation's pair
  -- stands for `g' x₁`
  let x := mkApp2 mkYT a ck
  let c ← read
  if c.normalize then
    let s ← get
    let va := s.pairs[(⟨a⟩ : ExprPtr)]?.getD (.atom a)
    let vc := s.pairs[(⟨ck⟩ : ExprPtr)]?.getD (.atom ck)
    modify fun s => { s with pairs := s.pairs.insert ⟨x⟩ (.ctor mkYT #[va, vc]) }
  let margs := args'.set! pr.g' (.lam `_ T₁ cur.qv .default)
  let raw := instBeta (outBody t.out 1) (margs ++ #[x])
  -- the output side: the body `F'' x` beta-reduces to (plain instantiation: `p₁ x`, `p₁ dx`
  -- unreduced, as in `F''`'s value), `Cp` the context of its second let's value `F' (p₁ x)`, `D''`
  -- the pullback as `Cp qv` reduces to it (`dg' := qv.2`)
  let bodyP := (outBody t.out 1).instantiateRev (args' ++ #[x])
  let b₁ := zetaLets bodyP 1
  let F'p₁x := b₁.letValue!
  let Cp := abstractLet b₁
  let Dv := (zetaLets (b₁.letBody!.instantiate1 cur.qv) 2).getArg! 3
  -- `e'' : F'' x = qv''` through the shared junction `Cp (F' c_{k+1})`; the `Eq.refl` is checked
  -- at `p₁ x = c_{k+1}` (projections of known pairs)
  let F''x := mkApp F'' x
  let (T₁, P₁, P'') := (cur.pre.fT.bindingDomain!, cur.pre.P, pre.P)
  let uT ← Sym.getLevel T₁
  let c₁ := cur.F'xdx.appArg!
  let h₁ := congrAt cur.pre.uP pre.uP P₁ P'' F'p₁x cur.F'xdx Cp
    (congrAt uT cur.pre.uP T₁ P₁ F'p₁x.appArg! c₁ cur.F' (reflAt uT T₁ c₁))
  let h₂ := congrAt cur.pre.uP pre.uP P₁ P'' cur.F'xdx cur.qv Cp cur.e'
  let eB := transAt pre.uP P'' (mkApp Cp F'p₁x) (mkApp Cp cur.F'xdx) (mkApp Cp cur.qv) h₁ h₂
  let (p, qv, D, bs, bsB, e''v) ← if c.normalize then
      let (p, a', bs, eqs?) ← emitOutRev pre (raw.replaceFVar cur.qv cur.p)
      let (qv, D, bsB, e''v) ← outputRev pre F''x raw a' eB #[cur] bs eqs? (some Dv)
      pure (p, qv, D, bs, bsB, e''v)
    else
      let (p, bs, e''v) ← outputRaw pre raw eB
      pure (p, p, p, bs, bs, e''v)
  let e'' ← newVar
  let de'' := bind e'' `e (← mkAppS₂ pre.eqP F''x qv) e''v true
  modify fun s => { s with
    decls := s.decls.push dFp |>.push dF'' |>.push dh'', outs := s.outs ++ bs
    eqB := s.eqB ++ bsB |>.push de'' }
  return ({ cur with F := Fp, F' := F'', h := h'', p, qv, pre, F'xdx := F''x, e' := e'', D },
    (p₁, p₂, q, Dv))

/-- The let telescope `fun x => let y₁ := v₁; …; let yₙ := vₙ; body` as the root node over `x`
(module doc). Levels k = 0…n over the live context `c_k : T(L_k)` (`liveSets`; `c₀ := x`):
`v_{k+1}` with its source variables replaced by projection chains of `c_k` is synthesized by the
node machinery under `withDomain` (the node `G_k`), the body the same way over `c_n` (the node
`N`); `c_{k+1}` is let-bound in `A` to the tuple of the live atoms, in `B` to the tuple of the
live emitted primals, and registered with the emitter as the virtual tuple of their values (the
value itself when one variable is live). Then the chain of Update `let_rule` instances is built
from `N` outward, the continuation lifted by `liftCont` whenever the layout of `c_{k+1}` is not
the pair `(y_{k+1}, c_k)` (`nextLayout`: an entry died, or the new one was pushed down):
`F_k` an opaque alias (`sealed`, `Binder.sealed`) of the value `fun c => let y := F^G_k c; Fp_{k+1}
(y, c)` with the equation `dF_k : F_k = value_k`, `F'_k` the rule's output (let-bound), `h_k :
R F_k F'_k` the rule's instance at `value_k` transported by `Eq.mpr (congrArg (fun F => R F F'_k)
dF_k)` (the kernel identifies the premise with the let-bound `Fp_{k+1}`), `e_k : F_k c_k = y_p`
in `A` from `congrFun dF_k c_k`, `G_k.e` and `e_{k+1}` (module doc), and the level's output is the
rule's output body at `c_k` over the slots' pairs, through `emitOutRev` (a registered pair whose
closure is the pullback chain) and `outputRev` (`D_k`, `qv_k` in `B`, `D_k` stated as `C₂ qv_c`
reduces to it) with `e'_k : F'_k c_k = qv_k` the three-congruence chain over the contexts `C₁`,
`C₂` of the rule's output body (module doc). The root's `e`, `e'` are `e₀`, `e'₀`. Returns the root
node, the body root `N` and the levels' records (`ChainLevel`, index `k`) for the tape and the
cotangent telescope. -/
def letChain (x X body : Expr) (vals : Array Expr) : FwdM (Node × Node × Array ChainLevel) := do
  let c ← read
  let n := vals.size
  let lr ← letRule
  let some idR ← getLambdaRule? c.rel.name .id
    | throwError "data_synth: {c.rel.name} has no rule of the kind id"
  let Ls := liveSets vals body
  let (K, known) := (c.goalPre.getArg! 0, #[c.goalPre.getArg! 1])
  let mut cs := #[x]
  let mut Ts := #[X]
  let mut Ys : Array Expr := #[X]
  let mut pres := #[c.goalPre]
  let mut Gs : Array Node := #[]
  let mut env := #[x]
  -- the context's layout (`Layout`), the identity of its next node, the lifts by level, and by
  -- position the entry in `A` (the atom), in `B` (the emitted primal) and its value
  let mut lay : Layout := .leaf 0 X
  let mut nextId := n + 1
  let mut lifts : Array (Option LiftData) := #[]
  let mut leaves : Array (Expr × Expr) := #[(x, x)]
  let mut tupleCache : Std.HashMap Nat (Expr × Expr) := {}
  for k in [0:n] do
    let G ← withDomain #[cs[k]!] Ts[k]! pres[k]! (visit vals[k]! env)
    Gs := Gs.push G
    Ys := Ys.push G.pre.Y
    let L' := Ls[k+1]!
    -- the new entry: the atom, the emitted primal (in raw mode the projection of the bound raw
    -- pair) and the value
    leaves := leaves.push (G.atom, ← primalOf G)
    let ((lay', lift?), nextId') ←
      (nextLayout K known (.leaf (k + 1) G.pre.Y) lay L'.contains).run nextId
    nextId := nextId'
    lifts := lifts.push lift?
    lay := lay'
    let T' := lay'.ty
    let c' ← newVar
    let ((lA, lB), tc) := lay'.tuples (leaves[·]!) tupleCache
    tupleCache := tc
    let dcB := bind c' `c T' lB
    if c.normalize then
      -- the live entries' values as they are registered now (a tree of values, no term)
      let s ← get
      let mut vals : Array Value := Array.replicate (k + 2) (.atom x)
      for j in L' do
        if j > 0 then
          let some v := (s.pairs[(⟨Gs[j-1]!.p⟩ : ExprPtr)]?).bind (·.proj? 0) | unsupported Gs[j-1]!.p
          vals := vals.set! j v
      let (valC, _) := lay'.value (vals[·]!) {}
      modify fun s => { s with pairs := s.pairs.insert ⟨c'⟩ valC }
    else
      -- raw mode: the context tuple is a binding of `f'` as well
      modify fun s => { s with outs := s.outs.push dcB }
    modify fun s => { s with
      lctx := s.lctx.mkLocalDecl c'.fvarId! `c T'
      eqA := s.eqA.push (bind c' `c T' lA), eqB := s.eqB.push dcB }
    -- the next level's `id` prefix: when the continuation is lifted, `T'` with synthesized
    -- instances; else `T' = Y × T(L_k)` with the instances the let rule states for `Y × X`, read
    -- off the rule's `hf` premise prefix at the arguments of `hg`
    -- (a lifted level's instances: the tuple's from its components', `blockInstsOf`, which
    -- `Layout.mkNode` has registered)
    let pre' ← if lift?.isSome then idPreOf T' else do
      let (args, ls) := bare lr.rule.numArgs #[(lr.pg, G.pre.pre)]
      let lps := lr.rule.levelParams.map fun v => (ls.lookup (.param v)).getD (.param v)
      let pfInst := (lr.pf.instantiateLevelParams lr.rule.levelParams lps).instantiateRev
        (args.map (·.getD default))
      let (iargs, ils) := bare idR.numArgs #[(idR.pre, pfInst)]
      let (some ius, some iargs) := (levelsOf idR ils, iargs.mapM id) | unsupported pfInst
      let it ← getTmpl idR (ius.map (·.normalize))
      instantiateRevS it.pre iargs
    pres := pres.push pre'
    cs := cs.push c'
    Ts := Ts.push T'
    -- the chains of the live variables over `c'`; a dead position is never substituted
    let chs ← lay'.chainsFrom c'
    env := Array.replicate (k + 2) x
    for j in L' do
      let some ch := chs[j]? | unsupported c'
      env := env.set! j ch
  let N ← withDomain #[cs[n]!] Ts[n]! pres[n]! (visit body env)
  if n == 0 then return (N, N, #[])
  let mut lvls : Array ChainLevel := #[]
  -- the chain, from the body outward; `zPre` the goal-domain prefix of the result type (the
  -- goal's for its codomain), whose codomain block every level's prefix takes
  let Yp := N.pre.Y
  let zPre := (← preOf Yp).pre
  let mut cur := N
  for i in [0:n] do
    let k := n - 1 - i
    let (G, ck, Tk, Y) := (Gs[k]!, cs[k]!, Ts[k]!, Ys[k+1]!)
    let (TYT, mkYT) ← mkProd Y Tk
    let (args, ls) := bare lr.rule.numArgs #[(lr.pg, G.pre.pre), (lr.pf, zPre)]
    let some us := levelsOf lr.rule ls | unsupported zPre
    let t ← getTmpl lr.rule us
    -- the prefix of the continuation premise, at `(Y × T(L_k), Y_p)`
    let preXX ← instantiateRevS (lr.pf.instantiateLevelParams lr.rule.levelParams us)
      (args.map (·.getD default))
    let mut lift? := none
    if let some ld := lifts[k]! then
      let (cur', l) ← liftCont cur ld (← primalOf G) ck TYT mkYT preXX
      cur := cur'
      lift? := some l
    let (F, dF, F', h) := (← newVar, ← newVar, ← newVar, ← newVar)
    let fArg := Expr.lam `y Y
      (.lam `c Tk (mkApp cur.F (mkApp2 mkYT (.bvar 1) (.bvar 0))) .default) .default
    let args := (args.map (·.getD default)).set! lr.g G.F |>.set! lr.f fArg |>.set! lr.g' G.F'
      |>.set! lr.f' cur.F' |>.set! lr.hg G.h |>.set! lr.hf cur.h
    let pre ← getPre (← instantiateRevS t.pre args)
    -- `F` an opaque alias of `value` with `dF : F = value` (`sealed`); `h : pre F F'` by `Eq.mpr`
    -- along `dF` of the let rule's instance, which is stated at `value`
    let value := instBeta t.fn args
    let uF ← Sym.getLevel pre.fT
    let isV := Expr.lam `F pre.fT (mkApp3 (mkConst ``Eq [uF]) pre.fT (.bvar 0) value) .default
    let sv := mkApp2 (mkConst ``NumLeanAD.DataSynth.sealed [uF]) pre.fT value
    let bF : Binder :=
      { fvarId := F.fvarId!, name := `F, type := pre.fT, sealed := true
        value? := some (mkApp3 (mkConst ``Subtype.val [uF]) pre.fT isV sv) }
    let bdF : Binder :=
      { fvarId := dF.fvarId!, name := `dF, type := mkApp3 (mkConst ``Eq [uF]) pre.fT F value
        value? := some (mkApp3 (mkConst ``Subtype.property [uF]) pre.fT isV sv), nondep := true }
    let dF' := bind F' `F' pre.f'T (t.out.instantiateRev args)
    let hT ← mkAppS₂ pre.pre F F'
    let hv := mkApp4 (mkConst ``Eq.mpr [0]) hT (mkApp2 pre.pre value F')
      (mkApp6 (mkConst ``congrArg [uF, 1]) pre.fT (.sort 0) F value
        (.lam `F pre.fT (mkApp2 pre.pre (.bvar 0) F') .default) dF)
      (← mkAppNS t.thm args)
    let dh := bind h `h hT hv true
    -- `e_k : F c_k = y_p` from `congrFun dF c_k`, `G.e` and the continuation's `e` (module doc)
    let (Fc, Fkc, yp, Yp) := (cur.F, mkApp F ck, N.atom, pre.Y)
    let (b₁, b₂) := (mkApp Fc (mkApp2 mkYT (mkApp G.F ck) ck), mkApp Fc (mkApp2 mkYT G.atom ck))
    let h₁ := mkApp6 (mkConst ``congrFun [← Sym.getLevel Tk, pre.uY]) Tk (.lam `_ Tk Yp .default)
      F value dF ck
    let h₂ := mkApp6 (mkConst ``congrArg [G.pre.uY, pre.uY]) G.pre.Y Yp (mkApp G.F ck) G.atom
      (.lam `y G.pre.Y (mkApp Fc (mkApp2 mkYT (.bvar 0) ck)) .default) G.e
    let e ← newVar
    let de := bind e `e (← mkAppS₂ pre.eqY Fkc yp)
      (transAt pre.uY Yp Fkc b₁ yp h₁ (transAt pre.uY Yp b₁ b₂ yp h₂ cur.e)) true
    -- the output: the rule's output body at `c_k` with the slots' `qv` as markers, emitted over
    -- their registered pairs
    let margs := args.set! lr.g' (.lam `_ Tk G.qv .default)
      |>.set! lr.f' (.lam `_ TYT cur.qv .default)
    let raw := instBeta (outBody t.out 1) (margs ++ #[ck])
    -- the output side (module doc): `bodyK` the body `F' c_k` beta-reduces to, `C₁` the context of
    -- its first let's value `G.F' c_k`, `b₃` the body after the first three lets with `x := qv_G`
    -- (`let x' := Fc' A; let z := x'.1; let df' := x'.2; (z, …)`, `A = (qv_G.1, c_k)`), `C₂` the
    -- context of `Fc' A`, `Dv` the pullback as `C₂ qv_c` reduces to it
    let F'ck := mkApp F' ck
    let bodyK := (outBody t.out 1).instantiateRev (args ++ #[ck])
    let C₁ := abstractLet bodyK
    let b₃ := zetaLets (bodyK.letBody!.instantiate1 G.qv) 2
    let FcA := b₃.letValue!
    let C₂ := abstractLet b₃
    let Dv := (zetaLets (b₃.letBody!.instantiate1 cur.qv) 2).getArg! 3
    -- `e' : F' c_k = qv` by `Eq.trans (congrArg C₁ e'_G) (Eq.trans (congrArg C₂ (congrArg Fc'
    -- (Eq.refl c'))) (congrArg C₂ e'_c))`, the junctions `C₁ qv_G` / `C₂ (Fc' A)` (βζ, one
    -- projection) and `C₂ (Fc' c')` (shared); the `Eq.refl` is checked at `A = c'`
    let (PG, Pc, Pk, Tc) := (G.pre.P, cur.pre.P, pre.P, cur.pre.fT.bindingDomain!)
    let uTc ← Sym.getLevel Tc
    let c' := cur.F'xdx.appArg!
    let h₁ := congrAt G.pre.uP pre.uP PG Pk G.F'xdx G.qv C₁ G.e'
    let h₂ := congrAt cur.pre.uP pre.uP Pc Pk FcA cur.F'xdx C₂
      (congrAt uTc cur.pre.uP Tc Pc FcA.appArg! c' cur.F' (reflAt uTc Tc c'))
    let h₃ := congrAt cur.pre.uP pre.uP Pc Pk cur.F'xdx cur.qv C₂ cur.e'
    let (m₁, m₂, rhs) := (mkApp C₁ G.qv, mkApp C₂ cur.F'xdx, mkApp C₂ cur.qv)
    let eB := transAt pre.uP Pk (mkApp C₁ G.F'xdx) m₁ rhs h₁ (transAt pre.uP Pk m₁ m₂ rhs h₂ h₃)
    let (p, qv, D, bs, bsB, e'v) ← if c.normalize then
        let (p, a, bs, eqs?) ← emitOutRev pre (raw.replaceFVars #[G.qv, cur.qv] #[G.p, cur.p])
        let (qv, D, bsB, e'v) ← outputRev pre F'ck raw a eB #[G, cur] bs eqs? (some Dv)
        pure (p, qv, D, bs, bsB, e'v)
      else
        let (p, bs, e'v) ← outputRaw pre raw eB
        pure (p, p, p, bs, bs, e'v)
    let e' ← newVar
    let de' := bind e' `e (← mkAppS₂ pre.eqP F'ck qv) e'v true
    modify fun s => { s with
      decls := s.decls.push bF |>.push bdF |>.push dF' |>.push dh, outs := s.outs ++ bs
      eqA := s.eqA.push de, eqB := s.eqB ++ bsB |>.push de' }
    lvls := lvls.push { T := Tk, T₁ := Ts[k+1]!, Gp := G.p, qv, D, Dv, PbT := pre.P.getArg! 1, lift? }
    cur := { cur with F, F', h, p, qv, pre, e, e', Fx := Fkc, F'xdx := F'ck, D }
  -- the root's equations are `e₀`, `e'₀`
  return ({ cur with atom := N.atom, slot := N.atom }, N, lvls.reverse)

/-! ## The data side: the tape -/

/-- One level of the forced chain (`forceLevel`): its result term `r_k`, the bindings it added to
the cotangent scope and the emission's equalities (twins, `H`s, `praw_k = r_k`) if a rewrite
fired. -/
structure LevelRec where
  r : Expr
  binders : Array Binder
  eqs? : Option NodeEqs
  deriving Inhabited

/-- The root's pullback forced level by level (the interface between the emitter and the proof
side): the cotangent binders `dz` (and `dx`), the chain's initial cotangent `dc₀` (`dx`, or the
conversion's `0`), the bindings of the cotangent scope in forcing order (level `n` first), the
result `r₀ : X`, and the levels' records by index (`n` the body root). -/
structure Tape where
  lams : Array Binder
  dc₀ : Expr
  binders : Array Binder
  r : Expr
  levels : Array LevelRec

/-- Level `k` of the chain forced on the cotangent value `dc : T(L_k)` (module doc): for `k < n`
the argument `(0, dc)` as a virtual pair (the pair head and the `0` of `D_k`'s body), the live
entries `p₁ (0, dc)` selected as values when the level was lifted, the levels below forced first,
their result reassembled by `q` with the dead entries `p₂ (0, dc)`, split into `dy` and the
context's cotangent, and `D^G_k` replayed on them in its own `withTwins`; for `k = n` the body
root's pullback on `(dz, dc)`. Returns the level's result value and the records of the levels
`k … n` in forcing order (level `n` first). -/
partial def forceLevel (lvls : Array ChainLevel) (N : Node) (Tn dz : Expr) (k : Nat) (dc : Value) :
    EmitM (Value × Array LevelRec) := do
  let n := lvls.size
  let clo (p : Expr) : EmitM Value := do
    let some (.ctor _ #[_, clo] _) := (← get).pairs[(⟨p⟩ : ExprPtr)]?
      | throwError "data_synth: no pullback closure registered for{indentExpr p}"
    return clo
  let run (T : Expr) (clo : Value) (args : Array Value) : EmitM (Value × LevelRec) := do
    let (r, rT, bs, eqs?) ← withTwins (pure T) do
      let r ← applyClosure `dx T clo args
      return (r, ← r.toExpr)
    return (r, { r := rT, binders := bs, eqs? })
  if k == n then
    let (r, lrec) ← run Tn (← clo N.p) #[.atom dz, dc]
    return (r, #[lrec])
  let L := lvls[k]!
  let pair0 := L.Dv.bindingBody!.bindingBody!.letValue!.appArg!
  let arg : Value := .ctor pair0.appFn!.appFn! #[.atom (pair0.getArg! 2), dc]
  let (r₁, recs) ← match L.lift? with
    | some (p₁, _, _, _) => forceLevel lvls N Tn dz (k + 1) (← applyLambda `a L.T₁ p₁ #[arg])
    | none => forceLevel lvls N Tn dz (k + 1) arg
  -- the continuation's cotangent `(dy, dc')`: the type of the first let of `D_k`'s body
  let TYT := L.Dv.bindingBody!.bindingBody!.letType!
  let full ← match L.lift? with
    | some (_, p₂, q, _) =>
      let TD := q.bindingBody!.bindingDomain!
      applyLambda `dx TYT q #[r₁, ← applyLambda `b TD p₂ #[arg]]
    | none => pure r₁
  -- a cotangent that is not a pair (the body's pullback is a fold, `Tensor.ofFn`, `∑`, into the
  -- context's cotangent: a computation bound as a variable) is split by its projections, which the
  -- emitter binds or reduces
  let (dy, dc') ← match full.proj? 0, full.proj? 1 with
    | some dy, some dc' => pure (dy, dc')
    | _, _ =>
      unless TYT.isAppOfArity ``Prod 2 do
        throwError "data_synth: the cotangent of a let level is not of a product type{indentExpr TYT}"
      let proj (i : Nat) (n : Name) : EmitM Value :=
        emitValue n (TYT.getArg! i)
          (mkApp3 (mkConst (if i == 0 then ``Prod.fst else ``Prod.snd) TYT.getAppFn.constLevels!)
            (TYT.getArg! 0) (TYT.getArg! 1) (.bvar 0)) #[full]
      pure (← proj 0 `dy, ← proj 1 `dc)
  let (r, lrec) ← run L.T (← clo L.Gp) #[dy, dc']
  return (r, recs.push lrec)

/-- The chain forced once (module doc): under fresh binders for the root closure's parameters
(`dz`, and `dx` for an Update root), with the tier on and the primal atoms declared, `forceLevel`
from level `0` on the initial cotangent `dx` or the conversion's `0` (`zero₀?`); the bindings of all
levels, in forcing order, are the tape. -/
def forceChain (root N : Node) (lvls : Array ChainLevel) (Tn : Expr) (zero₀? : Option Expr) :
    FwdM Tape := do
  let c ← read
  let s ← get
  let some (.ctor _ #[_, .closure ps _ env] _) := s.pairs[(⟨root.p⟩ : ExprPtr)]?
    | unsupported root.p
  let pairs ← modifyGet fun s => (s.pairs, { s with pairs := {} })
  let t0 ← IO.monoNanosNow
  let ((lams, dc₀, recs), es) ← (show EmitM _ from do
      let (lams, _) ← lamBinders ps env
      let dz := Expr.fvar lams[0]!.fvarId
      let dc₀ := match zero₀? with
        | some z => z
        | none => .fvar lams[1]!.fvarId
      let (_, recs) ← forceLevel lvls N Tn dz 0 (.atom dc₀)
      return (lams, dc₀, recs)).run {
        varBase := c.varBase, nextVar := s.nextVar, pairs, simp? := c.simp?
        lctx? := c.simp?.map fun _ => s.lctx }
  let t1 ← IO.monoNanosNow
  modify fun s => { s with
    nextVar := es.nextVar, pairs := es.pairs, lctx := es.lctx?.getD s.lctx
    stats.emitNanos := s.stats.emitNanos + (t1 - t0)
    stats.emitVisits := s.stats.emitVisits + es.visits
    stats.rewrites := s.stats.rewrites + es.rewrites }
  let levels := recs.reverse
  return { lams, dc₀, binders := es.binders, r := levels[0]!.r, levels }

/-- `f'` and the root's output as a term: `o = (y_root, fun dy … => <tape without its dead
bindings>)` and `f' = fun x => <primal bindings without the dead ones>; o`, hash-consed once. -/
def closeOut (bx : Binder) (root : Node) (tape : Tape) : FwdM (Expr × Expr) := do
  let s ← get
  let lam ← closeTelescope (tape.lams ++ tape.binders) tape.r (share := false) (dropUnused := true)
  let o := mkApp2 root.p.appFn!.appFn! (root.p.getArg! 2) lam
  return (← closeTelescope (#[bx] ++ s.outs) o (dropUnused := true), o)

/-! ## The proof side (provisional: the owner's guidance of 2026-10-14) -/

/-- The value in `B` of the variable `x` (a `D`, or a `qv` whose value `(a, D)` names a node's
`D`): one backward search, used for the root only. -/
def valueOf (x : Expr) : FwdM Expr := do
  let some d := (← get).eqB.findRev? (·.fvarId == x.fvarId!) | unsupported x
  return d.value?.get!

/-- The cotangent telescope's binders after the cotangent binders, and the proof `t_root` that
ends it (module doc): the kernel-only `dc₀ := dc₀` (`dx` or the conversion's `0`),
`dc_{k+1} := p₁ (0, dc_k)` (`(0, dc_k)` without the lift, the lambda un-reduced), then per level from
`n` down to `0` the level's tape bindings, twins and `H`s and
`t_k : Prod.snd qv_k dz dc_k = r_k := Eq.trans (congrArg (fun F => F dz dc_k) (Eq.refl D_k))
(Eq.trans (congrArg C_k bridge) (Eq.trans (congrArg C_k t_{k+1}) s_k))` with
`bridge := congrArg (Prod.snd qv_{k+1} dz) (Eq.refl dc_{k+1})` at `Prod.snd qv_{k+1} dz L₀ = …
dc_{k+1}` (`L₀ = p₁ (0, dc_k)`), `C_k := fun L => (fun q => let p := q; let dy := p.1; let dx := p.2;
Prod.snd qv_G dy dx) (q L (p₂ (0, dc_k)))` (the inner context `D_k`'s body as a function of its
first let's value; without the lift `C_k` is that function) and `s_k : C_k r_{k+1} = r_k` the
level's `Eq.trans (Eq.refl praw_k) proof_k` or `Eq.refl r_k`; `t_n : Prod.snd qv_N dz dc_n = r_n`
with `s_n` at `D_N dz dc_n`. The bindings the forcing makes outside every level's own emission (the
reassembly of a lifted level's cotangent from the levels below, with three or more live entries)
stand before the next level's: a use of them in a level's binders must be bound in the proof too.
Level `0` of an Update root is stated at `D₀ dz dc₀` (nothing encloses it); for a conversion root `sndRoot? = some (Prod.snd qv₀)` from the conversion's `D`. -/
def cotangent (lvls : Array ChainLevel) (N : Node) (DN Tn X : Expr) (tape : Tape)
    (sndRoot? : Option Expr) : FwdM (Array Binder × Expr) := do
  let n := lvls.size
  let dz := Expr.fvar tape.lams[0]!.fvarId
  let mut bs : Array Binder := #[]
  let dc0 ← newVar
  bs := bs.push (bind dc0 `dc X tape.dc₀)
  let mut dcs := #[dc0]
  -- per level `k < n`: `C_k`, its domain, `L₀` and `Prod.snd qv_{k+1}` as `D_k`'s (or `D''`'s) body has it
  let mut info : Array (Expr × Expr × Expr × Expr) := #[]
  for k in [0:n] do
    let L := lvls[k]!
    let body := L.Dv.bindingBody!.bindingBody!.instantiateRev #[dz, dcs[k]!]
    let P := body.letValue!
    let pair0 := P.appArg!
    let Cin := abstractLet body
    let (C, dom, L₀, sndNext) := match L.lift? with
      | some (p₁, p₂, q, D''v) =>
        (Expr.lam `L L.T₁ (mkApp Cin (mkApp2 q (.bvar 0) (mkApp p₂ pair0))) .default, L.T₁,
          mkApp p₁ pair0,
          D''v.bindingBody!.bindingBody!.letBody!.letBody!.letValue!.appFn!.appFn!)
      | none => (Cin, body.letType!, pair0, P.appFn!.appFn!)
    let dc ← newVar
    bs := bs.push (bind dc `dc L.T₁ L₀)
    dcs := dcs.push dc
    info := info.push (C, dom, L₀, sndNext)
  -- the bindings the forcing made outside every level's own emission (the reassembly of a lifted
  -- level's cotangent from the levels below): `tape.binders` is in creation order and each level's
  -- own bindings are a contiguous run of it, so what lies between runs precedes the next run
  let mut outer : Array (Array Binder) := Array.replicate (n + 1) #[]
  let mut pending : Array Binder := #[]
  let mut pos := 0
  for i in [0:n+1] do
    let own := tape.levels[n - i]!.binders
    if own.isEmpty then continue
    let ids := own.map (·.fvarId)
    while pos < tape.binders.size && !ids.contains tape.binders[pos]!.fvarId do
      pending := pending.push tape.binders[pos]!
      pos := pos + 1
    outer := outer.set! i pending
    pending := #[]
    pos := pos + own.size
  pending := pending ++ tape.binders.extract pos tape.binders.size
  let mut tRoot := dz
  let mut prev : Option (Expr × Expr) := none
  for i in [0:n+1] do
    let k := n - i
    let lrec := tape.levels[k]!
    bs := bs ++ outer[i]! ++ lrec.binders ++ (lrec.eqs?.elim #[] fun e => e.twins ++ e.eqs)
    if i == n then bs := bs ++ pending
    let (T, qv, D, PbT) := if k == n then (Tn, N.qv, DN, N.pre.P.getArg! 1)
      else (lvls[k]!.T, lvls[k]!.qv, lvls[k]!.D, lvls[k]!.PbT)
    let uT ← Sym.getLevel T
    let dck := dcs[k]!
    let lhsD := mkApp2 D dz dck
    let sAt (mid : Expr) : Expr := match lrec.eqs? with
      | none => reflAt uT T lrec.r
      | some e => transAt uT T mid e.praw lrec.r (reflAt uT T e.praw) e.proof
    let rest ← if k == n then pure (sAt lhsD) else do
      let (C, dom, L₀, sndNext) := info[k]!
      let some (t₁, r₁) := prev | unsupported qv
      let T₁ := lvls[k]!.T₁
      let (uDom, uT₁) := (← Sym.getLevel dom, ← Sym.getLevel T₁)
      let dc₁ := dcs[k+1]!
      let f₁ := mkApp sndNext dz
      let (a₁, a₂) := (mkApp f₁ L₀, mkApp f₁ dc₁)
      let br := congrAt uT₁ uT₁ T₁ T₁ L₀ dc₁ f₁ (reflAt uT₁ T₁ dc₁)
      let h₁ := congrAt uDom uT dom T a₁ a₂ C br
      let h₂ := congrAt uDom uT dom T a₂ r₁ C t₁
      let (Ca₁, Ca₂, Cr₁) := (mkApp C a₁, mkApp C a₂, mkApp C r₁)
      pure (transAt uT T Ca₁ Ca₂ lrec.r h₁ (transAt uT T Ca₂ Cr₁ lrec.r h₂ (sAt Cr₁)))
    -- the statement: at `Prod.snd qv_k dz dc_k` when a level or the conversion encloses it
    let snd? := if k == 0 then sndRoot? else some info[k-1]!.2.2.2
    let (ty, tv) ← match snd? with
      | some snd =>
        let uPb ← Sym.getLevel PbT
        let lhsQ := mkApp2 snd dz dck
        let br₀ := congrAt uPb uT PbT T snd D (.lam `F PbT (mkApp2 (.bvar 0) dz dck) .default)
          (reflAt uPb PbT D)
        pure (eqAt uT T lhsQ lrec.r, transAt uT T lhsQ lhsD lrec.r br₀ rest)
      | none => pure (eqAt uT T lhsD lrec.r, rest)
    let t ← newVar
    bs := bs.push (bind t `t ty tv true)
    prev := some (t, lrec.r)
    tRoot := t
  return (bs, tRoot)

/-- The last equation of `B`, `e'' : F'_root x = o` (`o = (y_root, fun dy … => tape)` from
`closeOut`), from `e'_root : F'_root x = qv_root` with `qv_root := (y_root, D_root)` bound in `B`:
`Eq.trans e'_root (congrArg (Prod.mk y_root) (funext fun dy … => C))`, where `C` is the cotangent
telescope (`cotangent`: the bindings `bs` ending in `t_root`), whose type the kernel identifies with
`D_root dy … = tape dy …` by beta of the conversion's `D` and zeta. -/
def rootEq (gPre : Pre) (X : Expr) (root : Node) (tape : Tape) (o : Expr) (bs : Array Binder)
    (tRoot : Expr) : FwdM Binder := do
  let uX ← Sym.getLevel X
  let fe (u v : Level) (α β f g h : Expr) := mkApp5 (mkConst ``funext [u, v]) α β f g h
  -- `D_root`, the second component of `qv_root`'s value in `B`
  let D := (← valueOf root.qv).getArg! 3
  let (mk, a, lam) := (o.appFn!.appFn!, o.getArg! 2, o.getArg! 3)
  let C ← closeTelescope (tape.lams ++ bs) tRoot (share := false) (split := true)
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
telescope ending in the root's `e`, `B` the output telescope (`eqB`, then `extra`) ending in `eB`
(`rootEq`'s equation, or in raw mode the root's `e'`); kernel-only, not hash-consed. -/
def revProof (bx : Binder) (goalPre f f' : Expr) (gPre : Pre) (root : Node) (extra : Array Binder)
    (eB : Expr) : FwdM Expr := do
  let s ← get
  let X := bx.type
  let N := s.decls.size
  let A ← closeTelescope (s.decls ++ #[bx] ++ s.eqA) root.e N (share := false) (split := true)
  let B ← closeTelescope (s.decls ++ #[bx] ++ s.eqB ++ extra) eB N (share := false) (split := true)
  let head ← mkAppNS (← mkConstS ``revTransport [← Sym.getLevel X, gPre.uY, gPre.uP])
    #[X, gPre.Y, gPre.P, goalPre, root.F, f, root.F', f', root.h]
  closeTelescope s.decls (mkApp2 (← closeTelescope s.decls head N (share := false)) A B)
    (share := false)

/-- `f'` and a proof of `goal f'` for `goal = @R K _ X _ _ Y _ _ f`, `R` a reverse relation (the
module doc); `simp` is the tier. With `normalize := false` the output is raw (the oracle's input):
every node's and level's output bound as `let p := <the rule's output body over the slots' p>`,
the let levels' context tuples bound too, nothing forced, `f' = fun x => <raw lets>; p₀` and `B`
ending in the root's `e'`. Nothing is checked: the consumer's kernel check is the only check. -/
def synthRev (goal : Expr) (normalize := true) (simp := true)
    (discharge? : Option Discharger := none) : MetaM Result := withTupleInsts <| SymM.run do
  let insts ← instCacheSize
  let goal ← shareCommon goal
  let .app goalPre f := goal | throwError "data_synth: not a goal{indentExpr goal}"
  let some goalRel ← getRelDecl? goalPre.getAppFn.constName
    | throwError "data_synth: not a registered relation{indentExpr goal}"
  let f₀ ← zetaLeading f
  let (xn, X, body) ← match f₀ with
    | .lam xn X body _ => pure (xn, X, body)
    | _ =>
      let .forallE xn X _ _ ← Sym.inferType f₀
        | throwError "data_synth: not a function{indentExpr f}"
      pure (xn, X, ← mkAppS f₀ (← mkBVarS 0))
  let varBase ← mkFreshId
  let x ← mkFVarS ⟨.num varBase 0⟩
  let lctx := (← getLCtx).mkLocalDecl x.fvarId! xn X
  let simp? ← if simp && normalize then some <$> getSimpTheorems else pure none
  let ctx : Ctx :=
    { rel := goalRel, instArgs := ← goalRel.instArgs, codInstArgs := ← goalRel.codInstArgs, goalPre,
      X, x, dx := none, xs := #[x]
      fRel? := none, varBase, normalize, simp?, discharge? }
  -- under the engine's relation, with the conversion of the root if the goal is of another
  let core (conv? : Option ConvRule) (g : Pre) : FwdM Result := do
    let (vals, body) := peelLets (← shareCommon (← inlineDiscrete body))
    let (vals, body) ← shareLets x vals body
    let (nu, N, lvls) ← letChain x X body vals
    let (nr, gPre) ← match conv? with
      | none => pure (nu, g)
      | some cr => pure (← convNode cr goalPre nu, ← getPre goalPre)
    let bx : Binder := { fvarId := x.fvarId!, name := xn, type := X }
    let stats : FwdM Stats := do
      let s ← get
      return { s.stats with
        templates := s.instTmpls.size
        isDefEqFallbacks := (← getThe Sym.State).defEqI.toList.length
        instSyntheses := (← instCacheSize) - insts }
    unless normalize do
      -- raw mode: the raw lets with the root's `p`, `B` ending in the root's `e'`; not hash-consed:
      -- the raw pullbacks' lets are the templates' bodies, and `shareCommon` conflates a let with
      -- a table entry of the same value and body but another type (the s4 finding), which left
      -- loose bound variables in the let types of the hash-consed raw output
      let s ← get
      let f' ← closeTelescope (#[bx] ++ s.outs) nr.p (share := false)
      let proof ← revProof bx goalPre f f' gPre nr #[] nr.e'
      return { «out» := f', proof, stats := ← stats }
    -- the body root's `D_N` and context type; for a conversion root its `D`'s body `df' dy 0`
    -- gives the chain's initial cotangent `0` and `Prod.snd qv₀`
    let DN := (← valueOf N.qv).getArg! 3
    let Tn := if lvls.isEmpty then X else lvls.back!.T₁
    let (zero₀?, sndRoot?) ← match conv? with
      | none => pure (none, none)
      | some _ =>
        let Dc := ((← valueOf ((← valueOf nr.qv).getArg! 3)).bindingBody!)
        pure (some Dc.appArg!, some Dc.appFn!.appFn!)
    -- the data side, then the proof side on the tape
    let tape ← forceChain nr N lvls Tn zero₀?
    let (f', o) ← closeOut bx nr tape
    let (cbs, tRoot) ← cotangent lvls N DN Tn X tape sndRoot?
    let eRoot ← rootEq gPre X nr tape o cbs tRoot
    let proof ← revProof bx goalPre f f' gPre nr #[eRoot] (.fvar eRoot.fvarId)
    return { «out» := f', proof, stats := ← stats }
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
      collectLocalRules #[rel.name, ce.fRel]
      core conv? (← canon (← getPre pre))
  (run ctx).run' { lctx }

end NumLeanAD.DataSynth
