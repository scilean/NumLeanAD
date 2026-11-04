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
one more declaration `F''_{k+1}` with its `h''`). The operands' paths (`Env.path`): `id_rule` for a
one-entry context, the `Prod.fst`/`Prod.snd` Update simple rule alone for two entries (its raw
pullback updates one entry and leaves the other untouched), `id_rule` with one `comp_rule` per
projection otherwise. The root is `HasRevFDerivUpdate.toHasRevFDeriv h₀ : HasRevFDeriv ℝ F₀ out₀`, transported to
the statement by `Eq.mp (congrArg₂ (HasRevFDeriv ℝ) hf (Eq.refl out₀))` with `hf : F₀ = f` proved
under `funext fun x =>` by a telescope of the source lets, the context tuples `lₖ` (inlined at
their uses when they have at most two entries, `l₀` being `x`; let-bound otherwise) and
`eₖ : Fₖ lₖ = yₚ`, each `eₖ` derived from `congrFun dFₖ lₖ` (one beta, zeta and two betas), the
operator's `Eq.refl y_{k+1} : Gₖ lₖ = y_{k+1}` (one unfolding of `Gₖ`, projections of the explicit
tuple) and `e_{k+1}`, so no continuation is ever unfolded. The output side is proved the same way up to the closures
(`Out.closures`, the default): under a `funext fun x =>` body of its own (the source lets and
context tuples again, without the `eₖ`, which are dead there), `Gpₖ` (the operator rule's
pullback at `lₖ`, with the operands' variables and the raw paths' pullbacks), `Dₙ` (the path's raw
pullback at `lₙ`), `Dₖ := fun dz dc => let' (dy, dc) := D_{k+1} dz (0, dc); let dc := Gpₖ dy dc; dc`
(through `Dp_{k+1}`, the proj rule's pullback, when the level was lifted) are let-bound closures,
`vGₖ : G'ₖ lₖ = (y_{k+1}, Gpₖ)` and `vₙ` are `Eq.refl`, and `vₖ : F'ₖ lₖ = (yₚ, Dₖ)` chains three
congruences over the let rule's output body with its first `let'` value abstracted (`C₁`), the
output body after the operator's `let'` with `dg' := Gpₖ` (`C₂`, applied through
`congrArg F'_{k+1} (Eq.refl l_{k+1})` so that the let-bound `F'_{k+1}` is never unfolded), and
`v_{k+1}`; `vRoot : out₀ l₀ = (yₚ, fun dz => D₀ dz 0)` by the conversion's context. The output
`f'Clos` is the same telescope without the proofs, ending in `(yₚ, fun dz => D₀ dz 0)`: the
pullbacks are bound closures, not forced (the plan's size-threshold option), and
`hf' : out₀ = f'Clos` is `funext` of the telescope, identified with `out₀ x = f'Clos x` by zeta.
With `Out.tape` (the default, what the harness entries use) the closures are forced: `f'` is
the zeros-removed tape of s2.2 (`genCot`, one generator for the output, the statement's tape body
and the proof), and `hf' : out₀ = f'Tape` continues `vRoot` with
`congrArg (Prod.mk yₚ) (funext fun dz => …)` whose body is the cotangent telescope under `dz`:
the zero context cotangents `dcⱼ`, the tape's bindings, and per level `tⱼ : Dⱼ dz dcⱼ = uⱼ` (the
explicit tuple the kernel reduces the raw pullbacks to: a chain's update is a component-wise sum
leaving `+ 0` on the other entries, a two-entry context's single rule leaves the other entry
untouched), the rewrites `add_zero` (each `+ 0`) and
`zero_add` (the first update of a zero accumulator, exactly where the tape binds nothing), and
`t'ⱼ : Dⱼ dz dcⱼ = r'ⱼ` with the tape's accumulators; `t'₀ : D₀ dz 0 = acc[0]` is identified with
`(fun dz => D₀ dz 0) dz = (fun dz => tape) dz` by zeta and beta. With `Out.raw` the output is
`rawOut` and `out₀` against it is left to the kernel; `rawOut` is the un-normalized
output with every rule output substituted in place, the emitter's input in the next steps. All
terms are built with explicit de Bruijn indices and `mkAppN`: no unification and no instance
synthesis per binding. The full candidate's raw output is quadratic on the let chain (`x` is at
depth `k`, 8 lets per projection of its chain); the proj candidate's is linear.
Profile: `skip` gives the named parts `sorryOf T` proofs, the statement `T` kept (see `build`);
`benchmarks/RevProf.lean` charges a part the full proof's kernel ms and heartbeats minus the variant's.
s3.2 round (kernel-only, proj, n = 128…512, each candidate A/B against the state before it in one process,
min of 2–4 checks, load 2–5; ratios at n = 512 as let chain / diamond / repeated squaring):
kept, paths of two-entry contexts as single rules: ms ×0.955 / 0.953 / 0.992, kHb ×0.914 / 0.924 / 1.000 (a linear saving: four rule instances and the `add_zero` rewrites per level);
kept, no `eₖ` in `hf'`'s body: ms ×0.954 / 0.854 / 0.845, kHb ×0.904 / 0.901 / 0.897 (the dead copies were re-instantiated by every opaque binder);
kept, `lₖ` of at most two entries inlined: ms ×0.988 / 0.806 / 0.865, kHb ×0.921 / 0.919 / 0.915, kHb exponent 128→512 1.49 / 1.53 / 1.62 → 1.45 / 1.50 / 1.60 (one spine node per level fewer for every opaque binder's re-instantiation).
Dropped: proofs as `(fun h => rest) p` (the kernel checks a run of lets iteratively but every application recursively: at n = 128 ms ×2.6–3.6 and kHb ×1.11–1.28, its recursion limit at 256 and 512);
`F'ₖ` opaque with a two-step `vₖ` (ms ×1.31 / 1.12 / 1.47, kHb ×1.20 / 1.16 / 1.09: twice the opaque binders, each re-instantiating the rest of the proof);
`eₖ`'s congruence over `F_{k+1}` with `Eq.refl l_{k+1}` (kHb ×0.997, ms within noise).
After the round the kernel-only kHb exponent 128→512 is 1.45 / 1.49 / 1.59 (s3.1.2: 1.46 / 1.50 / 1.64; kHb at
512 ×0.76 / 0.77 / 0.82), still above 1.4. The responsible part is `hf'`: 17270 / 20814 / 29030 kHb of
28740 / 32342 / 40398 at n = 512 (60 / 64 / 72 %), exponent 1.42 / 1.49 / 1.63; then `hf` (5450 / 5491 / 5289,
1.76 / 1.75 / 1.80) and `e` (1402 / 1448 / 1265, 1.40 / 1.38 / 1.46); every other part is linear (0.94–1.01).
No listed candidate removes it: the two aimed at it (proofs as applications, opaque `F'ₖ`) raise it, the
kept ones take linear terms and spine nodes off. Of its quadratic the kernel's zeta of the two tape
telescopes (the funext body's inferred type and `fTape x`) is small: a scratch theorem `fTape = fTape'`
differing in one node costs 751 / 1067 / 1357 kHb at 512 (×3.0–3.5 per doubling). The family-independent
remainder is the opaque binders' re-instantiation of `hf'`'s body (`infer_lambda` instantiates each
`Fₖ`'s body, visiting the `x`-body spine and the `vₖ`, `vGₖ`, `vp` that refer to the outer `F'ₖ`, `G'ₖ`,
`F''`); the part growing with the tape's references to the `yᵢ` (s3.1.2's fit `42 + 32 × refs` per n²)
is not isolated. The engine must bind at most one opaque binder per level and keep the proof's
references to the outer levels few and shallow.
The lift's cost (s3.3): the per-level `proj_rule` lift (`Fp`, `F''`, `h''` in the Update telescope, `Dp`/`vp` on
the output side, the lifted `C'` in `t`; every level is lifted on the three families) measured 2.9 / 4.0 / 1.5 %
of the full proof's kernel ms at n = 512 (111.9 of 3893.1, 228.9 of 5710.3, 76.0 of 4947.1 ms, the `h'',vp`
variant alternated four times with the full proof at load 1.7–2.1; 3.7 / 3.3 / 2.1 % of the heartbeats), below
a quarter everywhere, so the lift stays and no fused `let_proj_rule` is added.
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
`projTy` is the type of `proj_rule`, for the types of its `hp₁` and `hdec` arguments; `zero` is
`(0 : ℝ)`. -/
public structure Env where
  (R rc nagR nsR adjR : Expr)
  (T nag ns adj : Array Expr)
  (idR compR letR projR convR fstR sndR mulR addR : Rule)
  /-- The `Prod.fst`/`Prod.snd` Update simple rules: the paths of a two-entry context. -/
  (fstU sndU : Rule)
  (projTy : Expr)
  /-- `AddZeroClass ℝ`, for `add_zero` and `zero_add`. -/
  (azc : Expr)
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
    fstU := ← Rule.mk' ``Prod.fst.arg_self.HasRevFDerivUpdate_simple_rule,
    sndU := ← Rule.mk' ``Prod.snd.arg_self.HasRevFDerivUpdate_simple_rule,
    addR := addR,
    projTy := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero),
    azc := ← synthInstance (mkApp (mkConst ``AddZeroClass [0]) R),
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

/-- `(fun c => chain ctx j c, hU, U')` with `hU : HasRevFDerivUpdate ℝ (fun c => chain) U'`: a
context of one entry is `id_rule`; of two entries the `Prod.fst`/`Prod.snd` Update simple rule
alone (its raw pullback updates one entry and leaves the other untouched); otherwise `id_rule`,
then one `comp_rule` per projection whose `hf` is the `Prod.fst`/`Prod.snd` `HasRevFDeriv`
simple rule (the Update comp rule takes `hf : HasRevFDeriv`), as `Packing.Env.path`. -/
public def Env.path (E : Env) (ctx : Ctx) (j : Nat) : Expr × Expr × Expr := Id.run do
  let s := ctx.size
  let i := ctx.idx j
  let T := E.T
  let snds := E.snds s (.bvar 0)
  let lam := fun (b : Expr) => Expr.lam `c T[s-1]! b .default
  if s == 2 then
    let (pf, o) := (if i == 0 then E.fstU else E.sndU).app (#[E.R, E.rc] ++ E.XR ++ E.XR)
    return (lam (E.chains s (.bvar 0))[i]!, pf, o)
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

/-- `sorryAx ty false`: a skipped proof of the proposition `ty` (the `skip` switches of `build`). -/
public def sorryOf (ty : Expr) : Expr := mkApp2 (mkConst ``sorryAx [0]) ty (mkConst ``Bool.false)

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

/-- Peels `k` leading binders (lambdas or lets) off `e`, each replaced by a fresh marker variable
`revM i`; the body and the markers. -/
def peel (e : Expr) (k : Nat) (start : Nat := 0) : Expr × Array Expr := Id.run do
  let mut e := e
  let mut ms : Array Expr := #[]
  for i in [0:k] do
    let m := mkFVar ⟨.num `revM (start + i)⟩
    match e with
    | .letE _ _ _ b _ | .lam _ _ b _ =>
      e := b.instantiate1 m
      ms := ms.push m
    | _ => pure ()
  return (e, ms)

/-- Replaces the marker `ms[i]` by `subs[i]` (lifted under the binders it is placed under); the
other loose bound variables are untouched, unlike `Expr.replaceFVar`. -/
partial def substM (ms subs : Array Expr) (e : Expr) (d : Nat := 0) : Expr :=
  match e with
  | .fvar id =>
    match ms.findIdx? (·.fvarId! == id) with
    | some i => subs[i]!.liftLooseBVars 0 d
    | none => e
  | .app f a => .app (substM ms subs f d) (substM ms subs a d)
  | .lam n t b bi => .lam n (substM ms subs t d) (substM ms subs b (d + 1)) bi
  | .forallE n t b bi => .forallE n (substM ms subs t d) (substM ms subs b (d + 1)) bi
  | .letE n t v b nd => .letE n (substM ms subs t d) (substM ms subs v d) (substM ms subs b (d + 1)) nd
  | .mdata m e => .mdata m (substM ms subs e d)
  | .proj s i e => .proj s i (substM ms subs e d)
  | e => e

/-- `fun p => let x := p; rest` from `let x := v; rest` (the let whose value is abstracted). -/
def abstractLet (e : Expr) : Expr :=
  match e with
  | .letE nm ty _ rest nd => .lam `p ty (.letE nm ty (.bvar 0) (rest.liftLooseBVars 1 1) nd) .default
  | e => e

/-- The per-level data of the proof telescope kept for the output telescope. -/
structure Lvl where
  s : Nat
  mul : Bool
  /-- The raw path outputs of the operands. -/
  A' : Expr
  B' : Expr
  lF' : Nat
  lG' : Nat
  /-- When the level was lifted: the level of `F''_{k+1}` and the closed `p₁`, `p₂`, `q`. -/
  lift : Option (Nat × Expr × Expr × Expr)
  deriving Inhabited

/-- The output `f'` a synthesis returns: the raw rule output (`rawOut`, connected by kernel def-eq),
or the output with the pullbacks as bound closures, not forced (`f'Clos`, connected by the `v`
telescope). -/
public inductive Out where
  | raw
  | closures
  /-- The zeros-removed tape: the closures forced under `dz` by the cotangent telescope. -/
  | tape
  deriving BEq, Inhabited

/-- The keys of the declarations under `funext fun x =>`. -/
inductive Key where
  | x | y (i : Nat) | l (i : Nat) | e (k : Nat) | Gp (k : Nat) | vG (k : Nat) | D (k : Nat)
  | Dp (k : Nat) | vp (k : Nat) | v (k : Nat) | vRoot
  -- under `dz`: the zero context cotangents, the tape's bindings, the cotangent equations
  | dz | dc (j : Nat) | dy1 (j : Nat) | dy2 (j : Nat) | d (j m : Nat) | t (j : Nat) | h (j m : Nat)
  | t' (j : Nat)
  deriving BEq, Hashable

/-- The telescope under `funext fun x =>` being built: the declarations, their levels by key, the
next level. -/
structure VB where
  decls : Array Decl := #[]
  lvl : Std.HashMap Key Nat := {}
  next : Nat

def VB.push (b : VB) (k : Key) (nm : Name) (ty v : Expr) (nd : Bool) : VB :=
  { decls := b.decls.push (.letB nm ty v nd), lvl := b.lvl.insert k b.next, next := b.next + 1 }

/-- A proof declaration `have nm : ty := v`, or `sorryOf ty` when `skip`. -/
def VB.pushP (b : VB) (k : Key) (nm : Name) (ty v : Expr) (skip : Bool) : VB :=
  b.push k nm ty (if skip then sorryOf ty else v) true

/-- Reserves the next level for a lambda binder named `k` (the caller wraps the telescope). -/
def VB.bind (b : VB) (k : Key) : VB := { b with lvl := b.lvl.insert k b.next, next := b.next + 1 }

/-- The data of the cotangent telescope shared by the output `f'`, the statement's tape body and
the proof. -/
structure CotData where
  bs : Array Binding
  p : Nat
  ctxs : Array Ctx
  /-- Per level `j < n`: the proj rule's `p₁`, `p₂`, `q` when the level was lifted. -/
  lifts : Array (Option (Expr × Expr × Expr))

/-- An accumulator entry: the atom `0`, or a variable of the telescope. -/
abbrev Acc := Option Key

/-- One summand of an entry as the kernel reduces a sparse update: `+ 0` (`none`) or `+ v`. -/
abbrev Summand := Option Key

/-- The telescope under `dz` (reserved as `.dz`): the zeros-removed tape of s2.2 (with `keepZeros`
every accumulation is bound), and with `props` the proof that forces the closures. Per level
`j = n … 0` the kernel reduces `Dⱼ dz dcⱼ` (`dcⱼ` the zero cotangent of the context, let-bound) to
an explicit tuple: the previous accumulators updated by the operands' raw path pullbacks (a
chain's is a component-wise sum leaving `+ 0` on every other entry; a two-entry context's single
rule leaves the other entry untouched); `tⱼ : Dⱼ dz dcⱼ = uⱼ` states that
tuple (`tₙ` by `Eq.refl`; `tⱼ` by the context `fun q => let' (dy, dc) := q; Gpⱼ dy dc`, through
`q L (p₂ (0, dcⱼ))` when lifted, applied along a bridge `D_{j+1} dz (0, dcⱼ) = D_{j+1} dz dc_{j+1}`
by `Eq.refl` and `t'_{j+1}`), the rewrites `hⱼₘ` remove each `+ 0` (`add_zero`) and the first update
of a zero accumulator (`zero_add`, exactly where the tape binds nothing), and `t'ⱼ : Dⱼ dz dcⱼ = r'ⱼ`
restates the result with the tape's accumulators (a bound `d` is identified with its value by
zeta). Returns the builder and the body: `t'₀`, or the result accumulator. `skipT` replaces the
proofs of every `tⱼ`, `hⱼₘ`, `t'ⱼ` by `sorryOf` (the `t` switch of `build`). -/
def genCot (E : Env) (cd : CotData) (keepZeros props : Bool) (b : VB) (skipT : Bool := false) :
    VB × Expr := Id.run do
  let n := cd.bs.size
  let R := E.R
  let mut b := b.bind .dz
  let at_ := fun (b : VB) (k : Key) => b.lvl.getD k 0
  let var := fun (b : VB) (D : Nat) (k : Key) => lv D (at_ b k)
  let get := fun (b : VB) (D : Nat) (a : Acc) => match a with
    | none => E.zero
    | some k => var b D k
  let pos := fun (b : VB) (D j : Nat) => var b D (if j == 0 then .x else .y j)
  let add := fun (a c : Expr) => mkApp2 E.addH a c
  let eqAt := fun (T a c : Expr) => mkApp3 (mkConst ``Eq [1]) T a c
  let reflAt := fun (T a : Expr) => mkApp2 (mkConst ``Eq.refl [1]) T a
  let transAt := fun (T a c e h₁ h₂ : Expr) => mkAppN (mkConst ``Eq.trans [1]) #[T, a, c, e, h₁, h₂]
  let congr := fun (A B a₁ a₂ fn h : Expr) => mkAppN (mkConst ``congrArg [1, 1]) #[A, B, a₁, a₂, fn, h]
  let pair := fun (A B a c : Expr) => mkApp4 (prodConst ``Prod.mk) A B a c
  let Tof := fun (j : Nat) => E.T[cd.ctxs[j]!.size - 1]!
  let dummy := mkConst `NumLeanADTests.Spike.Rev.unused
  -- the zero context cotangents, kernel-only
  if props then
    b := b.push (.dc 0) `dc R E.zero false
    for j in [1:n+1] do
      let D := b.next
      let v := match cd.lifts[j-1]! with
        | some _ => E.tuple (Array.replicate cd.ctxs[j]!.size E.zero)
        | none => pair R (Tof (j - 1)) E.zero (var b D (.dc (j - 1)))
      b := b.push (.dc j) `dc (Tof j) v false
  let mut acc : Array Acc := Array.replicate (n + 1) none
  -- `acc[i] += v`, bound as `d` unless the accumulator is the atom `0` (and zeros are removed)
  let addTo := fun (b : VB) (acc : Array Acc) (i : Nat) (key : Key) (v : Acc) =>
    let D := b.next
    match acc[i]! with
    | none =>
      if keepZeros then (b.push key `d R (add E.zero (get b D v)) false, acc.set! i (some key))
      else (b, acc.set! i v)
    | some k => (b.push key `d R (add (var b D k) (get b D v)) false, acc.set! i (some key))
  let r := addTo b acc cd.p (.d n 0) (some .dz)
  b := r.1
  acc := r.2
  -- the context `fun q => let' (dy, dc) := q; Gpⱼ dy dc` from the let rule's pullback
  let ctxOf := fun (j : Nat) (D : Nat) =>
    let letOut := E.letR.concl.appArg!.instantiateRev
      (#[R, E.rc] ++ E.X cd.ctxs[j]!.size ++ E.XR ++ E.XR ++ Array.replicate 6 dummy)
    let (body, m) := peel letOut 7
    let (pb, m₂) := peel (body.getArg! 3) 2 (start := 7)
    substM (m ++ m₂) (Array.replicate 9 dummy |>.set! 3 (var b D (.Gp j))) (abstractLet pb)
  if props then
    -- `tₙ`: the result's chain applied to the zero tuple: `0 + dz` at its entry, `0 + 0` elsewhere
    let j := n
    let ctx := cd.ctxs[j]!
    let T := Tof j
    let lhs := fun (D : Nat) => mkApp2 (var b D (.D j)) (var b D .dz) (var b D (.dc j))
    let D := b.next
    let sumsN : Array (Array Summand) := ctx.map fun c =>
      if c == cd.p then #[some Key.dz] else if ctx.size == 2 then #[] else #[none]
    let u := E.tuple ((Array.range ctx.size).map fun idx =>
      sumsN[idx]!.foldl (fun t s => add t (match s with | none => E.zero | some k => var b D k)) E.zero)
    b := b.pushP (.t j) `t (eqAt T (lhs D) u) (reflAt T u) skipT
    b := rewrites E b j ctx T lhs (ctx.map fun _ => none) sumsN acc skipT
  for i in [0:n] do
    let j := n - 1 - i
    let bi := cd.bs[j]!
    let dyA : Acc := acc[j+1]!
    let mul := bi.head.getAppFn.constName? == some ``HMul.hMul
    let accPre := acc
    -- the two path updates (position, summand), in the rule's order
    let mut updates : Array (Nat × Summand) := #[]
    if mul then
      let D := b.next
      b := b.push (.dy1 j) `dy₁ R (E.smul₁.instantiateRev #[pos b D bi.a, get b D dyA]) false
      let D := b.next
      b := b.push (.dy2 j) `dy₂ R (E.smul₂.instantiateRev #[pos b D bi.b, get b D dyA]) false
      let r := addTo b acc bi.b (.d j 0) (some (.dy1 j))
      let r := addTo r.1 r.2 bi.a (.d j 1) (some (.dy2 j))
      b := r.1
      acc := r.2
      updates := #[(bi.b, some (.dy1 j)), (bi.a, some (.dy2 j))]
    else
      let r := addTo b acc bi.a (.d j 0) dyA
      let r := addTo r.1 r.2 bi.b (.d j 1) dyA
      b := r.1
      acc := r.2
      updates := #[(bi.a, dyA), (bi.b, dyA)]
    if props then
      let ctx := cd.ctxs[j]!
      -- the summands each entry receives from the two path updates: `+ 0` from a chain's update
      -- of another entry, nothing from a single rule's (a two-entry context)
      let single := ctx.size == 2
      let sums : Array (Array Summand) := ctx.map fun c =>
        updates.filterMap fun (c', v) => if c' == c then some v else if single then none else some none
      let T := Tof j
      let T₁ := Tof (j + 1)
      let lhs := fun (D : Nat) => mkApp2 (var b D (.D j)) (var b D .dz) (var b D (.dc j))
      let D := b.next
      let summ := fun (D : Nat) (s : Summand) => match s with
        | none => E.zero
        | some k => var b D k
      let u := E.tuple ((Array.range ctx.size).map fun idx =>
        sums[idx]!.foldl (fun t s => add t (summ D s)) (get b D accPre[ctx[idx]!]!))
      -- the context, the bridge `D_{j+1} dz arg₀ = D_{j+1} dz dc_{j+1}`, and `t'_{j+1}`
      let C := ctxOf j D
      let pair0 := pair R T E.zero (var b D (.dc j))
      let (C', arg₀) := match cd.lifts[j]! with
        | some (p₁, p₂, q) =>
          (Expr.lam `L T₁ (.app (C.liftLooseBVars 0 1)
            (mkApp2 q (.bvar 0) (.app p₂ (pair0.liftLooseBVars 0 1)))) .default, Expr.app p₁ pair0)
        | none => (C, pair0)
      let D₁dz := Expr.app (var b D (.D (j + 1))) (var b D .dz)
      let dc₁ := var b D (.dc (j + 1))
      let br := congr T₁ T₁ arg₀ dc₁ D₁dz (reflAt T₁ dc₁)
      let r₁ := E.tuple (cd.ctxs[j+1]!.map fun c => get b D accPre[c]!)
      let h₁ := congr T₁ T (.app D₁dz arg₀) (.app D₁dz dc₁) C' br
      let h₂ := congr T₁ T (.app D₁dz dc₁) r₁ C' (var b D (.t' (j + 1)))
      b := b.pushP (.t j) `t (eqAt T (lhs D) u)
        (transAt T (lhs D) (.app C' (.app D₁dz dc₁)) u h₁ h₂) skipT
      b := rewrites E b j ctx T lhs (ctx.map fun c => accPre[c]!) sums acc skipT
  let D := b.next
  return (b, if props then var b D (.t' 0) else get b D acc[0]!)
where
  /-- The rewrites of level `j`: for every entry (its accumulator `base` and the summands the
  kernel added), `add_zero` on each `+ 0` and `zero_add` on the first update of a zero
  accumulator, each a `have hⱼₘ : Dⱼ dz dcⱼ = …`, then `t'ⱼ` with the tape's accumulators
  `accPost`. -/
  rewrites (E : Env) (b : VB) (j : Nat) (ctx : Ctx) (T : Expr) (lhs : Nat → Expr)
      (bases : Array Acc) (sums : Array (Array Summand)) (accPost : Array Acc) (skipT : Bool) :
      VB := Id.run do
    let R := E.R
    let mut b := b
    let at_ := fun (b : VB) (k : Key) => b.lvl.getD k 0
    let var := fun (b : VB) (D : Nat) (k : Key) => lv D (at_ b k)
    let get := fun (b : VB) (D : Nat) (a : Acc) => match a with
      | none => E.zero
      | some k => var b D k
    let add := fun (a c : Expr) => mkApp2 E.addH a c
    let eqAt := fun (T a c : Expr) => mkApp3 (mkConst ``Eq [1]) T a c
    let transAt := fun (T a c e h₁ h₂ : Expr) => mkAppN (mkConst ``Eq.trans [1]) #[T, a, c, e, h₁, h₂]
    let congr := fun (A B a₁ a₂ fn h : Expr) => mkAppN (mkConst ``congrArg [1, 1]) #[A, B, a₁, a₂, fn, h]
    let summ := fun (b : VB) (D : Nat) (s : Summand) => get b D s
    let mut prevKey : Key := .t j
    let mut m := 0
    -- per entry: the current term (by depth), whether it is still the atom `0`, the summands left
    let mut curs : Array (Nat → Expr) := (Array.range ctx.size).map fun idx =>
      let a := bases[idx]!
      fun D => get b D a
    let mut zeros : Array Bool := bases.map (·.isNone)
    let mut rests : Array (List Summand) := sums.map (·.toList)
    let tupleAt := fun (b : VB) (curs : Array (Nat → Expr)) (rests : Array (List Summand)) (D : Nat) =>
      E.tuple ((Array.range ctx.size).map fun i =>
        rests[i]!.foldl (fun t s => add t (summ b D s)) (curs[i]! D))
    -- the context `fun v => <the tuple with entry idx := v folded with its remaining summands>`
    let ctxLam := fun (b : VB) (curs : Array (Nat → Expr)) (rests : Array (List Summand))
        (idx : Nat) (tail : List Summand) (D : Nat) =>
      Expr.lam `v R (E.tuple ((Array.range ctx.size).map fun i =>
        if i == idx then tail.foldl (fun t s => add t (summ b (D + 1) s)) (.bvar 0)
        else rests[i]!.foldl (fun t s => add t (summ b (D + 1) s)) (curs[i]! (D + 1)))) .default
    for idx in [0:ctx.size] do
      repeat
        match rests[idx]! with
        | [] => break
        | s :: tail =>
          let D := b.next
          match s with
          | none =>
            let a := curs[idx]! D
            let lem := mkApp3 (mkConst ``add_zero [0]) R E.azc a
            let before := tupleAt b curs rests D
            let cl := ctxLam b curs rests idx tail D
            rests := rests.set! idx tail
            let after := tupleAt b curs rests D
            b := b.pushP (.h j m) `h (eqAt T (lhs D) after)
              (transAt T (lhs D) before after (var b D prevKey) (congr R T (add a E.zero) a cl lem))
              skipT
            prevKey := .h j m
            m := m + 1
          | some v =>
            if zeros[idx]! then
              let vE := var b D v
              let lem := mkApp3 (mkConst ``zero_add [0]) R E.azc vE
              let before := tupleAt b curs rests D
              let cl := ctxLam b curs rests idx tail D
              let b0 := b
              curs := curs.set! idx fun D => var b0 D v
              zeros := zeros.set! idx false
              rests := rests.set! idx tail
              let after := tupleAt b curs rests D
              b := b.pushP (.h j m) `h (eqAt T (lhs D) after)
                (transAt T (lhs D) before after (var b D prevKey) (congr R T (add E.zero vE) vE cl lem))
                skipT
              prevKey := .h j m
              m := m + 1
            else
              let c := curs[idx]!
              let b0 := b
              curs := curs.set! idx fun D => add (c D) (var b0 D v)
              rests := rests.set! idx tail
    let D := b.next
    let r' := E.tuple (ctx.map fun c => get b D accPost[c]!)
    b := b.pushP (.t' j) `t' (eqAt T (lhs D) r') (var b D prevKey) skipT
    return b

/-- The telescope by level; its root under it, `Eq.mp (congrArg₂ (HasRevFDeriv ℝ) hf (Eq.refl out₀))
(toHasRevFDeriv h₀)` with `hf : F₀ = f` by the primal telescope `A` of per-binding equalities
derived from the definitional hypotheses `dFₖ` (the output side `out₀` against `rawOut` is left to
the kernel); and the closed output `rawOut`, `out₀` with every `F'`, `F''` and `G'` value
substituted in place. -/
public structure Result where
  decls : Array Decl
  root : Expr
  rawOut : Expr
  /-- The output with the pullbacks as bound closures (`.closures`). -/
  fClos : Expr
  /-- The zeros-removed tape (`.tape`; `fClos` in the other modes). -/
  fTape : Expr

/-- The telescope for `f`; `restrict` selects the proj shapes. The output side is instantiated
bottom-up with the closed values, so `rawOut` is built once. `L` is the next level (an opaque
entry takes two). `skip` names the parts whose proofs are replaced by `sorryOf` with their
statements kept (kernel profiling only): `e` (every `eₖ`, `k < n`), `hf`, `vG`, `vp`, `v` (every
`vₖ`, `vp`, `vGₖ`, `vRoot`), `t` (every `tⱼ`, `hⱼₘ`, `t'ⱼ`), `hf'`, `h''`, `upd` (every `hG`, `h''`
and `h`; the root conversion stays). -/
public def build (pre f : Expr) (restrict : Bool) (mode : Out := .tape) (skip : List String := []) :
    MetaM Result := do
  let skips := fun (part : String) => skip.contains part
  -- the proof `v` of `ty`, or `sorryOf ty` when one of `parts` is skipped
  let pf := fun (parts : List String) (ty v : Expr) => if parts.any skips then sorryOf ty else v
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
  decls := decls.push (.letB `h (hasU sTop (ref lh lF 0) (ref lh lF' 0))
    (pf ["upd"] (hasU sTop (ref lh lF 0) (ref lh lF' 0)) hN) true)
  L := L + 1
  closed := closed.insert lF' outN
  let lF'Top := lF'
  -- for the primal telescope: the levels of `Fₖ` (`k = n … 0`) and `Gₖ`, the proj candidate's
  -- `p₁` of level `k`, and `valueₖ` as a function of the depth
  let mut lFs : Array Nat := Array.replicate (n + 1) lF
  let mut lGs : Array Nat := Array.replicate n 0
  let mut p1s : Array (Option Expr) := Array.replicate n none
  let mut vals : Array (Nat → Expr) := Array.replicate n fun _ => dummy
  let mut lvls : Array Lvl := #[]
  for i in [0:n] do
    -- the construction is mostly pure: check the run's heartbeat budget once per level
    Core.checkSystem "spike-rev"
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
    decls := decls.push (.letB `hG (hasU s (ref lhG lG 0) (ref lhG lG' 0))
      (pf ["upd"] (hasU s (ref lhG lG 0) (ref lhG lG' 0)) hG) true)
    L := L + 1
    closed := closed.insert lG' G'
    lGs := lGs.set! k lG
    -- the continuation: `h_{k+1}` directly, or lifted to `ℝ × T (ctx k)` by the proj rule
    let direct := ctxN == ctxE
    let mut lF'c := lF'
    let mut lhc := lh
    let mut p₁ := dummy
    let mut lift : Option (Nat × Expr × Expr × Expr) := none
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
        let a := a.push (sorryOf (binderTy E.projTy 26 a))
        -- `hdec : Decomposition K p₁ p₂ q`, skipped as `hp₁`: the spike's `p₂ := 0` and `q`
        -- dropping the dead entries are no decomposition (the zeros-removed tape)
        a.push (sorryOf (binderTy E.projTy 27 a))
      let lF'' := L
      decls := decls.push (.letB `F'' (fnT' sE)
        (E.projR.concl.appArg!.instantiateRev (projArgs (ref lF''))) false)
      L := L + 1
      let lh'' := L
      decls := decls.push (.letB `h'' (hasU sE (ref lh'' lFp 0) (ref lh'' lF'' 0))
        (pf ["h''", "upd"] (hasU sE (ref lh'' lFp 0) (ref lh'' lF'' 0))
          (mkAppN E.projR.const (projArgs (ref lh'')))) true)
      L := L + 1
      closed := closed.insert lF'' (E.projR.concl.appArg!.instantiateRev (projArgs (refO closed)))
      lF'c := lF''
      lhc := lh''
      p1s := p1s.set! k (some p₁)
      lift := some (lF'', p₁, p₂, q)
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
      (pf ["upd"] α (mkApp4 (mkConst ``Eq.mpr [0]) α β cong (mkAppN E.letR.const (letArgs (ref lhk)))))
      true)
    L := L + 1
    closed := closed.insert lF'k (E.letR.concl.appArg!.instantiateRev (letArgs (refO closed)))
    lF := lFk
    lF' := lF'k
    lh := lhk
    lFs := lFs.set! k lFk
    vals := vals.set! k value
    lvls := lvls.push { s := s, mul := mul, A' := A', B' := B', lF' := lF'k, lG' := lG', lift := lift }
  -- the root: `toHasRevFDeriv h₀ : HasRevFDeriv ℝ F₀ out₀`
  let convArgs := fun (r : Nat → Nat → Expr) =>
    #[R, E.rc] ++ E.XR ++ E.XR ++ #[r lF 0, r lF' 0, r lh 0]
  let N := L
  let hRoot := mkAppN E.convR.const (convArgs (ref N))
  let out₀ := E.convR.concl.appArg!.instantiateRev (convArgs (ref N))
  let rawOut := E.convR.concl.appArg!.instantiateRev (convArgs (refO closed))
  let eqAt := fun (T a b : Expr) => mkApp3 (mkConst ``Eq [1]) T a b
  let reflAt := fun (T a : Expr) => mkApp2 (mkConst ``Eq.refl [1]) T a
  let transAt := fun (T a b c h₁ h₂ : Expr) => mkAppN (mkConst ``Eq.trans [1]) #[T, a, b, c, h₁, h₂]
  let congr := fun (A B a₁ a₂ fn h : Expr) => mkAppN (mkConst ``congrArg [1, 1]) #[A, B, a₁, a₂, fn, h]
  let pair := fun (A B a b : Expr) => mkApp4 (prodConst ``Prod.mk) A B a b
  let snd := fun (A B e : Expr) => mkApp3 (prodConst ``Prod.snd) A B e
  -- the pullback type `ℝ → T → T` and the Update output type `ℝ × (ℝ → T → T)` at a context type
  let pbT := fun (T : Expr) => Expr.forallE `dy R (.forallE `dx T T .default) .default
  let outT := fun (T : Expr) => mkApp2 (prodConst ``Prod) R (pbT T)
  let Tof := fun (k : Nat) => E.T[ctxs[k]!.size - 1]!
  let lvlOf : Nat → Lvl := fun k => lvls[n - 1 - k]!
  -- a rule output applied to a marker `x` and its first `m` lets peeled off; `(rest, markers)`
  let peelOut := fun (o : Expr) (m : Nat) => peel o (m + 1)
  /- The telescope under `funext fun x =>` (`x` at level `base`), with the proof's `Prop`
  declarations when `props`: the source lets `yᵢ` and the context tuples `lᵢ` of more than two
  entries (the others are inlined at their uses by `lOf`, `l₀` as `x`), then with `props && withE`
  the primal `eₖ` (`k = n … 0`), after which `hf`'s prefix is returned; otherwise `Dₙ`, `vₙ`, and
  per level `k = n-1 … 0`: `Gpₖ`, `vGₖ`, when lifted `Dp_{k+1}`, `vp_{k+1}`, then `Dₖ`, `vₖ`, and
  finally `vRoot`. Without `props` (the output `f'Clos`) only the lets, with their own levels. -/
  let genBody := fun (base : Nat) (props withE : Bool) => Id.run do
    let mut b : VB := { next := base + 1, lvl := ({} : Std.HashMap Key Nat).insert .x base }
    let at_ := fun (b : VB) (k : Key) => b.lvl.getD k 0
    let var := fun (b : VB) (D : Nat) (k : Key) => lv D (at_ b k)
    let pos := fun (b : VB) (D j : Nat) => var b D (if j == 0 then .x else .y j)
    -- the context tuple `lₖ`: inlined at its uses when it has at most two entries (`l₀` is `x`),
    -- let-bound otherwise (the full candidate's `lₖ = (yₖ, l_{k-1})` for `k ≥ 2`)
    let inl := fun (k : Nat) => ctxs[k]!.size ≤ 2
    let lOf := fun (b : VB) (D k : Nat) =>
      if !inl k then var b D (.l k)
      else if k == 0 then var b D .x
      else if restrict then E.tuple (ctxs[k]!.map (pos b D))
      else pair R E.T[k-1]! (pos b D k) (var b D .x)
    unless inl 0 do b := b.push (.l 0) `l E.T[0]! (var b b.next .x) false
    for i in [1:n+1] do
      let bi := bs[i-1]!
      let D := b.next
      b := b.push (.y i) `y R (mkApp2 bi.head (pos b D bi.a) (pos b D bi.b)) false
      unless inl i do
        let D := b.next
        let value := if restrict then E.tuple (ctxs[i]!.map (pos b D))
          else pair R E.T[i-1]! (pos b D i) (lOf b D (i - 1))
        b := b.push (.l i) `l (Tof i) value false
    let eaLen := b.decls.size
    let mut eaLenE := eaLen
    -- the primal `eₖ`: only in `hf`'s body (`withE`, which returns after them); dead in `hf'`'s,
    -- where each opaque binder would make the kernel re-instantiate them (they refer to every level)
    if props && withE then
      let Fl := fun (b : VB) (D k : Nat) => Expr.app (lv D lFs[k]!) (lOf b D k)
      let D := b.next
      b := b.push (.e n) `e (eqAt R (Fl b D n) (pos b D p)) (reflAt R (pos b D p)) true
      for i in [0:n] do
        let k := n - 1 - i
        let D := b.next
        let s := ctxs[k]!.size
        let arg := fun (D : Nat) (y : Expr) =>
          let t := pair R E.T[s-1]! y (lOf b D k)
          match p1s[k]! with
          | some p₁ => Expr.app p₁ t
          | none => t
        let F₁ := fun (D : Nat) => lv D lFs[k+1]!
        let Gl := Expr.app (lv D lGs[k]!) (lOf b D k)
        let y := pos b D (k + 1)
        let yp := pos b D p
        let step := mkAppN (mkConst ``congrFun [1, 1]) #[E.T[s-1]!, .lam `_ E.T[s-1]! R .default,
          lv D lFs[k]!, vals[k]! D, lv D (lFs[k]! + 1), lOf b D k]
        let mid := Expr.app (F₁ D) (arg D Gl)
        let cong := congr R R Gl y (.lam `y R (.app (F₁ (D + 1)) (arg (D + 1) (.bvar 0))) .default)
          (reflAt R y)
        let inner := transAt R mid (Fl b D (k + 1)) yp cong (var b D (.e (k + 1)))
        b := b.pushP (.e k) `e (eqAt R (Fl b D k) yp) (transAt R (Fl b D k) mid yp step inner)
          (skips "e")
      eaLenE := b.decls.size
      -- `hf` needs only this prefix
      return (b, eaLen, eaLenE, fun (_ : Nat) => dummy)
    -- `Dₙ`: the path's raw pullback at `lₙ`, the output body with its lets substituted
    let D := b.next
    let Dn := Id.run do
      let mut e := outN.bindingBody!.instantiate1 (lOf b D n)
      while e.isLet do e := e.letBody!.instantiate1 e.letValue!
      return e.getArg! 3
    b := b.push (.D n) `D (pbT (Tof n)) Dn false
    if props then
      let D := b.next
      let rhs := pair R (pbT (Tof n)) (pos b D p) (var b D (.D n))
      b := b.pushP (.v n) `v (eqAt (outT (Tof n)) (.app (lv D lF'Top) (lOf b D n)) rhs)
        (reflAt (outT (Tof n)) rhs) (skips "v")
    for i in [0:n] do
      let k := n - 1 - i
      let L : Lvl := lvlOf k
      let bi := bs[k]!
      let Tk := Tof k
      let TE := E.T[L.s]!
      -- the continuation's output `F'_{k+1}`
      let lF'₁ := if k + 1 == n then lF'Top else (lvlOf (k + 1)).lF'
      -- `Gpₖ`: the operator rule's pullback with `y`, `z` the operands and `df`, `dg` the raw paths' pullbacks
      let D := b.next
      let opOut := (if L.mul then E.mulR else E.addR).concl.appArg!.instantiateRev
        ((if L.mul then #[R, E.rc] ++ E.X L.s else #[R, E.rc] ++ E.X L.s ++ E.XR)
          ++ Array.replicate 6 dummy)
      let (body, m) := peelOut opOut 6
      let lk := lOf b D k
      let Gp := substM m #[dummy, dummy, pos b D bi.a, snd R (pbT Tk) (.app L.A' lk), dummy,
        pos b D bi.b, snd R (pbT Tk) (.app L.B' lk)] (body.getArg! 3)
      b := b.push (.Gp k) `Gp (pbT Tk) Gp false
      if props then
        let D := b.next
        let rhs := pair R (pbT Tk) (pos b D (k + 1)) (var b D (.Gp k))
        b := b.pushP (.vG k) `vG (eqAt (outT Tk) (.app (lv D L.lG') (lOf b D k)) rhs)
          (reflAt (outT Tk) rhs) (skips "vG" || skips "v")
      -- when lifted: `Dp_{k+1}`, the proj rule's pullback with `dg'` the next level's `D`
      let mut cKey : Key := .D (k + 1)
      let mut vKey : Key := .v (k + 1)
      if let some (lF'', p₁, p₂, q) := L.lift then
        let D := b.next
        let projOut := E.projR.concl.appArg!.instantiateRev
          (#[R, E.rc] ++ E.X (L.s + 1) ++ E.XR ++ E.X (ctxs[k+1]!.size) ++ E.XR
            ++ #[dummy, dummy, p₁, p₂, q] ++ Array.replicate 5 dummy)
        let (body, m) := peelOut projOut 4
        let Dp := substM m #[dummy, dummy, dummy, dummy, var b D (.D (k + 1))] (body.getArg! 3)
        b := b.push (.Dp (k + 1)) `Dp (pbT TE) Dp false
        if props then
          let D := b.next
          -- `Cp := fun p => let x := p; let y := x.1; let dg' := x.2; (y, fun dy dx => …)`
          let (rest, _) := peelOut projOut 1
          let Cp := abstractLet rest
          let T₁ := Tof (k + 1)
          let F₁ := lv D lF'₁
          let yl := pair R Tk (pos b D (k + 1)) (lOf b D k)
          let lhs := Expr.app (lv D lF'') yl
          let l₁ := lOf b D (k + 1)
          let rhs := pair R (pbT TE) (pos b D p) (var b D (.Dp (k + 1)))
          let mid := Expr.app Cp (.app F₁ l₁)
          let h₁ := congr (outT T₁) (outT TE) (.app F₁ (.app p₁ yl)) (.app F₁ l₁) Cp
            (congr T₁ (outT T₁) (.app p₁ yl) l₁ F₁ (reflAt T₁ l₁))
          let h₂ := congr (outT T₁) (outT TE) (.app F₁ l₁)
            (pair R (pbT T₁) (pos b D p) (var b D (.D (k + 1)))) Cp (var b D (.v (k + 1)))
          b := b.pushP (.vp (k + 1)) `vp (eqAt (outT TE) lhs rhs)
            (transAt (outT TE) lhs mid rhs h₁ h₂) (skips "vp" || skips "v")
        cKey := .Dp (k + 1)
        vKey := .vp (k + 1)
      -- `Dₖ`: the let rule's pullback with `df'` the continuation's `D` and `dg'` `Gpₖ`
      let D := b.next
      let letOut := E.letR.concl.appArg!.instantiateRev
        (#[R, E.rc] ++ E.X L.s ++ E.XR ++ E.XR ++ Array.replicate 6 dummy)
      let (body, m) := peelOut letOut 6
      let Dk := substM m #[dummy, dummy, dummy, var b D (.Gp k), dummy, dummy, var b D cKey]
        (body.getArg! 3)
      b := b.push (.D k) `D (pbT Tk) Dk false
      if props then
        let D := b.next
        -- the let rule's output at `lₖ` with `g' := G'ₖ`, `f'` the continuation's output
        let Fc := lv D (match L.lift with | some (lF'', _, _, _) => lF'' | none => lF'₁)
        let lk := lOf b D k
        let outK := E.letR.concl.appArg!.instantiateRev
          (#[R, E.rc] ++ E.X L.s ++ E.XR ++ E.XR ++ #[dummy, dummy, lv D L.lG', Fc, dummy, dummy])
        let (rest₁, m₁) := peelOut outK 0
        let C₁ := substM m₁ #[lk] (abstractLet rest₁)
        let (rest₂, m₂) := peelOut outK 3
        let C₂ := substM m₂ #[dummy, dummy, dummy, var b D (.Gp k)] (abstractLet rest₂)
        let yGp := pair R (pbT Tk) (pos b D (k + 1)) (var b D (.Gp k))
        let lhs := Expr.app (lv D L.lF') lk
        let rhs := pair R (pbT Tk) (pos b D p) (var b D (.D k))
        -- `A := ((y_{k+1}, Gpₖ).1, lₖ)`, what `C₁ (y_{k+1}, Gpₖ)` applies the continuation's output to
        let A := pair R Tk (mkApp3 (prodConst ``Prod.fst) R (pbT Tk) yGp) lk
        let lc := match L.lift with
          | some _ => pair R Tk (pos b D (k + 1)) lk
          | none => lOf b D (k + 1)
        let mid₁ := Expr.app C₁ yGp
        let mid₂ := Expr.app C₂ (.app Fc lc)
        let h₁ := congr (outT Tk) (outT Tk) (.app (lv D L.lG') lk) yGp C₁ (var b D (.vG k))
        let h₂ := congr (outT TE) (outT Tk) (.app Fc A) (.app Fc lc) C₂
          (congr TE (outT TE) A lc Fc (reflAt TE lc))
        let h₃ := congr (outT TE) (outT Tk) (.app Fc lc) (pair R (pbT TE) (pos b D p) (var b D cKey)) C₂
          (var b D vKey)
        b := b.pushP (.v k) `v (eqAt (outT Tk) lhs rhs)
          (transAt (outT Tk) lhs mid₁ rhs h₁ (transAt (outT Tk) mid₁ mid₂ rhs h₂ h₃)) (skips "v")
    -- the root: `out₀ l₀ = (yₚ, fun dz => D₀ dz 0)` from `v₀` by the conversion's output context
    let pairRT := mkApp2 (prodConst ``Prod) R (.forallE `dy R R .default)
    let D := b.next
    let fin := fun (D : Nat) => pair R (.forallE `dy R R .default) (pos b D p)
      (.lam `dz R (mkApp2 (var b (D + 1) (.D 0)) (.bvar 0) E.zero) .default)
    if props then
      let convOut := E.convR.concl.appArg!.instantiateRev (convArgs (ref D))
      let (rest, m) := peelOut convOut 0
      let Cr := substM m #[lOf b D 0] (abstractLet rest)
      let lhs := Expr.app convOut (lOf b D 0)
      let v₀ := pair R (pbT E.T[0]!) (pos b D p) (var b D (.D 0))
      b := b.pushP .vRoot `vRoot (eqAt pairRT lhs (fin D))
        (congr (outT E.T[0]!) pairRT (.app (lv D (lvlOf 0).lF') (lOf b D 0)) v₀ Cr (var b D (.v 0)))
        (skips "v")
    return (b, eaLen, eaLenE, fin)
  Core.checkSystem "spike-rev"
  let (pbE, _, eaLenE, _) := genBody N true true
  Core.checkSystem "spike-rev"
  let (pb, _, _, finP) := genBody N true false
  Core.checkSystem "spike-rev"
  let (cb, _, _, finC) := genBody 0 false false
  Core.checkSystem "spike-rev"
  let fClos := Expr.lam `x R (tele cb.decls (finC cb.next)) .default
  -- `hf : F₀ = f` (the primal prefix ending in `e₀`), `hf' : out₀ = f'Clos` (the whole telescope)
  let fT := Expr.forallE `x R R .default
  let f'T := Expr.forallE `x R (mkApp2 (prodConst ``Prod) R (.forallE `dy R R .default)) .default
  let F₀ := lv N lFs[0]!
  let eaDecls := pbE.decls.extract 0 eaLenE
  let e₀ := pbE.lvl.getD (.e 0) 0
  let hf := pf ["hf"] (mkApp3 (mkConst ``Eq [1]) fT F₀ f)
    (mkAppN (mkConst ``funext [1, 1]) #[R, .lam `x R R .default, F₀, f,
      .lam `x R (tele eaDecls (lv (e₀ + 1) e₀)) .default])
  let hf'Of := fun (o hf' : Expr) => pf ["hf'"] (mkApp3 (mkConst ``Eq [1]) f'T out₀ o) hf'
  let rel := pre.appFn!
  let _ := finP
  match mode with
  | .raw =>
    let relEq := mkAppN (mkConst ``congrArg₂ [1, 1, 1])
      #[fT, f'T, mkSort 0, rel, F₀, f, out₀, rawOut, hf,
        hf'Of rawOut (mkApp2 (mkConst ``Eq.refl [1]) f'T out₀)]
    return {
      decls := decls,
      root := mkAppN (mkConst ``Eq.mp [0]) #[mkApp2 rel F₀ out₀, mkApp pre rawOut, relEq, hRoot],
      rawOut := rawOut, fClos := fClos, fTape := fClos }
  | .closures =>
    let vRoot := pb.lvl.getD .vRoot 0
    let hf' := hf'Of fClos <| mkAppN (mkConst ``funext [1, 1]) #[R, .lam `x R f'T.bindingBody! .default,
      out₀, fClos, .lam `x R (tele pb.decls (lv (vRoot + 1) vRoot)) .default]
    let relEq := mkAppN (mkConst ``congrArg₂ [1, 1, 1])
      #[fT, f'T, mkSort 0, rel, F₀, f, out₀, fClos, hf, hf']
    return {
      decls := decls,
      root := mkAppN (mkConst ``Eq.mp [0]) #[mkApp2 rel F₀ out₀, mkApp pre fClos, relEq, hRoot],
      rawOut := rawOut, fClos := fClos, fTape := fClos }
  | .tape =>
    let lifts := (Array.range n).map fun j => (lvlOf j).lift.map fun (_, p₁, p₂, q) => (p₁, p₂, q)
    let cd : CotData := { bs := bs, p := p, ctxs := ctxs, lifts := lifts }
    -- the proof's telescope under `dz` continues the `x` body; the statement's tape body uses
    -- the same outer levels without the proofs; `f'Tape` is closed
    let (cb, tBody) := genCot E cd false true pb (skips "t")
    Core.checkSystem "spike-rev"
    let (sb, sBody) := genCot E cd false false { pb with decls := #[] }
    Core.checkSystem "spike-rev"
    let mut fb : VB := { next := 1, lvl := ({} : Std.HashMap Key Nat).insert .x 0 }
    for i in [1:n+1] do
      let bi := bs[i-1]!
      let D := fb.next
      let posF := fun (j : Nat) => lv D (if j == 0 then 0 else fb.lvl.getD (.y j) 0)
      fb := fb.push (.y i) `y R (mkApp2 bi.head (posF bi.a) (posF bi.b)) false
    let (fb', fBody) := genCot E cd false false fb
    let pairRT := mkApp2 (prodConst ``Prod) R (.forallE `dy R R .default)
    let rr := Expr.forallE `dy R R .default
    let Dp := fb.next
    let fTape := Expr.lam `x R (tele fb.decls (mkApp4 (prodConst ``Prod.mk) R rr
      (lv Dp (fb.lvl.getD (.y p) 0))
      (.lam `dz R (tele (fb'.decls.extract fb.decls.size fb'.decls.size) fBody) .default))) .default
    -- `out₀ l₀ = (yₚ, fun dz => D₀ dz 0) = (yₚ, fun dz => tape)` at the depth after the `x` body
    let D := pb.next
    let varP := fun (D : Nat) (k : Key) => lv D (pb.lvl.getD k 0)
    let yp := varP D (.y p)
    let lhsFn := Expr.lam `dz R (mkApp2 (varP (D + 1) (.D 0)) (.bvar 0) E.zero) .default
    let rhsFn := Expr.lam `dz R (tele sb.decls sBody) .default
    let pairY := fun (g : Expr) => mkApp4 (prodConst ``Prod.mk) R rr yp g
    let hDz := mkAppN (mkConst ``funext [1, 1]) #[R, .lam `dz R R .default, lhsFn, rhsFn,
      .lam `dz R (tele (cb.decls.extract pb.decls.size cb.decls.size) tBody) .default]
    let cg := mkAppN (mkConst ``congrArg [1, 1]) #[rr, pairRT, lhsFn, rhsFn,
      mkApp3 (prodConst ``Prod.mk) R rr yp, hDz]
    let convOut := E.convR.concl.appArg!.instantiateRev (convArgs (ref D))
    let l₀ := if ctxs[0]!.size ≤ 2 then varP D .x else varP D (.l 0)
    let body := mkAppN (mkConst ``Eq.trans [1]) #[pairRT, .app convOut l₀,
      pairY lhsFn, pairY rhsFn, varP D .vRoot, cg]
    let hf' := hf'Of fTape <| mkAppN (mkConst ``funext [1, 1]) #[R, .lam `x R f'T.bindingBody! .default,
      out₀, fTape, .lam `x R (tele pb.decls body) .default]
    let relEq := mkAppN (mkConst ``congrArg₂ [1, 1, 1])
      #[fT, f'T, mkSort 0, rel, F₀, f, out₀, fTape, hf, hf']
    return {
      decls := decls,
      root := mkAppN (mkConst ``Eq.mp [0]) #[mkApp2 rel F₀ out₀, mkApp pre fTape, relEq, hRoot],
      rawOut := rawOut, fClos := fClos, fTape := fTape }

/-- The closed un-normalized output for `f` alone (`pre` is built here): the emitter's input. -/
public def rawOut (f : Expr) (restrict : Bool) : MetaM Expr := do
  return (← build (← realPre f) f restrict .raw).rawOut

/-- `(f', proof)` with `proof : pre f'`: `f'` is `f'Clos` (`mode := .closures`, the pullbacks as
bound closures, proved by the `v` telescope) or `rawOut` (`.raw`, identified with `out₀` by the
kernel); the telescope ends in the `Eq.mp` transport of the conversion. `skip` as in `build`. -/
public def synth (pre f : Expr) (restrict : Bool) (mode : Out := .tape) (skip : List String := []) :
    MetaM (Expr × Expr) := do
  let r ← build pre f restrict mode skip
  return (match mode with | .raw => r.rawOut | .closures => r.fClos | .tape => r.fTape,
    tele r.decls r.root)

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

/-- The tape of `fun x => let y₁ := …; …; let yₙ := …; yₚ` (`bs`, `p`, `n = bs.size` from
`parse`): the primal lets with the rules' `*` and `+` (`rawOut`'s primal part is the rules'
output), then `(yₚ, fun dz => …)` whose body `genCot` builds with sparse accumulators, a map from
position to the current cotangent, initially the atom `0` everywhere (the `(0, dx)` of `let_rule`
and the `0` of `toHasRevFDeriv`): `yₚ`'s accumulator receives `dz` first (`Fₙ`'s projection chain,
`0 + dz`); then for `k = n … 1` with `yₖ := y_a ⊙ y_b` and `dy := acc[k]`: for `*`,
`dy₁ := conj y_a • dy` and `dy₂ := conj y_b • dy` are bound, then `acc[b] += dy₁`, then
`acc[a] += dy₂`; for `+`, `acc[a] += dy`, then `acc[b] += dy`; the result is `acc[0]`.
`acc[j] += v` binds `d := acc[j] + v` when `keepZeros` or `acc[j]` is not the atom `0`; otherwise
the accumulator becomes `v` without a binding (`0 + v`, as the Phase 3 tier would do with
`zero_add`). `0`, `+` and `conj y • dy` are the rules' terms (`Env`). Levels: `x = 0`, `yᵢ = i`,
`dz = n + 1`, then one per binding. Pinned to the oracle as described in `## The tape`; the same
generator builds the `Out.tape` output and its proof. -/
public def tape (bs : Array Binding) (p n : Nat) (keepZeros : Bool) : MetaM Expr := do
  let R := mkConst ``Real
  let E ← mkEnv (← realPre (.lam `x R (.bvar 0) .default)) 0
  let cd : CotData := { bs := bs, p := p, ctxs := #[], lifts := #[] }
  let mut fb : VB := { next := 1, lvl := ({} : Std.HashMap Key Nat).insert .x 0 }
  for i in [1:n+1] do
    let bi := bs[i-1]!
    let D := fb.next
    let posF := fun (j : Nat) => lv D (if j == 0 then 0 else fb.lvl.getD (.y j) 0)
    let op := if bi.head.getAppFn.constName? == some ``HMul.hMul then E.mulOp else E.addOp
    fb := fb.push (.y i) (Name.mkSimple s!"y{i}") R (mkApp2 op (posF bi.a) (posF bi.b)) false
  let (fb', body) := genCot E cd keepZeros false fb
  let rr := Expr.forallE `dz R R .default
  return .lam `x R (tele fb.decls (mkApp4 (prodConst ``Prod.mk) R rr (lv fb.next (fb.lvl.getD (.y p) 0))
    (.lam `dz R (tele (fb'.decls.extract fb.decls.size fb'.decls.size) body) .default))) .default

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
