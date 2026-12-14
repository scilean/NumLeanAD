/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Rule
public meta import NumLeanAD.Meta.Tactic.DataSynth.Close
public meta import NumLeanAD.Meta.Tactic.DataSynth.Emit
public import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Forward engine

`synthFwd goal` for `goal = @R K _ X _ _ Y _ _ f` returns `f'` and a proof of `goal f'`. The
strategy is the one of the spike (`Tests/NumLeanADTests/Spike/FunVars.lean`): function variables, connected to the
statement by per-binding equalities. A *node* stands for `x`, a constant or one subterm `v` of the
body of `f = fun x => body`: its atom `y` in open terms, its output variable `p`, the function
variables `F`, `F'`, `h : R K F F'` and the equations `e : F x = y`, `e' : F' x dx = p`. Subterms
are visited bottom-up and memoized by the pointer of the shared open term; an application is
matched in atom form (its arguments at the entries of the rule replaced by their atoms). One rule
application appends O(1) declarations to four telescopes, each closed once at the end:

* the proof: `let F := rule.fn args; let F' := rule.out args; have h := thm args`;
* `f'`: `fun x dx => …; let y₁ := …; let y₂ := …; …`, the bindings that the smart constructor
  emits for the body of `rule.out` at `x`, `dx` and the slots' `p`; the node's `p` is the
  materialized value, a pair of atoms `(y₁, y₂)` (or of the variables and atoms it reduced to);
* `A`, under `x`: `let y := v` in atom form and `have e := congrSlots (c ·) e₁ …`;
* `B`, under `x dx`: the emitted bindings of `f'` and `have e' := congrSlots G e₁' …`, where `G`
  is the body of `rule.out` as a function of the slots' outputs, built once per rule instance.

`x` and constants are nodes of the `id` and `const` rules; `(x, dx)` and `(c, 0)` go through the
smart constructor too (a non-atomic constant is bound once, `0` is an atom). A `simple` rule on an
argument other than `x` is the `comp` rule with the `simple` rule for its outer function, unless
the argument is a projection chain of `x` (`Node.chain`: `x.1`, `x.2.1`, …, the nodes of the
projection rules of a registered structure, of the engine's relation, on such a node) and the relation has the
restriction lemmas `restrict.<proj>` (`HasRevFDerivUpdate`, `Struct.lean`): then the rule applies at
the component and is wrapped along the chain (`restrictPieces`), so that its pullback updates that
component of the cotangent instead of adding a one-hot into the whole (the `getElem` of a tensor in
a fold's packed pair writes one entry). The proof ends in `fwdTransport R h A B`. The kernel
checks an equation by one unfolding of each side and identifies the let telescopes of `f` and `f'`
with `A` and `B` by zeta.

The output is normalized on emit (`Emit.lean`): the body of the rule's output at the slots'
pairs is emitted through `emitValue` into the engine's scope, with the engine's variable supply,
so its lets are hoisted, its projections of the slots' pairs reduce, its aliases vanish and its
pair is virtual: only the components are bound. `f'` returns the tuple `(y₁, y₂)` (`Node.p`), but
the proof side never contains it, since it grows with the node's depth on a product family and
closing it would be O(depth) per binder: `B` binds a kernel-only variable `qv := T`, where `T`
is `p` with the slots' outputs and their sub-tuples replaced by their `qv` and its projections
(`nameOut`), and `e' : F' x dx = qv` is the congruence over the raw body at the slots' `qv`
(the kernel identifies it with `T` by zeta of `qv` and the bindings and projection reduction:
local). The final equation of `B` is identified with `f'` by the kernel, by zeta of the lets of
both sides and projection reduction. `f'` is closed without its dead bindings; `A`, `B` and the
proof may keep them (kernel-only: a dead let is harmless under zeta).
With `normalize := false` the Phase 1 output `let p := <raw body>` is kept, for the oracle
comparison. The time in the emitter is `Stats.emitNanos`, its visits `Stats.emitVisits`. The
emission of a rule instance's output body depends only on the instance and the shape of the slots'
outputs (tuples of atoms, numerals included), so the first node of a shape is emitted and the
package (bindings, twins, equalities, `p`, `praw`, proof) abstracted over the variables of its
slots' outputs, and the later ones instantiate that telescope (`emitNode`, `Stats.emitCached`): a
node costs a few `instantiateRev` calls instead of a walk of the body.
With `simp` (and `normalize`), the emitter runs its propositional tier (`Emit.lean`) under the
engine's context: a node's emission adds its twins, `Hₖ` and `qv` to `B` before `e'`, which then
goes through the node proof `s : praw = p` by `Eq.trans` (the kernel identifies the congruence's
raw output with `praw` by zeta of the twins). Nothing is checked here. Counters:
`Stats.isDefEqFallbacks` is the number of `Meta.isDefEq` results the matcher cached for instance
arguments (`Sym.State.defEqI`, by pointer pair) and `Stats.instSyntheses` the growth of `Meta`'s
instance cache over the run, both read once at the end; instances come from the match and from
the rules' conclusions, for the type of a constant from `synthInst` (once per type and class),
and for a firing rewrite from the simp theorem's instance arguments.

Cost model (the engine is interpreted; see `docs/design/engine.md`). A rule at given universe levels is
compiled once per run into an `InstTmpl` by running the construction on placeholder variables and
abstracting them: a rule instance (a new value of the pattern variables, for instance a new
product type) is then one instantiation of `instPack`, and a node one instantiation of
`nodePack`. The terms of the declarations are instantiated with `Expr.instantiateRev` rather than
the sharing builders: they are only closed, never matched or memoized, and everything the engine
matches or memoizes (open bodies, atoms, keys, prefixes, types) stays maximally shared. The
engine's variables are `varBase.k` with dense `k`, so `closeTelescope` finds their positions
through an array. `f'` is hash-consed when closed; the proof, consumed by the kernel only, is not.

Premises under binders (Phase 5): a lambda body `fun i => v` is a node of the `pi` rule
(`piNode`), whose premise `hf : ∀ i, R K (fun x => f x i) (f' i)` is under the binder. The body is
visited in a *scope* (`withScope`): the binder is a parameter, a fresh variable declared in the
context, and every declaration an engine site creates inside the scope is a *family* (`newDecl`):
`F_fam : ∀ i, X → Y := fun i => …` pushed onto the flat telescopes `decls`/`eqA`/`eqB`, the node's
field being the application `F_fam i` (shared, so keys and memo see it as any term). The context
thus stays one flat telescope. The emitter's bindings of the scope stay plain in `outs` (the
child's program, swapped in for the scope and closed once into `fun i => let …; p`, the closure the
pi node registers for the emitter under the family of the child's `qv`), while `B`'s copy of them,
the twins, `Hₖ` and `qv` are renamed to families (`renameB`). The pi rule is then applied to the
families (`famOf`): `f := fun x i => F_fam i x`, `f' := F'_fam`, `hf := h_fam`, `e := funext e_fam`,
`e' := congrArg E (funext e'_fam)` then the emitter's proof, type-correct by beta and eta. A node
created under a binder is never reused outside its scope (`Node.scope`, `State.activeScopes`), and
`isConst` decides a term whose maximal variable is a parameter by a pointer-cached traversal
(`dependsX`). Nested lambdas are nested scopes, families over all the active parameters. A `fn`
rule's slot with binders (`Rule.slotBinders`: the sum rule's `hf : ∀ i, R K (f · i) (f' i)`) takes a
lambda argument `fun is => body`: the body is visited in a scope and the slot's node is the *family
node* of its root (`famNode`), whose fields are the families (`F : ∀ is, X → Y`, the atom
`y : ∀ is, Y`, `Fx := fun is => F is x`, `e := funext eᵢ`, …), so the key's entry has the family as
the argument, the template takes the families as the slot's inputs (`f := fun x is => F is x`,
`f' := F'`, `hf := h`, the output's marker `fun is _ _ => aᵢ is`) and the congruences need no new
lemma; the node's output is emitted without the compiled-emission cache, the family's closure being
replayed where the rule's output applies it. A *packed* slot (`Rule.slotPacked`: the fold rules'
`hf : ∀ i, R K (fun xa : X × A => f xa.1 xa.2 i) (f' i)`) takes the argument `f x : A → ∀ is, A` of
the body (`fun acc is => …`): the body is visited in a scope whose function parameters are `is` and
whose *value* parameter is the packed domain `xa : X × A` (forward mode adds the tangent `dxa`), the
engine's variable there (`withDomain`, with the `id` prefix at `X × A`), the body's `x` and `acc`
replaced by `xa.1` and `xa.2` once (`packedSlot`); a declaration is a family over the parameters of
its telescope (`Scope.forTele`: `F`, `F'`, `h` over `is`, the equations of `A` over `is xa`, those
of `B` and the program over `is xa dxa`). The slot's node (`famNodePacked`) has the atom
`y := fun acc is => yᵢ is (x, acc)` bound in `A`, `Fx := fun acc is => F is (x, acc)`,
`e := funext (fun acc is => eᵢ is (x, acc))`, and on the output side the premise's output type
`∀ is, X × A → (X × A →) P` (the family `qv` of the child's `qv`, `e' := funext e'ᵢ`), so the
template takes `f := fun x acc is => F is (x, acc)` (the premise's function up to the kernel's
structure eta), `f' := F'`, `hf := h`, and the rule's output applies `qv` to pairs, which the
emitter replays with the pairs virtual. A memo or atom hit must be of the engine's domain: a
constant of a let level or of a fold's body is a leaf per domain.

Reverse mode (`Rev.lean`) shares this machinery: an output with one binder (`Pre.arity`, `Ctx.dx`
optional, `Ctx.xs` what `F'` is applied to), nodes whose output is a pair `(y, D)` with `D` a
closure (`emitOutRev`, `outputRev`: the proof side binds `D := raw.2` and `qv := (y, D)`), the
`simple` rules of the `comp` rule's `f` premise relation through `comp` with that relation's prefix
in the key (`Ctx.fRel?`, `fSlot`), and the conversion of the root (`ConvRule`). The terms built
from the rule templates are instantiated plainly and never hash-consed (`instBeta`, `getTmpl`):
`Sym.shareCommon` of 4.34.1 conflates two `let` nodes that differ only in their type.
-/

public section

namespace NumLeanAD.DataSynth

universe u v w u'

theorem congrSlots₁ {α : Sort u} {β : Sort v} (f : α → β) {a a' : α} (h : a = a') : f a = f a' :=
  h ▸ rfl

theorem congrSlots₂ {α : Sort u} {β : Sort v} {γ : Sort w} (f : α → β → γ) {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') : f a b = f a' b' :=
  ha ▸ hb ▸ rfl

/-! `congrSlots₃ … congrSlots₈`: the congruence of a body with `n` slots, the universe parameters
in the order of the slots then the result's, the arguments `f`, the pairs `aᵢ aᵢ'`, the proofs
(`congrSlots`). -/

theorem congrSlots₃.{u₁, u₂, u₃, v₀} {α₁ : Sort u₁} {α₂ : Sort u₂} {α₃ : Sort u₃} {β : Sort v₀}
    (f : α₁ → α₂ → α₃ → β) {a₁ a₁' : α₁} {a₂ a₂' : α₂} {a₃ a₃' : α₃}
    (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') (h₃ : a₃ = a₃') : f a₁ a₂ a₃ = f a₁' a₂' a₃' :=
  h₁ ▸ h₂ ▸ h₃ ▸ rfl

theorem congrSlots₄.{u₁, u₂, u₃, u₄, v₀} {α₁ : Sort u₁} {α₂ : Sort u₂} {α₃ : Sort u₃} {α₄ : Sort u₄}
    {β : Sort v₀} (f : α₁ → α₂ → α₃ → α₄ → β) {a₁ a₁' : α₁} {a₂ a₂' : α₂} {a₃ a₃' : α₃} {a₄ a₄' : α₄}
    (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') (h₃ : a₃ = a₃') (h₄ : a₄ = a₄') :
    f a₁ a₂ a₃ a₄ = f a₁' a₂' a₃' a₄' :=
  h₁ ▸ h₂ ▸ h₃ ▸ h₄ ▸ rfl

theorem congrSlots₅.{u₁, u₂, u₃, u₄, u₅, v₀} {α₁ : Sort u₁} {α₂ : Sort u₂} {α₃ : Sort u₃}
    {α₄ : Sort u₄} {α₅ : Sort u₅} {β : Sort v₀} (f : α₁ → α₂ → α₃ → α₄ → α₅ → β)
    {a₁ a₁' : α₁} {a₂ a₂' : α₂} {a₃ a₃' : α₃} {a₄ a₄' : α₄} {a₅ a₅' : α₅}
    (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') (h₃ : a₃ = a₃') (h₄ : a₄ = a₄') (h₅ : a₅ = a₅') :
    f a₁ a₂ a₃ a₄ a₅ = f a₁' a₂' a₃' a₄' a₅' :=
  h₁ ▸ h₂ ▸ h₃ ▸ h₄ ▸ h₅ ▸ rfl

theorem congrSlots₆.{u₁, u₂, u₃, u₄, u₅, u₆, v₀} {α₁ : Sort u₁} {α₂ : Sort u₂} {α₃ : Sort u₃}
    {α₄ : Sort u₄} {α₅ : Sort u₅} {α₆ : Sort u₆} {β : Sort v₀}
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → β)
    {a₁ a₁' : α₁} {a₂ a₂' : α₂} {a₃ a₃' : α₃} {a₄ a₄' : α₄} {a₅ a₅' : α₅} {a₆ a₆' : α₆}
    (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') (h₃ : a₃ = a₃') (h₄ : a₄ = a₄') (h₅ : a₅ = a₅')
    (h₆ : a₆ = a₆') : f a₁ a₂ a₃ a₄ a₅ a₆ = f a₁' a₂' a₃' a₄' a₅' a₆' :=
  h₁ ▸ h₂ ▸ h₃ ▸ h₄ ▸ h₅ ▸ h₆ ▸ rfl

theorem congrSlots₇.{u₁, u₂, u₃, u₄, u₅, u₆, u₇, v₀} {α₁ : Sort u₁} {α₂ : Sort u₂} {α₃ : Sort u₃}
    {α₄ : Sort u₄} {α₅ : Sort u₅} {α₆ : Sort u₆} {α₇ : Sort u₇} {β : Sort v₀}
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → β)
    {a₁ a₁' : α₁} {a₂ a₂' : α₂} {a₃ a₃' : α₃} {a₄ a₄' : α₄} {a₅ a₅' : α₅} {a₆ a₆' : α₆}
    {a₇ a₇' : α₇} (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') (h₃ : a₃ = a₃') (h₄ : a₄ = a₄') (h₅ : a₅ = a₅')
    (h₆ : a₆ = a₆') (h₇ : a₇ = a₇') : f a₁ a₂ a₃ a₄ a₅ a₆ a₇ = f a₁' a₂' a₃' a₄' a₅' a₆' a₇' :=
  h₁ ▸ h₂ ▸ h₃ ▸ h₄ ▸ h₅ ▸ h₆ ▸ h₇ ▸ rfl

theorem congrSlots₈.{u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈, v₀} {α₁ : Sort u₁} {α₂ : Sort u₂}
    {α₃ : Sort u₃} {α₄ : Sort u₄} {α₅ : Sort u₅} {α₆ : Sort u₆} {α₇ : Sort u₇} {α₈ : Sort u₈}
    {β : Sort v₀} (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → β)
    {a₁ a₁' : α₁} {a₂ a₂' : α₂} {a₃ a₃' : α₃} {a₄ a₄' : α₄} {a₅ a₅' : α₅} {a₆ a₆' : α₆}
    {a₇ a₇' : α₇} {a₈ a₈' : α₈} (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') (h₃ : a₃ = a₃') (h₄ : a₄ = a₄')
    (h₅ : a₅ = a₅') (h₆ : a₆ = a₆') (h₇ : a₇ = a₇') (h₈ : a₈ = a₈') :
    f a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ = f a₁' a₂' a₃' a₄' a₅' a₆' a₇' a₈' :=
  h₁ ▸ h₂ ▸ h₃ ▸ h₄ ▸ h₅ ▸ h₆ ▸ h₇ ▸ h₈ ▸ rfl

/-- `a` behind a constant the kernel never unfolds, with the equation that recovers it: a
continuation of the reverse let chain is `F := (sealed v).1` with `dF : F = v := (sealed v).2`. A
let-bound `F := v` is unfolded by the kernel wherever `F c` is compared with a term that is not
structurally equal to it, and the value of a continuation is the rest of the chain. -/
opaque «sealed» {α : Sort u} (a : α) : { x : α // x = a } := ⟨a, rfl⟩

/-- `h : R F F'` along the pointwise equalities `F = f` and `F' = f'`. -/
theorem fwdTransport {α : Sort u} {β : Sort v} {γ : Sort w} {δ : Sort u'}
    (R : (α → β) → (α → δ → γ) → Prop)
    {F f : α → β} {F' f' : α → δ → γ} (h : R F F') (e : ∀ x, F x = f x)
    (e' : ∀ x dx, F' x dx = f' x dx) : R f f' := by
  cases funext e
  cases (funext fun x => funext (e' x) : F' = f')
  exact h

/-- The same for an output with one binder (reverse mode). -/
theorem revTransport {α : Sort u} {β : Sort v} {γ : Sort w} (R : (α → β) → (α → γ) → Prop)
    {F f : α → β} {F' f' : α → γ} (h : R F F') (e : ∀ x, F x = f x) (e' : ∀ x, F' x = f' x) :
    R f f' := by
  cases funext e
  cases funext e'
  exact h

end NumLeanAD.DataSynth

end

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

register_option data_synth.debugMatch : Bool := {
  defValue := false
  descr := "data_synth: log, for every subterm, each rule tried, the key it is matched against \
    and why it is rejected (to find out why no rule applies)" }

register_option data_synth.sorrySides : Bool := {
  defValue := false
  descr := "data_synth: close a side condition of a rule that no discharger proves (such as the \
    `x ≠ 0` of a division) with `sorry` instead of failing; exploration only, Lean reports the \
    `sorry`" }

structure Stats where
  isDefEqFallbacks : Nat := 0
  instSyntheses : Nat := 0
  nodes : Nat := 0
  /-- The instance templates built: one per rule and universe levels, independent of the input's
  size. -/
  templates : Nat := 0
  /-- Nanoseconds spent in the emitter (`Emit.lean`), and its visited template nodes. -/
  emitNanos : Nat := 0
  emitVisits : Nat := 0
  /-- The nodes whose output was the instantiation of a compiled emission (`emitNode`). -/
  emitCached : Nat := 0
  /-- The rewrites of the propositional tier that fired (a cached emission counts its own). -/
  rewrites : Nat := 0
  /-- The scopes entered: one per lambda the `pi` rule was applied to. -/
  scopes : Nat := 0
  deriving Inhabited, Repr

structure Result where
  «out» : Expr
  proof : Expr
  stats : Stats

/-- A relation prefix `pre = @R K _ X _ _ Y _ _` with what the engine reads off it once: the types
of `F : X → Y` and `F' : X → X → P` (forward) or `F' : X → P` (reverse), `eqY = @Eq Y`,
`eqP = @Eq P`, and the parts of a key entry (`mkSlotCore`) that do not depend on the argument. -/
structure Pre where
  (pre fT f'T Y P eqY eqP insts : Expr)
  (uY uP : Level)
  preT : Typed
  /-- The binders of the output before `P`: `2` forward, `1` reverse. -/
  arity : Nat := 2
  deriving Inhabited

/-- A node: `Fx = F x`, `e : F x = atom`, `F'xdx = F' x dx`, `e' : F' x dx = qv`; `slot` is the key
entry of `atom`. `p` is the output as a tuple of atoms (what `f'` returns and the emitter
registers), `qv` the output as the proof side names it: a variable bound in `B` to `nameOut p`
(`p` itself for the leaves), so that no term of the proof side contains a tuple that grows with
the node's depth. -/
structure Node where
  (atom p qv F F' h Fx e F'xdx e' slot : Expr)
  pre : Pre
  /-- The scope the node was created in (`Scope.id`): outside it, the node is never reused. -/
  scope : Nat := 0
  /-- Reverse mode: the kernel-only pullback `D` of `qv = (a, D)`, bound in `B`. -/
  D : Expr := default
  /-- The projection chain of the engine's variable the node is, from the variable outward, the
  projection functions of registered structures (`Struct.lean`): `#[]` for the variable itself,
  `#[Prod.snd, Prod.fst]` for `x.2.1`; `none` for any other node. A `simple` rule of the engine's relation on such a node applies at the
  component (`tryRule`, `restrictPieces`). -/
  chain : Option (Array Name) := none
  /-- A packed slot of a rule with a split: `τ`, `fP`, `fB` and the proof of the split
  (`splitSlot`; the storage and its instance depend on the rule's match). -/
  split? : Option (Expr × Expr × Expr × Expr) := none
  deriving Inhabited

/-- A rule at its universe levels: the theorem and the templates, maximally shared. -/
structure Tmpl where
  (thm pre fn «out» : Expr)

/-- How a rule is instantiated: as it is (a `fn` rule, a `simple` rule at `x`), a `simple` rule
through the `comp` rule, or a `simple` rule on the projection chain `chain` of `x` restricted to
that component (`restrictPieces`). -/
inductive InstMode where
  | direct
  | comp
  | restrict (chain : Array Name)
  /-- A `simple` rule over a tuple, at the disjoint projection chains `chains` of `x` (in the
  tuple's order) through the lens they form (`lensPieces`, `HasRevFDerivUpdate.restrictLens`). -/
  | lens (chains : Array (Array Name))
  deriving Inhabited

/-- The name of the instance templates of `r` under the mode (`State.instTmpls`, `State.insts`). -/
def InstMode.name (m : InstMode) (r : Rule) : Name :=
  match m with
  | .direct => r.thmName
  | .comp => r.thmName ++ `comp
  | .restrict chain =>
    chain.foldl (· ++ ·) (r.thmName ++ `restrict)
  | .lens chains =>
    chains.foldl (init := r.thmName ++ `lens) fun n ch =>
      (ch.foldl (· ++ ·) n).str "next"

/-- A rule (after a `simple` rule: the `comp` rule) at given universe levels, as templates over
the values of its pattern variables (`numVars` loose bvars, in the order of
`MatchUnifyResult.args`), built once by running the construction on placeholder variables and
abstracting them. `instPack` holds the pieces of the prefix of the conclusion (`Pre`);
`nodePack` holds the terms of one node over the values and the node's inputs: for every slot
its `F`, `F'`, `h`, `Fx`, `atom`, `e`, `F'xdx`, `qv`, `e'`, `p`, then the node's `F`, `F'`, `y`
and the congruence function `S` (the node's `p` is not an input: without slots, `e'` is
`@Eq.refl P`, applied to `p` by `applyInst`). One `instantiateRevS` per new type and one per node
replace the construction. -/
structure InstTmpl where
  /-- `pack pre fT f'T Y P eqY eqP β insts` over the variables. -/
  instPack : Expr
  /-- `pack F.value F'.value h.value Fx F'xdx e.value e'.value raw rawP` over the variables, the
  inputs and the engine's variables `xs` (`x`, `dx`), so that a template serves every domain
  variable. -/
  nodePack : Expr
  numSlots : Nat
  /-- The binders of each slot's premise (`Rule.slotBinders`). -/
  slotBinders : Array Nat := #[]
  /-- Whether a slot is a family (binders or packed): the node is then emitted without the
  compiled-emission cache. -/
  hasFam : Bool := false
  /-- The side conditions of the rule (and of the `simple` rule under `comp`), in order, over the
  variables, the slots' inputs and the proofs of the sides before: a node discharges them on its
  own inputs (`applyInst`, `dischargeSide`) and passes the proofs as inputs of `nodePack`. -/
  sides : Array Expr := #[]
  /-- The side conditions over the variables alone, each over the variables and the proofs of the
  ones before: the prefix mentions them (`LawfulROps R` inside the `NormedSpace R (R^[n])` of a
  codomain), so an instance discharges them (`instantiateInst`) and they count as variables. -/
  preSides : Array Expr := #[]
  (uY uP uβ : Level)

/-- A rule instance: the template at the values of the variables, and the prefix all nodes of
its codomain use. -/
structure RuleInst where
  /-- The key in `State.insts`. -/
  key : Name × Array Expr
  tmpl : InstTmpl
  vars : Array Expr
  pre : Pre

/-- A conversion `S K f f' → R K f (out f')` (`HasRevFDerivUpdate.toHasRevFDeriv`), read once: the
rule, the positions of `f`, `f'` and the premise `h`, and the premise's prefix over the arguments
(which the conclusion's shares). -/
structure ConvRule where
  rule : Rule
  (f f' h : Nat)
  pf : Expr

/-- The telescopes a declaration goes to (`outs` keeps the emitter's plain binders). -/
inductive Tele where | decls | eqA | eqB

/-- The kind of a scope parameter: a *function* parameter (a premise's binder `i`, over which
every declaration of the scope is a family), a *value* parameter (the packed domain `xa : X × A`
of a fold's body: the equations of `A` and `B` and the emitter's program are families over it,
the functions `F`, `F'`, `h` are not), or a *tangent* parameter (`dxa`, forward mode: `B` and
the program only). -/
inductive ParamKind where | fn | val | tan
  deriving BEq, Inhabited, Repr

/-- A scope: the binders the engine is under (`withScope`), as parameters `params` (fresh
variables declared in the context with the binders' names, types and kinds, the enclosing scopes'
first), of which the last `own` are this scope's. Every declaration created inside a scope is a
*family* over the parameters of its telescope (`newDecl`, `Scope.forTele`); the root scope has
none. -/
structure Scope where
  id : Nat := 0
  params : Array (Expr × Name × Expr × ParamKind) := #[]
  own : Nat := 0
  deriving Inhabited

/-- The parameters a declaration on `tele` is a family over, in order: the function parameters
for `decls`, the function and value parameters for `eqA`, all for `eqB`. -/
def Scope.forTele (sc : Scope) (tele : Tele) : Array (Expr × Name × Expr) :=
  (sc.params.filter fun (_, _, _, k) => match tele with
    | .decls => k == .fn
    | .eqA => k != .tan
    | .eqB => true).map fun (p, n, T, _) => (p, n, T)

/-- The scope's own parameters (the last `own`) for `tele`. -/
def Scope.ownFor (sc : Scope) (tele : Tele) : Array (Expr × Name × Expr) :=
  { sc with params := sc.params.extract (sc.params.size - sc.own) sc.params.size }.forTele tele

/-- The `pi` rule `fun x i => f x i` of a relation, read once: the rule, the positions of `f`,
`f'` and of the premise `hf : ∀ i, R K (fun x => f x i) (f' i)`, the premise's prefix `pf` and
the binder's domain `dom` (`Fin n`), both over the arguments as loose bvars. -/
structure PiRule where
  rule : Rule
  (f f' hf : Nat)
  (pf dom : Expr)
  /-- The rule's binder name (`i`), renamed to the source's in the output. -/
  iName : Name

/-- A slot of a rule instance: the prefix of its premise, the premise's binders (`Ts`: the `k`
domains over the template's placeholders, each under the previous ones; none for an ordinary
slot) and the types `Y`, `P` of the slot's atom and output with their levels: the prefix's for an
ordinary slot, `∀ is, Y` and `∀ is, P` for a binder slot, whose node is a family (`famNode`). -/
structure Slot where
  pre : Pre
  Ts : Array Expr := #[]
  /-- A packed slot (`Rule.slotPacked`, the fold rules): the premise is over the packed domain
  `X × A` of `pre`, the slot's atom is `A → ∀ is, A` (the argument `f x` of the body) and its
  output `∀ is, X × A → (X × A →) P`, the premise's output type under the binders. -/
  packed : Bool := false
  /-- A binders-first slot (`Rule.slotFirst`, the `dite` rules): the premise is `∀ is, S (f is)
  (f' is)`, so the template takes the family `F : ∀ is, X → Y` of the slot's node as `f`. -/
  bindersFirst : Bool := false
  (Y P : Expr)
  (uY uP : Level)
  deriving Inhabited

/-- A prover of side conditions in the engine's monad (`discharge`): a proof of the proposition,
or `none`. `Discharge.lean` has the default one and the adapters of a tactic. -/
abbrev Discharger := Expr → SymM (Option Expr)

structure Ctx where
  rel : RelDecl
  instArgs : Array Nat
  /-- The positions of the codomain's instance arguments in the prefix (`RelDecl.codInstArgs`). -/
  codInstArgs : Array Nat
  (goalPre X x : Expr)
  /-- The scope the engine is in: the root, or the binders of the lambdas it is under. -/
  scope : Scope := {}
  /-- The tangent binder of a forward output; `none` in reverse mode. -/
  dx : Option Expr
  /-- `#[x, dx]` or `#[x]`: what an output `F'` is applied to. -/
  xs : Array Expr
  /-- Reverse mode: the relation of the `comp` rule's `f` premise, whose `simple` rules apply
  through `comp`, with the conversion from the engine's relation into it (`fSlot`). -/
  fRel? : Option (Name × ConvRule)
  /-- The engine's variables are `varBase.k` with dense `k`: `closeTelescope` finds their
  positions by the serial. -/
  varBase : Name
  /-- Normalize the output on emit; `false` binds the raw output of each node as `let p := …`. -/
  normalize : Bool
  /-- The simp set of the emitter's propositional tier, if it is on. -/
  simp? : Option Sym.Simp.Theorems
  /-- The caller's discharger for side conditions (`discharge`; `defaultDischarger` of
  `Discharge.lean` for the tactic and the simproc forms); none: only instance synthesis, then
  the rule fails or `data_synth.sorrySides` closes the condition. -/
  discharge? : Option Discharger := none

/-- The `comp` rule `fun x => f (g x)` of the relation, read once: the rule, the premise of `f` and
of `g` as (function, output, proof) positions, and the prefixes of the two premises over the
arguments as loose bvars. -/
structure CompRule where
  rule : Rule
  (f g : Nat × Nat × Nat)
  /-- The relations of the two premises (`HasRevFDerivUpdate.comp_rule` has a `HasRevFDeriv` one). -/
  (fRel gRel : Name)
  (pf pg : Expr)

/-- The `let` rule `fun x => let y := g x; f y x` of a relation, read once: the rule, the positions
of `g f g' f' hg hf` and the prefixes of the two premises (`hg : S K g g'`,
`hf : S K (fun yx => f yx.1 yx.2) f'`) over the arguments as loose bvars. -/
structure LetRule where
  rule : Rule
  (g f g' f' hg hf : Nat)
  (pg pf : Expr)

/-- The `proj` rule of a relation (`HasRevFDerivUpdate.proj_rule`: `f = fun x => g (p₁ x)` with
`p₂`, `q` decomposing `X` into `X₁ × X₂`), read once: the rule, the positions of
`f g p₁ p₂ q g' hg hf hp₁` and of the type `X₂`, that of the hypothesis `hdec : Decomposition K p₁
p₂ q` if the rule has one, and the prefix of the premise `hg : S K g g'` over the arguments as
loose bvars. -/
structure ProjRule where
  rule : Rule
  (f g p₁ p₂ q g' hg hf hp₁ X₂ : Nat)
  hdec? : Option Nat
  pg : Expr

/-- A restriction lemma of a relation (`HasRevFDerivUpdate.restrict.Prod.fst`: `R K g g' →
R K (fun xy : X × Y => g xy.1) out`), read once: the rule, the positions of `K`, its instance, `g`,
`g'`, `hg`, and over the arguments as loose bvars the premise's prefix and the structure's type (its
parameters are read off the type of the chain's prefix). -/
structure RestrictRule where
  rule : Rule
  (K instK g g' hg : Nat)
  (pg dom : Expr)
  deriving Inhabited

/-- A compiled emission: `fun leaves => let b₁ := …; …; pack p (praw proof)?` with `nb` bindings
of `f'`, then `nt` twins, then the `Hₖ`; `rewrites` fired in it. -/
structure Compiled where
  (tele : Expr) (nb nt rewrites : Nat)

structure State where
  stats : Stats := {}
  /-- The next variable serial. -/
  nextVar : Nat := 2
  /-- The tuples that `emitOut` returned, by the pointer of their term, with their values: the
  next node's output body contains them, and the emitter must not walk or rebuild them. -/
  pairs : Std.HashMap ExprPtr Value := {}
  /-- The local context: the caller's, `x` and the atoms. -/
  lctx : LocalContext
  (decls outs eqA eqB : Array Binder := #[])
  /-- The nodes by the pointer of the open term and by the atom. -/
  memo : Std.HashMap ExprPtr Node := {}
  atoms : Std.HashMap FVarId Node := {}
  /-- The keys of the nodes in the order of their creation (`addNode`): a rule that fails after
  creating nodes drops their program (`outs`), so the rule loop forgets these nodes too
  (`forgetNodes`). -/
  created : Array (Option Expr × Expr) := #[]
  pres : Std.HashMap ExprPtr Pre := {}
  /-- The prefix of a codomain, by the domain and the codomain (reverse mode synthesizes under
  several domains in one run): the first one that occurs (the goal's, a rule's conclusion) or else
  the one with synthesized instances. -/
  types : Std.HashMap (ExprPtr × ExprPtr) Pre := {}
  /-- The synthesized instances by the pointer of their (shared) type. -/
  instCache : Std.HashMap ExprPtr Expr := {}
  /-- The proofs of the side conditions by their statement over the node's inputs
  (`dischargeSide`): a repeated condition skips `unfoldDecls` and the whole discharger (the
  `Sym.simp` cache of the default discharger covers its rewriting only, not the assumption
  lookup, a tactic fallback or the instance synthesis of a `Prop` class). -/
  sideCache : Std.HashMap Expr Expr := {}
  tmpls : Std.HashMap (Name × List Level) Tmpl := {}
  /-- The instance templates by theorem (`thm ++ comp` for a `simple` rule through `comp`), levels
  and the prefix of the domain they were built under (`Ctx.goalPre`: reverse mode synthesizes
  under several domains in one run; the forward engine has one). -/
  instTmpls : Std.HashMap (Name × List Level × ExprPtr) InstTmpl := {}
  comp? : Option CompRule := none
  letR? : Option LetRule := none
  proj? : Option ProjRule := none
  /-- The relation's restriction lemmas `restrict.<proj>` (`RestrictRule`) by projection, read once;
  `none` inside for a relation without the lemma (then a `simple` rule on a projection chain goes
  through `comp`). -/
  restricts : NameMap (Option RestrictRule) := {}
  /-- The rule instances by theorem and the values of its pattern variables (shared, so equal
  values are the same pointer), followed by the domain's prefix (`Ctx.goalPre`). -/
  insts : Std.HashMap (Name × Array Expr) RuleInst := {}
  /-- The emission of a rule instance's output body for the shape of its slots' outputs
  (`emitNode`). -/
  compiled : Std.HashMap ((Name × Array Expr) × Array Nat × Array Expr) Compiled := {}
  /-- The prefixes of the `fRel?` relation by the engine's prefix (reverse mode). -/
  fPres : Std.HashMap ExprPtr Pre := {}
  /-- `Pre.arity` by relation. -/
  arities : NameMap Nat := {}
  /-- The ids of the scopes on the stack: a memo or atom hit on a node of another scope is
  ignored (a node created under a binder is never reused outside it). -/
  activeScopes : Array Nat := #[0]
  nextScope : Nat := 1
  /-- The parameters of all scopes, and the heads of the families (`newFam` inside a scope). -/
  params : Std.HashSet FVarId := {}
  families : Std.HashSet FVarId := {}
  /-- Whether an open term mentions an atom or a family (`isConst` under a scope), by pointer. -/
  dependsX : Std.HashMap ExprPtr Bool := {}
  /-- The bindings created inside scopes as `B` names them (`renameB`): the binder's variable to
  its family applied to the parameters. -/
  renames : Std.HashMap FVarId Expr := {}
  piR? : Option PiRule := none
  /-- The `fn` and `simple` rules compiled from the hypotheses of the local context at the start of
  the run (`collectLocalRules`), by `head` (the function variable's `FVarId.name`, or the head
  constant of a hypothesis about a lambda), in the order of the context. -/
  localRules : NameMap (Array Rule) := {}
  /-- Why the visit that last threw failed, in one line (`noRule`, `tryRule`'s premise handler):
  read and cleared by the handler of the rule loop, which reports it per rule. -/
  failure : Option String := none
  /-- The lift's `hp₁` (`Rev.lean`, `clmProof`): the instances `TopologicalSpace T`,
  `AddCommMonoid T`, `Module K T` of a tuple type by the pointer of `T`, the proofs by the pointer
  of `p₁`, and the type-binder index of each universe parameter of a constant (`levelsOfTypes`). -/
  clmInsts : Std.HashMap ExprPtr (Expr × Expr × Expr) := {}
  clmProofs : Std.HashMap ExprPtr Expr := {}
  typeLevels : NameMap (Array Nat) := {}
  /-- The instances of the relation's domain block at a type, by its pointer (`blockInstsOf`), and
  for a product of types at given universe levels the instances as functions of the components and
  their instances (`prodTemplates`). -/
  blockInsts : Std.HashMap ExprPtr (Array Expr) := {}
  prodTmpls : Std.HashMap (Level × Level) (Array Expr) := {}

abbrev FwdM := ReaderT Ctx <| StateRefT State SymM

def inCtx (k : SymM α) : FwdM α := do withLCtx (← get).lctx (← getLocalInstances) k

def unsupported (e : Expr) : FwdM α :=
  inCtx <| throwError "data_synth: not supported yet{indentExpr e}"

/-- `s` on one line (runs of white space are one space). -/
def flatten (s : String) : String := Id.run do
  let mut r := ""
  let mut sp := false
  for c in s.toList do
    if c.isWhitespace then sp := true
    else
      if sp && !r.isEmpty then r := r.push ' '
      sp := false
      r := r.push c
  return r

/-- `e` printed in the engine's context on one line. -/
def ppFlat (e : Expr) : FwdM String := do
  return flatten (toString (← inCtx (Meta.ppExpr e)))

/-- No rule applies to `e`. `fails` has one line per rule that was tried (`<rule>: premise <h> on
<subterm>: <reason>` or `<rule>: the body does not match`); with none, the head has no rule (or,
a local function, no hypothesis). The one-line reason is kept for the enclosing premise. -/
def noRule (e : Expr) (fails : Array String := #[]) : FwdM α := do
  let c ← read
  let rel := c.rel.name
  let hd := e.getAppFn
  if !fails.isEmpty then
    modify fun s => { s with failure := some ("; ".intercalate fails.toList) }
    inCtx <| throwError "data_synth: no rule of {rel} applies to{indentExpr e}\n{
      "\n".intercalate (fails.map ("  " ++ ·)).toList}"
  else if hd.isFVar then
    let K := c.goalPre.getArg! 0
    let line ← ppFlat K
    let h ← ppFlat hd
    let other := match c.fRel? with
      | some (f, _) => s!" (or {f} {line} {h} _)"
      | none => ""
    let msg := s!"no hypothesis {rel} {line} {h} _{other} in the context"
    modify fun s => { s with failure := some msg }
    inCtx <| throwError "data_synth: {msg}, in{indentExpr e}"
  else
    let h ← ppFlat hd
    modify fun s => { s with failure := some s!"no rule for {h}" }
    inCtx <| throwError "data_synth: no rule for {hd} among the rules of {rel}, in{indentExpr e}"

/-- The name of a rule in a message: the theorem, or the user name of a local hypothesis. -/
def ruleName (r : Rule) : FwdM String := do
  if let .fvar h := r.thm then
    if let some d := (← get).lctx.find? h then return toString d.userName
  return toString r.thmName

/-- The binder names of the arguments of `r`'s theorem. -/
def argNames (r : Rule) : Array Name := Id.run do
  let mut t := r.type
  let mut ns := #[]
  for _ in [0:r.numArgs] do
    let .forallE n _ b _ := t | break
    ns := ns.push n
    t := b
  return ns

def newVar : FwdM Expr := do
  let k := (← get).nextVar
  modify fun s => { s with nextVar := k + 1 }
  mkFVarS ⟨.num (← read).varBase k⟩

def bind (x : Expr) (name : Name) (type : Expr) (value : Expr) (nondep := false) : Binder :=
  { fvarId := x.fvarId!, name, type, value? := some value, nondep }

/-! ## Families: the declarations of a scope -/

/-- `fun ps => e` (or `∀ ps, e`) over the parameters `ps` (each type under the previous ones):
`Expr.abstract`, the size of `e`. -/
def closeOver (ps : Array (Expr × Name × Expr)) (e : Expr) (lam := true) : Expr := Id.run do
  if ps.isEmpty then return e
  let xs := ps.map (·.1)
  let mut r := e.abstract xs
  for k in [0:ps.size] do
    let j := ps.size - 1 - k
    let (_, n, t) := ps[j]!
    let t := t.abstractRange j xs
    r := if lam then .lam n t r .default else .forallE n t r .default
  return r

/-- A fresh variable and, inside a scope, its application to the parameters of `tele` (shared;
the head goes to `families`): the first is declared, the second is what a node stores in its
field. -/
def newFam (tele : Tele) : FwdM (Expr × Expr) := do
  let f ← newVar
  let ps := (← read).scope.forTele tele
  if ps.isEmpty then return (f, f)
  modify fun s => { s with families := s.families.insert f.fvarId! }
  return (f, ← mkAppNS f (ps.map (·.1)))

/-- Pushes `name : type := value` for the head `f` of `newFam` onto `tele`, inside a scope as the
family `∀ ps, type := fun ps => value` over the telescope's parameters; outside, `bind`. -/
def pushFam (tele : Tele) (f : Expr) (name : Name) (type value : Expr) (nondep := false) :
    FwdM Unit := do
  let ps := (← read).scope.forTele tele
  let b := bind f name (closeOver ps type false) (closeOver ps value) nondep
  modify fun s => match tele with
    | .decls => { s with decls := s.decls.push b }
    | .eqA => { s with eqA := s.eqA.push b }
    | .eqB => { s with eqB := s.eqB.push b }

/-- A new declaration `name : type := value` on `tele` (`newFam`, `pushFam`); returns what the
node stores: the variable, or its application to the scope's parameters. -/
def newDecl (tele : Tele) (name : Name) (type value : Expr) (nondep := false) : FwdM Expr := do
  let (f, a) ← newFam tele
  pushFam tele f name type value nondep
  return a

/-- `funext` over the parameters `ps` (nested for several): the proof of `f = g` for
`f g : ∀ ps, β` (`β : Sort u`, under `ps`) from `h : ∀ ps, f ps = g ps`, or, with `leaf`, from
`h : f ps = g ps` a term over the variables `ps`. -/
partial def funextOver (ps : Array (Expr × Name × Expr)) (β : Expr) (u : Level) (f g h : Expr)
    (leaf := false) : FwdM Expr := do
  let some (p, n, T) := ps[0]? | return h
  let rest := ps.extract 1 ps.size
  let βr := closeOver rest β false
  let (uT, ur) := (← inCtx (Sym.getLevel T), ← inCtx (Sym.getLevel βr))
  let hp := if leaf then h else mkApp h p
  let h ← if rest.isEmpty then pure (closeOver #[(p, n, T)] hp) else do
    pure (closeOver #[(p, n, T)] (← funextOver rest β u (mkApp f p) (mkApp g p) hp leaf))
  return mkApp5 (mkConst ``funext [uT, ur]) T (.lam n T (βr.abstract #[p]) .default) f g h

/-- `@congrArg α β a₁ a₂ f h`, `@Eq.trans α a b c h₁ h₂`, `@Eq.refl α a` and `@Eq α a b` (kernel-only
terms). -/
def congrAt (u v : Level) (α β a₁ a₂ f h : Expr) : Expr :=
  mkApp6 (mkConst ``congrArg [u, v]) α β a₁ a₂ f h

def transAt (u : Level) (α a b c h₁ h₂ : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [u]) α a b c h₁ h₂

def reflAt (u : Level) (α a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [u]) α a

def eqAt (u : Level) (α a b : Expr) : Expr := mkApp3 (mkConst ``Eq [u]) α a b

/-- `e` with the renamed binders (`renames`) replaced by their families applied: the variables of
`e` are collected once and only the renamed ones are replaced. -/
def rename (e : Expr) : FwdM Expr := do
  unless e.hasFVar do return e
  let rn := (← get).renames
  let fvs := (collectFVars {} e).fvarIds.filter (rn.contains ·)
  if fvs.isEmpty then return e
  return e.replaceFVars (fvs.map .fvar) (fvs.map (rn[·]?.getD default))

/-- The bindings `bs` for `B` of a node created inside a scope (the emitter's bindings, the twins
and `Hₖ`, `qv`: they mention the scope's parameters) as families with fresh variables, each over
the earlier ones renamed, and the terms `es` over them (the node's `qv` and `e'`); the data copy
of the bindings (`outs`) keeps the plain binders. Outside a scope, unchanged. -/
def renameB (bs : Array Binder) (es : Array Expr) : FwdM (Array Binder × Array Expr) := do
  let ps := (← read).scope.forTele .eqB
  if ps.isEmpty then return (bs, es)
  let mut fams := #[]
  for b in bs do
    let (f, a) ← newFam .eqB
    let b' := { b with
      fvarId := f.fvarId!, type := closeOver ps (← rename b.type) false
      value? := ← b.value?.mapM fun v => return closeOver ps (← rename v) }
    modify fun s => { s with renames := s.renames.insert b.fvarId a }
    fams := fams.push b'
  return (fams, ← es.mapM rename)

/-- The node's output `p` for the raw output body `v : P` (closed, in the engine's context): with
normalization, `v` goes through the smart constructor as the value `let name : P := v` under an
emitter state on the engine's variable supply, with the tier on if `simp?` is set (under the
engine's context, which keeps the emitter's declarations), and the result is its materialized
term (a pair of atoms) with the binders it emitted and its equalities; without, `let p := v`.
The emitter's time, visits and rewrites go to `Stats`. -/
def emitOut (P v : Expr) (name : Name := `y) : FwdM (Expr × Array Binder × Option NodeEqs) := do
  let c ← read
  unless c.normalize do
    let p ← newVar
    return (p, #[bind p `p P v], none)
  let s ← get
  -- moved out of the state, so that the insertions below do not copy the map
  let pairs ← modifyGet fun s => (s.pairs, { s with pairs := {} })
  let t0 ← IO.monoNanosNow
  let (r, es) ← (show EmitM (Expr × Array Binder × Option NodeEqs) from do
      let (val, r, bs, eqs?) ← emitWithProof name P v
      if let .ctor mk fs none := val then
        modify fun s => { s with pairs := s.pairs.insert ⟨r⟩ (.ctor mk fs (some r)) }
      return (r, bs, eqs?)).run {
        varBase := c.varBase, nextVar := s.nextVar, pairs, simp? := c.simp?
        lctx? := c.simp?.map fun _ => s.lctx }
  let t1 ← IO.monoNanosNow
  modify fun s => { s with
    nextVar := es.nextVar, pairs := es.pairs, lctx := es.lctx?.getD s.lctx
    stats.emitNanos := s.stats.emitNanos + (t1 - t0)
    stats.emitVisits := s.stats.emitVisits + es.visits
    stats.rewrites := s.stats.rewrites + es.rewrites }
  return r

/-- The leaves of a tuple of atoms (a leaf is an atom, a node a constructor of a registered
structure, at most 32 nodes): the distinct variables in `fvs` in order of first occurrence, the shape
in preorder (`1` a node, `2` another atom, which is in `others`, as a node's constructor other than
`Prod.mk` is, `3 + k` the variable `fvs[k]`). -/
partial def tupleLeaves (st : StructTable) (p : Expr) (acc : Array Expr × Array Nat × Array Expr) :
    Option (Array Expr × Array Nat × Array Expr) :=
  let (fvs, shape, others) := acc
  if 32 < shape.size then none
  else if p.isFVar then
    match fvs.findIdx? (· == p) with
    | some k => some (fvs, shape.push (3 + k), others)
    | none => some (fvs.push p, shape.push (3 + fvs.size), others)
  else if isAtom p then some (fvs, shape.push 2, others.push p)
  else if let some info := st.ctorApp? p then
    let others := if info.name == ``Prod then others
      else others.push (p.getBoundedAppFn info.numFields)
    (p.getAppArgs.extract info.numParams).foldl (init := some (fvs, shape.push 1, others))
      fun acc f => acc.bind (tupleLeaves st f)
  else none

/-- Whether `p` is a tuple of atoms. -/
partial def isAtomTuple (st : StructTable) (p : Expr) : Bool :=
  isAtom p || match st.ctorApp? p with
    | some info => (p.getAppArgs.extract info.numParams).all (isAtomTuple st)
    | none => false

/-- The value of a tuple of atoms; the top value knows its term. -/
partial def tupleValue (st : StructTable) (p : Expr) (top := true) : Value :=
  match st.ctorApp? p with
  | some info =>
    .ctor (p.getBoundedAppFn info.numFields)
      ((p.getAppArgs.extract info.numParams).map (tupleValue st · false))
      (if top then some p else none)
  | none => .atom p

/-- The output of a node of the rule instance `i` with the slots `ns`, for the raw body `v : P`
(see `emitOut`). The emission of a body depends only on the instance and on the shape of the
slots' outputs (each a tuple of atoms; a numeral leaf is part of the shape, so the rewrites it
causes are too), and its package is the same for any variables: the first node of a shape is
emitted and its package abstracted over the distinct variables of the slots' outputs
(`closeTelescope`); a later one instantiates that telescope (native `instantiateRev`) with its
variables, one fresh variable per binder. Any other node is emitted. -/
def emitNode (i : RuleInst) (ns : Array Node) (P v : Expr) :
    FwdM (Expr × Array Binder × Option NodeEqs) := do
  unless (← read).normalize do return ← emitOut P v
  let st ← getStructTable
  -- a binder slot's output is the closure of its scope's program, not a shape: emitted
  if i.tmpl.hasFam then return ← emitOut P v `s
  let some (fvs, shape, others) :=
      ns.foldl (init := some (#[], #[], #[])) fun acc n => acc.bind (tupleLeaves st n.p)
    | emitOut P v
  let key := (i.key, shape, others)
  if let some c := (← get).compiled[key]? then
    let t0 ← IO.monoNanosNow
    let mut e := c.tele
    for _ in [0:fvs.size] do e := e.bindingBody!
    let mut vals := fvs
    let mut all : Array Binder := #[]
    while true do
      let .letE n t val b nd := e | break
      let x ← newVar
      let type := t.instantiateRev vals
      let value? := some (val.instantiateRev vals)
      all := all.push { fvarId := x.fvarId!, name := n, type, value?, nondep := nd }
      vals := vals.push x
      e := b
    let args := (e.instantiateRev vals).getAppArgs
    let p := args[0]!
    let eqs? : Option NodeEqs := if args.size == 3 then some {
        twins := all.extract c.nb (c.nb + c.nt), eqs := all.extract (c.nb + c.nt)
        praw := args[1]!, proof := args[2]! } else none
    let bs := all.extract 0 c.nb
    let t1 ← IO.monoNanosNow
    -- the emitter's contract: its atoms are declared while the tier is on
    let declare := (← read).simp?.isSome
    modify fun s => { s with
      pairs := if (st.ctorApp? p).isSome then s.pairs.insert ⟨p⟩ (tupleValue st p) else s.pairs
      lctx := if declare then bs.foldl (fun l b => l.mkLocalDecl b.fvarId b.name b.type) s.lctx
        else s.lctx
      stats.emitNanos := s.stats.emitNanos + (t1 - t0)
      stats.emitCached := s.stats.emitCached + 1
      stats.rewrites := s.stats.rewrites + c.rewrites }
    return (p, bs, eqs?)
  let rewrites := (← get).stats.rewrites
  let (p, bs, eqs?) ← emitOut P v
  if isAtomTuple st p then
    let lams := fvs.map fun f =>
      ({ fvarId := f.fvarId!, name := Name.mkSimple "_", type := mkSort Level.zero } : Binder)
    let (es, pack) := match eqs? with
      | some e => (e.twins ++ e.eqs, #[p, e.praw, e.proof])
      | none => (#[], #[p])
    let tele ← closeTelescope (lams ++ bs ++ es) (mkAppN (.sort .zero) pack)
    let c : Compiled := {
      tele, nb := bs.size, nt := eqs?.elim 0 (·.twins.size)
      rewrites := (← get).stats.rewrites - rewrites }
    modify fun s => { s with compiled := s.compiled.insert key c }
  return (p, bs, eqs?)

/-- `p` as the proof side names it: a slot's output tuple and its sub-tuples to depth 2 (what a
rule's output projects: `y`, `dy` and their components) replaced, by pointer, by the slot's `qv`
and its projections; the rest is the rule's own tuple, so the term has the size of the rule's
output. -/
partial def nameOut (st : StructTable) (p : Expr) (ns : Array Node) : Expr :=
  let rec names (t q : Expr) (d : Nat) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
    match st.ctorApp? t with
    | some info =>
      if d == 0 then acc else
      (t.getAppArgs.extract info.numParams).zipIdx.foldl (init := acc.push (t, q))
        fun acc (f, j) => names f (.proj info.name j q) (d - 1) acc
    | none => acc
  let nm := ns.foldl (init := #[]) fun acc n => if n.qv.isFVar then names n.p n.qv 3 acc else acc
  let rec go (t : Expr) : Expr :=
    if let some (_, q) := nm.find? fun (s, _) => (⟨s⟩ : ExprPtr) == ⟨t⟩ then q
    else match st.ctorApp? t with
      | some info =>
        mkAppN (t.getBoundedAppFn info.numFields)
          ((t.getAppArgs.extract info.numParams).map go)
      | none => t
  go p

/-- `e' : F' x dx = rhs` from `base : F' x dx = mid`: `base` itself, or through the emission's
`s : praw = p` by `Eq.trans` (the kernel identifies `mid` with `praw` by zeta of the twins and
`p` with `rhs` by zeta of `qv`). -/
def eqOut (pre : Pre) (F'xdx mid rhs base : Expr) : Option NodeEqs → Expr
  | none => base
  | some eqs => mkApp6 (mkConst ``Eq.trans [pre.uP]) pre.P F'xdx mid rhs base eqs.proof

/-- `e` (a template over its arguments as loose bvars) at `args`, the applied lambdas
beta-reduced, by the plain instantiation. The terms built from the templates (the declarations'
values, the raw output bodies) are kernel-only or the emitter's input and are not hash-consed:
`Sym.shareCommon` (4.34.1) conflates two `let` nodes that differ only in their type, and the
reverse rules' pullbacks `fun dy dx => …; let dx : X := dg dy dx; let dx : X := df dy dx; dx`
have purely local values and bodies, so an instantiated copy was merged with the template's node
and kept its loose bound variable as the type. -/
def instBeta (e : Expr) (args : Array Expr) : Expr := e.instantiateBetaRevRange 0 args.size args

/-- The body of a rule's output `fun x (dx) => body` under its `n` binders. -/
def outBody (o : Expr) (n : Nat) : Expr := Id.run do
  let mut e := o
  for _ in [0:n] do e := e.bindingBody!
  return e

/-- A rule output body `let …; (a, b)`: its `Prod.mk` head, `a` and `b`, the lets instantiated. -/
partial def zetaPair (e : Expr) : Option (Expr × Expr × Expr) :=
  match e with
  | .letE _ _ v b _ => zetaPair (b.instantiate1 v)
  | .mdata _ e => zetaPair e
  | e => if e.isAppOfArity ``Prod.mk 4 then some (e.appFn!.appFn!, e.getArg! 2, e.getArg! 3)
    else none

/-- The output of a reverse node for the raw body `v : P = Y × PbT` (as `emitOut`): the primal
`a : Y` through the smart constructor with its equalities, the pullback a closure that is never
materialized here. Returns `p := (a, d)` with `d` a fresh placeholder variable, under whose pointer
the pair's value is registered (the next node's output body contains `p` and finds the closure,
replayed where it is applied), `a`, the bindings and the equalities about `a`. -/
def emitOutRev (pre : Pre) (v : Expr) : FwdM (Expr × Expr × Array Binder × Option NodeEqs) := do
  let c ← read
  let s ← get
  let pairs ← modifyGet fun s => (s.pairs, { s with pairs := {} })
  let t0 ← IO.monoNanosNow
  let ((val, a, bs, eqs?), es) ← (emitPairWithProof `y pre.P pre.Y v).run {
    varBase := c.varBase, nextVar := s.nextVar, pairs, simp? := c.simp?
    lctx? := c.simp?.map fun _ => s.lctx }
  let t1 ← IO.monoNanosNow
  modify fun s => { s with
    nextVar := es.nextVar, pairs := es.pairs, lctx := es.lctx?.getD s.lctx
    stats.emitNanos := s.stats.emitNanos + (t1 - t0)
    stats.emitVisits := s.stats.emitVisits + es.visits
    stats.rewrites := s.stats.rewrites + es.rewrites }
  let .ctor mk #[av, b] _ := val | unsupported v
  -- the primal's value knows its term, so the next node's `nameOut` finds it by pointer
  let av := match av with | .ctor m fs none => .ctor m fs (some a) | av => av
  let p := mkApp2 mk a (← newVar)
  modify fun s => { s with pairs := s.pairs.insert ⟨p⟩ (.ctor mk #[av, b] none) }
  return (p, a, bs, eqs?)

/-- The reverse output side of a node with the raw output `raw : P` over the slots' `qv`, whose
primal `a` was emitted with the bindings `bs` and the equalities `eqs?`: binds in `B` the
kernel-only `D := raw.2` (the pullback over the slots' `qv`, the lets of `raw` inlined; `Dv?`
gives the value explicitly, the let telescope's levels state it in the form the kernel's reducts
have) and `qv := (nameOut a ns, D)`. Returns `qv`, `D`, the pair's head and the bindings for `B`
(`bs`, the twins and the `H`s, `D`, `qv`). -/
def bindOut (pre : Pre) (raw a : Expr) (ns : Array Node) (bs : Array Binder)
    (eqs? : Option NodeEqs) (Dv? : Option Expr := none) :
    FwdM (Expr × Expr × Expr × Array Binder) := do
  let some (mk, _, Dv) := zetaPair raw | unsupported raw
  let (q, D) := (← newVar, ← newVar)
  let dD := bind D `D (pre.P.getArg! 1) (Dv?.getD Dv)
  let dq := bind q `q pre.P (mkApp2 mk (nameOut (← getStructTable) a ns) D)
  return (q, D, mk, bs ++ (eqs?.elim #[] fun e => e.twins ++ e.eqs) ++ #[dD, dq])

/-- `bindOut` with the proof `e' : F' x = qv`: `eB` itself, or through the primal's rewrite proof
`s : praw = a` as `Eq.trans eB (congrArg (·, D) s)` (the kernel identifies `G qv₁ …` with
`(praw, D)` by zeta of the twins and `D`). Returns `qv`, `D`, the bindings for `B` and the
proof. -/
def outputRev (pre : Pre) (F'x raw a eB : Expr) (ns : Array Node) (bs : Array Binder)
    (eqs? : Option NodeEqs) (Dv? : Option Expr := none) :
    FwdM (Expr × Expr × Array Binder × Expr) := do
  let (q, D, mk, bsB) ← bindOut pre raw a ns bs eqs? Dv?
  let e'v := match eqs? with
    | none => eB
    | some e =>
      let cong := mkApp6 (mkConst ``congrArg [pre.uY, pre.uP]) pre.Y pre.P e.praw a
        (.lam `z pre.Y (mkApp2 mk (.bvar 0) D) .default) e.proof
      mkApp6 (mkConst ``Eq.trans [pre.uP]) pre.P F'x (mkApp2 mk e.praw D) q eB cong
  return (q, D, bsB, e'v)

/-- The only place the engine synthesizes instances; `preOf` calls it once per type and class
(the tier's rewrites synthesize their lemmas' instances through `Meta`'s cache as well: all are
counted by `Stats.instSyntheses` at the end of the run). -/
def synthInst (type : Expr) : FwdM Expr := do
  if let some i := (← get).instCache[(⟨type⟩ : ExprPtr)]? then return i
  let some i ← Sym.synthInstance? type
    | throwError "data_synth: failed to synthesize{indentExpr type}"
  let i ← shareCommon i
  modify fun s => { s with instCache := s.instCache.insert ⟨type⟩ i }
  return i

/-- The number of queries in `Meta`'s instance cache (both of its tiers). -/
def instCacheSize : MetaM Nat := do
  let c := (← getThe Meta.State).cache.synthInstance
  return c.raw.foldl (fun n _ _ => n + 1) 0 + c.shared.foldl (fun n _ _ => n + 1) 0

/-- A hypothesis of the rule `rule` that is neither a premise nor an instance: proved by the
caller's discharger (a `Discharger`, run in the engine's context and `SymM`) if it gives a proof,
else, for a class (a `Prop` class such as `CompleteSpace X` or NumLean's `LawfulROps R`), by
instance synthesis in the engine's context. Otherwise the rule fails, naming the condition (the
rule loop records it and tries the next rule), unless `data_synth.sorrySides` is set: then the condition is closed with `sorryAx`
(what `mkSorry` gives for a proposition) and the declaration uses `sorry`. `type` is closed over
the engine's context (`dischargeSide` unfolds the engine's functions out of it first). -/
def discharge (type : Expr) (rule : Name) : FwdM Expr := do
  if let some d := (← read).discharge? then
    -- a discharger that throws has not proved it
    if let some p ← inCtx (try d type catch _ => pure none) then
      return ← shareCommon (← instantiateMVars p)
  if (← inCtx (Meta.isClass? type)).isSome then
    if let some p ← inCtx (try Meta.synthInstance? type catch _ => pure none) then
      return ← shareCommon (← instantiateMVars p)
  if (← getOptions).getBool `data_synth.sorrySides then
    return ← mkAppS₂ (← mkConstS ``sorryAx [.zero]) type (← mkConstS ``Bool.false)
  let msg := s!"the side condition {← ppFlat type} was not discharged (prove it with \
    `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)"
  modify fun s => { s with failure := some msg }
  inCtx <| throwError "data_synth: {rule}: the side condition{indentExpr type}\nwas not \
    discharged: prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with \
    `sorry`"

/-- All redexes of `e` reduced. -/
partial def betaAll (e : Expr) : Expr :=
  e.replace fun e => if e.isHeadBetaTarget then some (betaAll e.headBeta) else none

/-- `e` with the engine's declared functions (the `F` of the nodes, let-bound heads of `decls`)
replaced by their values, recursively, and the redexes reduced: a side condition stated over the
slots' functions (`∀ x, g x ≠ 0`) becomes a statement over the source (`∀ x, 2 ≠ 0`), a closed
goal over the engine's variable, the scope's parameters and the caller's context, which a
discharger can read; the kernel identifies the two forms by zeta and beta. -/
partial def unfoldWith (vals : Std.HashMap FVarId Expr) (e : Expr) : Expr :=
  betaAll (e.replace fun e => match e with
    | .fvar f => (vals[f]?).map (unfoldWith vals)
    | _ => none)

/-- `unfoldWith` the values of the let-bound declarations (`decls`). -/
def unfoldDecls (e : Expr) : FwdM Expr := do
  unless e.hasFVar do return e
  let vals : Std.HashMap FVarId Expr := (← get).decls.foldl (init := {}) fun m b =>
    match b.value?, b.sealed with
    | some v, false => m.insert b.fvarId v
    | _, _ => m
  return unfoldWith vals e

/-- The side condition `type` of a node of `rule` (over the node's inputs) discharged: `unfoldDecls`
puts the source in place of the slots' functions, and the proof is cached by the statement
(`State.sideCache`: a `Prop` class of the domain, `CompleteSpace X`, is synthesized once). -/
def dischargeSide (type : Expr) (rule : Name) : FwdM Expr := do
  if let some p := (← get).sideCache[type]? then return p
  let p ← discharge (← unfoldDecls type) rule
  modify fun s => { s with sideCache := s.sideCache.insert type p }
  return p

/-- The domains of the first `n` binders of `type`, each under the binders before it. -/
def binderTypes (type : Expr) (n : Nat) : Array Expr := Id.run do
  let mut ty := type
  let mut ts := #[]
  for _ in [0:n] do
    let .forallE _ d b _ := ty | break
    ts := ts.push d
    ty := b
  return ts

/-- `Pre.arity` of the relation `rel`, from its signature: the leading binders of the output's
type whose domain is the function's. -/
def relArity (rel : RelDecl) : FwdM Nat := do
  if let some a := (← get).arities.find? rel.name then return a
  let tys := binderTypes (← getConstInfo rel.name).type rel.nargs
  let .forallE _ (.bvar bX) (.bvar bY) _ := tys[rel.fnArg]! | unsupported (mkConst rel.name)
  let (iX, iY) := (rel.fnArg - 1 - bX, rel.fnArg - bY)
  let mut t := tys[rel.outArg]!
  let mut a := 0
  -- the leading binders whose type is a type of the domain block (`X`, or the batch `XI` of
  -- vectorized forward mode)
  repeat
    let .forallE _ (.bvar k) b _ := t | break
    let p := rel.outArg + a - 1 - k
    unless iX ≤ p && p < iY do break
    t := b
    a := a + 1
  modify fun s => { s with arities := s.arities.insert rel.name a }
  return a

/-- The prefix `pre` read once (under the engine's context: the prefix of a template is over
placeholder variables). -/
def getPre (pre : Expr) : FwdM Pre := do
  if let some r := (← get).pres[(⟨pre⟩ : ExprPtr)]? then return r
  let some d ← (pre.getAppFn.constName?.map getRelDecl?).getD (pure none) | unsupported pre
  let arity ← relArity d
  let β ← inCtx (Sym.inferType pre)
  let .forallE _ fT (.forallE _ f'T _ _) _ := β | unsupported pre
  let .forallE _ _ Y _ := fT | unsupported pre
  let mut P := f'T
  for _ in [0:arity] do
    let .forallE _ _ b _ := P | unsupported pre
    P := b
  if f'T.hasLooseBVars || Y.hasLooseBVars || P.hasLooseBVars then unsupported pre
  let (uY, uP) := (← inCtx (Sym.getLevel Y), ← inCtx (Sym.getLevel P))
  -- `Sym.inferType`, not `Typed.infer`: `Meta`'s cache would return copies of deep types
  let insts ← (← d.instArgs).mapM fun i => do
    let e := pre.getArg! i
    let ty ← inCtx (Sym.inferType e)
    return { e, ty, lvl := ← inCtx (Sym.getLevel ty) : Typed }
  let r : Pre := {
    pre, fT, f'T, Y, uY, P, uP
    eqY := ← mkAppS (← mkConstS ``Eq [uY]) Y, eqP := ← mkAppS (← mkConstS ``Eq [uP]) P
    preT := { e := pre, ty := β, lvl := ← inCtx (Sym.getLevel β) }, insts := ← share (mkInsts insts)
    arity }
  modify fun s => { s with pres := s.pres.insert ⟨pre⟩ r }
  return r

/-- The slot of the premise prefix `pre` under the binder domains `Ts` (`packed`: `Slot.packed`). -/
def Slot.ofPre (pre : Pre) (Ts : Array Expr := #[]) (packed := false) (bindersFirst := false) :
    FwdM Slot := do
  if Ts.isEmpty && !packed then
    return { pre, Y := pre.Y, P := pre.P, uY := pre.uY, uP := pre.uP }
  let fa (e : Expr) := Ts.foldr (init := e) fun T b => .forallE `i T b .default
  -- the second component of the packed domain `X × A`: the codomain for a fold, not for a `let`
  let (Y, P) := if packed then
      (.forallE `acc (pre.fT.bindingDomain!.getArg! 1) (fa pre.Y) .default, fa pre.f'T)
    else (fa pre.Y, fa pre.P)
  return { pre, Ts, packed, bindersFirst, Y, P, uY := ← inCtx (Sym.getLevel Y),
           uP := ← inCtx (Sym.getLevel P) }

/-- The prefix that all nodes with the codomain of `p` use: the first one that occurs. A rule that
states other instances for this type (`K` as a normed space over itself) then proves `h` up to
the kernel's instance def-eq, and every later use of the node is syntactic; the instances of a
nested product stay those of the goal, which the kernel has checked with the statement. -/
def canon (p : Pre) : FwdM Pre := do
  let key : ExprPtr × ExprPtr := (⟨p.fT.bindingDomain!⟩, ⟨p.Y⟩)
  if let some q := (← get).types[key]? then return q
  modify fun s => { s with types := s.types.insert key p }
  return p

/-- The prefix `@R K _ X _ _ Y _ _` of the engine's relation with the codomain `Y` and, if `X?` is
given, the domain `X`: the arguments before the domain (before the codomain without `X?`) are the
goal's, the types' instances are synthesized (at most one synthesis per type and class,
`synthInst`), the universe parameters are set from the types. Shared. -/
def mkPre (X? : Option Expr) (Y : Expr) : FwdM Expr := do
  let c ← read
  let sig ← getConstInfo c.rel.name
  -- the positions of the domain and the codomain of `f : X → Y` in the signature
  let tys := binderTypes sig.type c.rel.nargs
  let .forallE _ (.bvar bX) (.bvar bY) _ := tys[c.rel.fnArg]! | unsupported Y
  let (iX, iY) := (c.rel.fnArg - 1 - bX, c.rel.fnArg - bY)
  let .const _ ls := c.goalPre.getAppFn | unsupported Y
  -- the universe parameter of the type at position `i` and its value for `T`
  let levelOf (i : Nat) (T : Expr) : FwdM (Name × Level) := do
    let .sort u := tys[i]! | unsupported Y
    let .param nm := u.getLevelOffset | unsupported Y
    let mut v ← Sym.getLevel T
    for _ in [0:u.getOffset] do
      let some v' := v.dec | unsupported Y
      v := v'
    return (nm, v)
  let (nY, vY) ← levelOf iY Y
  let mut ls := ls.set (sig.levelParams.idxOf nY) vY
  if let some X := X? then
    let (nX, vX) ← levelOf iX X
    ls := ls.set (sig.levelParams.idxOf nX) vX
  let mut ty := sig.type.instantiateLevelParams sig.levelParams ls
  let mut args := #[]
  -- a type of the block other than `X`, `Y` (the batch `YI` of vectorized forward mode) and the
  -- instances that mention it are metavariables until an instance with it as an `outParam`
  -- (`VecTangent K I Y YI`) is synthesized
  let mut pending := false
  let block (d : Expr) : FwdM (Expr × Bool) := do
    if d.isSort then return (← inCtx (mkFreshExprMVar d), true)
    if d.hasExprMVar then
      if let some i ← inCtx (liftM (m := MetaM) (try some <$> Meta.synthInstance d catch _ => pure none)) then
        return (i, false)
      return (← inCtx (mkFreshExprMVar d), true)
    return (← synthInst (← shareCommon d), false)
  for j in [0:c.rel.nargs - 2] do
    let .forallE _ d b _ := ty | unsupported Y
    let (a, mv) ← if j == iY then pure (Y, false)
      else match X? with
        | some X =>
          if j < iX then pure (c.goalPre.getArg! j, false) else if j == iX then pure (X, false)
          else block d
        | none => if j < iY then pure (c.goalPre.getArg! j, false) else block d
    pending := pending || mv
    args := args.push a
    ty := b.instantiate1 a
  if pending then
    args ← inCtx do
      -- from the last: the instance with the batch as an `outParam` assigns the batch type and
      -- the instances before it
      for a in args.reverse do
        let a ← instantiateMVars a
        if let .mvar m := a then
          unless ← m.isAssigned do
            let t ← instantiateMVars (← m.getType)
            unless t.isSort do m.assign (← Meta.synthInstance t)
      args.mapM instantiateMVars
    if args.any (·.hasExprMVar) then unsupported Y
  shareCommon (mkAppN (.const c.rel.name ls) args)

/-- The prefix `@R K _ X _ _ Y _ _` for the codomain `Y` of a constant. If none has occurred, the
arguments before `Y` are the goal's and the ones after it are instances and are synthesized: at
most one synthesis per type and class. -/
def preOf (Y : Expr) : FwdM Pre := do
  let c ← read
  if let some p := (← get).types[((⟨c.X⟩ : ExprPtr), (⟨Y⟩ : ExprPtr))]? then return p
  canon (← getPre (← mkPre none Y))

/-- The instances of the domain block of the engine's relation at the type `T` (for
`HasRevFDerivUpdate`: `NormedAddCommGroup T`, `NormedSpace K T`, `Inner K T`, `AdjointSpace K T`), in the
signature's order: `inst k d` gives the `k`-th from its goal `d`, the binder's type at the
arguments before it (shared), which is the goal `mkPre` and a lemma's binder ask `synthInst` for. -/
def domainInsts (T : Expr) (inst : Nat → Expr → FwdM Expr) : FwdM (Array Expr) := do
  let c ← read
  let sig ← getConstInfo c.rel.name
  let tys := binderTypes sig.type c.rel.nargs
  let .forallE _ (.bvar bX) (.bvar bY) _ := tys[c.rel.fnArg]! | unsupported T
  let (iX, iY) := (c.rel.fnArg - 1 - bX, c.rel.fnArg - bY)
  let .const _ ls := c.goalPre.getAppFn | unsupported T
  let .sort u := tys[iX]! | unsupported T
  let .param nm := u.getLevelOffset | unsupported T
  let mut v ← inCtx (Sym.getLevel T)
  for _ in [0:u.getOffset] do
    let some v' := v.dec | unsupported T
    v := v'
  let ls := ls.set (sig.levelParams.idxOf nm) v
  let mut ty := sig.type.instantiateLevelParams sig.levelParams ls
  let mut res := #[]
  for j in [0:iY] do
    let .forallE _ d b _ := ty | unsupported T
    let a ← if j < iX then pure (c.goalPre.getArg! j) else if j == iX then pure T else do
      let a ← inst res.size (← shareCommon d)
      res := res.push a
      pure a
    ty := b.instantiate1 a
  return res

/-- The instances of the domain block at a product `A × B` with `A`, `B` at the levels `u`, `v`,
as functions of `A`, `B` and their block instances (loose bound variables, `instantiateRev`): what
instance resolution finds for the product of two type variables with those instances as
hypotheses, found once per run. They are the terms the statements of the lemmas about a pair
have (`Decomposition`, `Reassoc`), so a lemma applied at the engine's instances has the engine's
instance of its product, syntactically. -/
def prodTemplates (u v : Level) : FwdM (Array Expr) := do
  if let some t := (← get).prodTmpls[(u, v)]? then return t
  let lctx₀ := (← get).lctx
  -- a type variable with its block instances as hypotheses, local instances of the search
  let hyps (n : Name) (lvl : Level) : FwdM (Expr × Array Expr × Array LocalInstance) := do
    let A ← newVar
    modify fun s => { s with lctx := s.lctx.mkLocalDecl A.fvarId! n (.sort (.succ lvl)) }
    let li ← IO.mkRef (#[] : Array LocalInstance)
    let hs ← domainInsts A fun _ d => do
      let h ← newVar
      modify fun s => { s with lctx := s.lctx.mkLocalDecl h.fvarId! `inst d .instImplicit }
      if let .const cls _ := d.getAppFn then li.modify (·.push { className := cls, fvar := h })
      pure h
    return (A, hs, ← li.get)
  let (A, hA, liA) ← hyps `A u
  let (B, hB, liB) ← hyps `B v
  let (P, _) ← inCtx (do
    let (some u', some v') := ((← Sym.getLevel A).dec, (← Sym.getLevel B).dec)
      | throwError "data_synth: a context entry of a type that is not in `Type _`"
    return (mkApp2 (mkConst ``Prod [u', v']) A B, ()))
  let P ← shareCommon P
  let lctx := (← get).lctx
  let insts ← domainInsts P fun _ d => do
    let i ← withLCtx lctx ((← getLocalInstances) ++ liA ++ liB) do
      instantiateMVars (← Meta.synthInstance d)
    shareCommon i
  let t := insts.map (·.abstract (#[A, B] ++ hA ++ hB))
  modify fun s => { s with lctx := lctx₀, prodTmpls := s.prodTmpls.insert (u, v) t }
  return t

/-- The instances of the relation's domain block at `T`, by the pointer of `T`: synthesized for a
type that is no product, and for a product those of `prodTemplates` at its components' (so a
tuple's instances cost one step per pair that is new, not a search of the whole tuple, which is
what `synthInst` does per class). They are registered as the answers of `synthInst` for the
block's goals at `T`, unless it has answered already. -/
partial def blockInstsOf (T : Expr) : FwdM (Array Expr) := do
  if let some r := (← get).blockInsts[(⟨T⟩ : ExprPtr)]? then return r
  let r ← if T.isAppOfArity ``Prod 2 then do
      let (A, B) := (T.appFn!.appArg!, T.appArg!)
      let iA ← blockInstsOf A
      let iB ← blockInstsOf B
      let [u, v] := T.getAppFn.constLevels! | unsupported T
      let tm ← prodTemplates u v
      let xs := #[A, B] ++ iA ++ iB
      domainInsts T fun k d => do
        if let some i := (← get).instCache[(⟨d⟩ : ExprPtr)]? then return i
        let some t := tm[k]? | unsupported T
        let i ← shareCommon (t.instantiateRev xs)
        modify fun s => { s with instCache := s.instCache.insert ⟨d⟩ i }
        pure i
    else domainInsts T fun _ d => synthInst d
  modify fun s => { s with blockInsts := s.blockInsts.insert ⟨T⟩ r }
  return r

/-- The relation's `id` conclusion prefix at `T` (`@R K _ T _ _ T _ _`, `T`'s instances
synthesized): the prefix of a let telescope level over the context `T` (`withDomain`). -/
def idPreOf (T : Expr) : FwdM Expr := mkPre (some T) T

def getTmpl (r : Rule) (us : List Level) : FwdM Tmpl := do
  if let some t := (← get).tmpls[(r.thmName, us)]? then return t
  -- the function and the output are instantiated plainly (`instBeta`): not hash-consed, so that
  -- their let nodes never enter the sharing table (`shareCommon` would conflate the output's
  -- lets with them by their type)
  let inst (e : Expr) := e.instantiateLevelParams r.levelParams us
  let t : Tmpl := {
    thm := ← match r.thm with | .const n _ => mkConstS n us | thm => pure thm, pre := ← shareCommonWithoutChecks (inst r.pre), fn := inst r.fn
    «out» := inst r.out }
  modify fun s => { s with tmpls := s.tmpls.insert (r.thmName, us) t }
  return t

/-- The types of the arguments of the theorem of `r`, over all its arguments as loose bvars. -/
def argTypes (r : Rule) : FwdM (Array Expr) := do
  return (binderTypes r.type r.numArgs).mapIdx fun j d => d.liftLooseBVars 0 (r.numArgs - j)

/-- Reads arguments and universe levels of a rule with `n` arguments off pairs of a template (an
application over the arguments as loose bvars) and its value: an argument that the template states
as a bare variable is assigned (the first value stays), the levels are paired. -/
def bare (n : Nat) (pairs : Array (Expr × Expr)) :
    Array (Option Expr) × List (Level × Level) := Id.run do
  let mut args : Array (Option Expr) := Array.replicate n none
  let mut ls := []
  for (t, a) in pairs do
    if let (.const _ tls, .const _ als) := (t.getAppFn, a.getAppFn) then ls := ls ++ tls.zip als
    for ta in t.getAppArgs, aa in a.getAppArgs do
      if let .bvar k := ta then
        if args[n - 1 - k]!.isNone then args := args.set! (n - 1 - k) aa
  return (args, ls)

def levelsOf (r : Rule) (ls : List (Level × Level)) : Option (List Level) :=
  r.levelParams.mapM fun n => ls.lookup (.param n)

/-- The conversion from the relation `from` into `to` (`getConvRule?`), read once. -/
def convRuleOf («from» to : Name) : FwdM ConvRule := do
  let some c ← getConvRule? «from» to
    | throwError "data_synth: no conversion from {«from»} to {to}"
  let n := c.numArgs
  let .bvar kf := c.fn | unsupported c.fn
  let f := n - 1 - kf
  let types ← argTypes c
  let some d ← getRelDecl? «from» | unsupported c.fn
  let some (h, f', pf) ← (Array.range n).findSomeM? fun h => do
      let ty := types[h]!
      unless ty.isAppOfArity «from» d.nargs && ty.getArg! d.fnArg == .bvar (n - 1 - f) do
        return none
      let .bvar k := ty.getArg! d.outArg | return none
      return some (h, n - 1 - k, ty.appFn!.appFn!)
    | unsupported c.fn
  return { rule := c, f, f', h, pf }

/-- The prefix `dst` of the conversion `cr` (its conclusion's `rule.pre` or its premise's `pf`,
over the arguments) at the arguments read off the other one, `src`, matched with `e`. -/
def convPrefix (cr : ConvRule) (src dst e : Expr) : FwdM Expr := do
  let (args, ls) := bare cr.rule.numArgs #[(src, e)]
  let some us := levelsOf cr.rule ls | unsupported e
  let dst ← shareCommonWithoutChecks (dst.instantiateLevelParams cr.rule.levelParams us)
  shareCommon (← instantiateRevS dst (args.map (·.getD default)))

/-- The prefix of `fRel?`'s relation for the codomain of the engine's prefix `p`, cached by the
pointer of `p.pre`. -/
def fPreOf (p : Pre) : FwdM Pre := do
  if let some q := (← get).fPres[(⟨p.pre⟩ : ExprPtr)]? then return q
  let some (_, cr) := (← read).fRel? | unsupported p.pre
  let q ← getPre (← convPrefix cr cr.pf cr.rule.pre p.pre)
  modify fun s => { s with fPres := s.fPres.insert ⟨p.pre⟩ q }
  return q

/-- The key entry of the node `n` with the prefix of `fRel?`'s relation (a `simple` rule of that
relation, through `comp`). -/
def fSlot (n : Node) : FwdM Expr := do
  let q ← fPreOf n.pre
  share (mkSlotCore { e := n.atom, ty := q.Y, lvl := q.uY } q.preT q.insts)

/-- `congrSlotsₙ` at the levels `us` applied to `args` (the `n` slot types and the result type),
for `n` up to 8. -/
def congrSlots (us : List Level) (args : Array Expr) : FwdM Expr := do
  let names := #[``congrSlots₁, ``congrSlots₂, ``congrSlots₃, ``congrSlots₄, ``congrSlots₅,
    ``congrSlots₆, ``congrSlots₇, ``congrSlots₈]
  let some name := names[args.size - 2]? |
    throwError "data_synth: not supported yet: a rule with {args.size - 1} function arguments"
  mkAppNS (← mkConstS name us) args

/-- Registers a node (of the open term `value?`) with its key entry in the tables. -/
def addNode (n : Node) (value? : Option Expr) : FwdM Node := do
  let pre := n.pre
  let slot ← share (mkSlotCore { e := n.atom, ty := pre.Y, lvl := pre.uY } pre.preT pre.insts)
  let n := { n with slot, scope := (← read).scope.id }
  modify fun s => { s with
    stats.nodes := s.stats.nodes + 1
    created := s.created.push (value?, n.atom)
    atoms := match n.atom with | .fvar x => s.atoms.insert x n | _ => s.atoms
    -- a family atom (an application) is found by its pointer
    memo := (match value? with | some v => s.memo.insert ⟨v⟩ n | none => s.memo)
      |> fun m => if n.atom.isFVar then m else m.insert ⟨n.atom⟩ n }
  return n

/-- Forgets the nodes created since `created` had `k` entries (the rule loop, after a rule failed:
their bindings of the program are dropped with it, so a later hit on them would leave a dangling
variable; their declarations stay, dead). -/
def forgetNodes (k : Nat) : FwdM Unit := modify fun s =>
  let late := s.created.extract k s.created.size
  { s with
    created := s.created.extract 0 k
    memo := late.foldl (init := s.memo) fun m (v?, a) =>
      (match v? with | some v => m.erase ⟨v⟩ | none => m) |>.erase ⟨a⟩
    atoms := late.foldl (init := s.atoms) fun m (_, a) =>
      match a with | .fvar x => m.erase x | _ => m }

/-- A node without bindings, from a rule without premises whose conclusion at `pre` states its
arguments as bare variables: `x` (`id`) or a constant (`const`). The atom stands for itself, `p`
is the output of the rule at `x`, `dx`, and the equations hold by `rfl`. -/
def leafNode (kind : RuleKind) (pre atom : Expr) : FwdM Node := do
  let c ← read
  let some r ← getLambdaRule? c.rel.name kind
    | throwError "data_synth: {c.rel.name} has no rule of the kind {repr kind}"
  let (args, ls) := bare r.numArgs #[(r.pre, pre)]
  -- the constant of the `const` rule is the body of its function
  let args := match r.fn with
    | .lam _ _ (.bvar (k + 1)) _ => args.set! (r.numArgs - 1 - k) atom
    | _ => args
  let (some us, some args) := (levelsOf r ls, args.mapM id) | unsupported pre
  let t ← getTmpl r us
  let pre ← canon (← getPre (← instantiateRevS t.pre args))
  let F ← newDecl .decls `F pre.fT (t.fn.instantiateRev args)
  let F' ← newDecl .decls `F' pre.f'T (t.out.instantiateRev args)
  let h ← newDecl .decls `h (← mkAppS₂ pre.pre F F') (← mkAppNS t.thm args) true
  let raw := instBeta (outBody t.out c.xs.size) (args ++ c.xs)
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppNS F' c.xs)
  let refl (u : Level) (α a : Expr) := do mkAppS₂ (← mkConstS ``Eq.refl [u]) α a
  -- the output: without normalization the term itself, unbound; forward `p` by `rfl` (`F' x dx`
  -- is `praw` or `p` by beta and zeta), then the node proof if there is one; reverse `outputRev`
  let (p, qv, bs, bsB, e'v, D) ← if !c.normalize then
      pure (raw, raw, #[], #[], ← refl pre.uP pre.P raw, default)
    else if c.xs.size == 2 then
      let (p, bs, eqs?) ← emitOut pre.P raw
      let mid := eqs?.elim p (·.praw)
      pure (p, p, bs, bs ++ (eqs?.elim #[] fun e => e.twins ++ e.eqs),
        eqOut pre F'xdx mid p (← refl pre.uP pre.P mid) eqs?, default)
    else
      let (p, a, bs, eqs?) ← emitOutRev pre raw
      let (qv, D, bsB, e'v) ← outputRev pre F'xdx raw a (← refl pre.uP pre.P raw) #[] bs eqs?
      pure (p, qv, bs, bsB, e'v, D)
  let e ← newDecl .eqA `e (← mkAppS₂ pre.eqY Fx atom) (← refl pre.uY pre.Y atom) true
  -- inside a scope, `B`'s copy of the bindings and what refers to them are families
  let (bsB, es) ← renameB bsB #[qv, e'v, D]
  let (qv, e'v, D) := (es[0]!, es[1]!, es[2]!)
  modify fun s => { s with outs := s.outs ++ bs, eqB := s.eqB ++ bsB }
  let e' ← newDecl .eqB `e (← mkAppS₂ pre.eqP F'xdx qv) e'v true
  -- the engine's variable is the empty projection chain of itself
  let chain := if kind == .id then some #[] else none
  addNode { atom, p, qv, F, F', h, Fx, e, F'xdx, e', pre, slot := atom, D, chain } atom

/-- Runs `k` with `xs[0] : X` as the engine's variable (and `xs[1]` its tangent in forward mode):
one level of a let telescope (reverse mode, `Rev.lean`) or the packed domain of a fold's body
(`packedSlot`). `pre`, the relation's `id` rule conclusion prefix at `X` (whose domain block the
level's prefixes take: `preOf`, `compPieces`), is the `goalPre`; the variables are declared in the
context (unless they are, as a scope's parameters), and the `id` leaf of `xs[0]` is created first,
so that `isConst` and `atoms` see it. -/
def withDomain (xs : Array Expr) (X pre : Expr) (k : FwdM α) : FwdM α := do
  modify fun s => { s with
    lctx := xs.foldl (init := s.lctx) fun l v =>
      if l.contains v.fvarId! then l else l.mkLocalDecl v.fvarId! `c X }
  withReader (fun ctx => { ctx with x := xs[0]!, X, xs, dx := xs[1]?, goalPre := pre }) do
    discard <| leafNode .id pre xs[0]!
    k

/-- The side conditions of a template under construction: `pos` the ones still over the
arguments (position, type over the arguments as loose bvars), to instantiate once the slots'
inputs are in place (`nodePieces`); `done` the ones given their placeholder already (the
placeholder, its type over the placeholders). -/
structure Sides where
  pos : Array (Nat × Expr) := #[]
  done : Array (Expr × Expr) := #[]
  deriving Inhabited

/-- `args` with a fresh placeholder at each side condition, and the placeholders with their types
instantiated over `args` (a node discharges them on its inputs, `applyInst`). -/
def sideVars (sides : Array (Nat × Expr)) (args : Array Expr) :
    FwdM (Array Expr × Array (Expr × Expr)) := do
  let mut args := args
  let mut done := #[]
  for (j, t) in sides do
    let sv ← newVar
    done := done.push (sv, ← instantiateRevS t args)
    args := args.set! j sv
  return (args, done)

/-- The side conditions of `r` at the levels `us`: position and type over the arguments as loose
bvars. -/
def sidesOf (r : Rule) (us : List Level) : FwdM (Array (Nat × Expr)) := do
  let mut sides := #[]
  if r.args.contains .side then
    let types ← argTypes r
    for h : j in [0:r.args.size] do
      if r.args[j] == .side then
        sides := sides.push (j, ← shareCommonWithoutChecks
          (types[j]!.instantiateLevelParams r.levelParams us))
  return sides

/-- The pieces of the instance of `tmpl` at `args` whose slots (positions of function, output and
proof) have the prefixes `spres`: the prefix of the conclusion, the body of the output at `x`,
`dx` with the slots' outputs as loose bvars, once for the proof side and once for the emitter, and
the congruence heads `congA`, `congB`.

The two bodies differ in the arguments of the rule that are lambdas and no slot (the `simple`
rule's output in `comp` mode): the emitter's has them beta-reduced where the output applies them;
the proof side's keeps them applied, as the kernel's instance of the rule's conclusion has them
(the kernel instantiates without beta, and `F'` is bound to that instance). `congB`'s context `G`,
the raw output over the slots' `qv` and `D` are the proof side's, so that `G (F'ₛ x)` and `F' x`
have the same weak head normal form, syntactically: a difference inside an argument of
`Prod.snd (F'ₛ x) …` is not compared argument by argument (`Prod.snd` is an abbreviation: the
kernel unfolds it first), it makes the kernel unfold `F'ₛ`, and so the whole chain below, at every
node (the quadratic kernel time of a chain of compositions, 2026-11-10). -/
def mkInstCore (tmpl : Tmpl) (args : Array Expr) (slots : Array (Nat × Nat × Nat))
    (infos : Array Slot) : FwdM (Pre × Expr × Expr × Expr × Expr) := do
  let c ← read
  -- markers for the slots: the output of slot `i` is `fun _ _ => aᵢ`, of a binder slot
  -- `fun is _ _ => aᵢ is` (so that `f' is x dx` is `aᵢ is` in the body); the function and the
  -- proof must not occur in the output
  let as ← infos.mapM fun _ => newVar
  let bad ← newVar
  let mut margs := args
  for (f, o, h) in slots, a in as, info in infos do
    let k := info.Ts.size
    -- a packed slot's output marker is `aᵢ` itself: its type `∀ is, X × A → (X × A →) P` is the
    -- premise's output's, and the output applies it to pairs (`f' i (x, a) (dx, da)`)
    if info.packed then
      margs := margs.set! f bad |>.set! o a |>.set! h bad
      continue
    let mut m := mkAppN a ((Array.range k).map fun j => .bvar (k - 1 - j + c.xs.size))
    for _ in c.xs do m ← mkLambdaS `x .default c.X m
    for j in [0:k] do m ← mkLambdaS `i .default info.Ts[k - 1 - j]! m
    -- a binder slot's function in the output (the reverse rules' primal `f x is`) is the family's
    -- primal `(aᵢ is).1`; `nodePieces` bridges it to `F x is` by the relation's `val`
    let fm ← if k == 0 then pure bad else do
      let P := info.pre.P
      let mut fm := mkApp3 (mkConst ``Prod.fst P.getAppFn.constLevels!) (P.getArg! 0) (P.getArg! 1)
        (mkAppN a (binderVars k))
      for j in [0:k] do fm ← mkLambdaS `i .default info.Ts[k - 1 - j]! fm
      mkLambdaS `x .default c.X fm
    margs := margs.set! f fm |>.set! o m |>.set! h bad
  let pre ← getPre (← instantiateRevS tmpl.pre margs)
  let bodyE := instBeta (outBody tmpl.out c.xs.size) (margs ++ c.xs)
  if bodyE.containsFVar bad.fvarId! then unsupported tmpl.out
  -- the proof side's: the lambdas that are no markers behind placeholders while the markers are
  -- beta-reduced, then put back, applied
  let isMarker (j : Nat) := slots.any fun (f, o, _) => f == j || o == j
  let mut (pargs, phs, lams) := (margs, #[], #[])
  for j in [0:margs.size] do
    if margs[j]!.isLambda && !isMarker j then
      let ph ← newVar
      pargs := pargs.set! j ph
      phs := phs.push ph
      lams := lams.push margs[j]!
  let body := if phs.isEmpty then bodyE else
    (instBeta (outBody tmpl.out c.xs.size) (pargs ++ c.xs)).replaceFVars phs lams
  if infos.isEmpty then return (pre, body, bodyE, body, body)
  -- not hash-consed (see `instBeta`): `shareCommon` conflates two lets that differ in their type
  -- only, and the pullbacks' `let dx : X := dg dy dx` have local values and bodies
  let G ← closeTelescope
    (as.mapIdx fun i a => { fvarId := a.fvarId!, name := `a, type := infos[i]!.P }) body
    (share := false)
  let congA ← congrSlots (infos.toList.map (·.uY) ++ [pre.uY]) (infos.map (·.Y) |>.push pre.Y)
  let congB ← mkAppS (← congrSlots (infos.toList.map (·.uP) ++ [pre.uP])
    (infos.map (·.P) |>.push pre.P)) G
  -- the emitter's body over the same loose bvars
  let GE ← if phs.isEmpty then pure G else
    closeTelescope (as.mapIdx fun i a => { fvarId := a.fvarId!, name := `a, type := infos[i]!.P })
      bodyE (share := false)
  return (pre, G.getLambdaBody, GE.getLambdaBody, congA, congB)

/-- Placeholders for the pattern variables of `r` at the levels `us`: fresh variables declared
with their types in the engine's context (the context is restored by the caller). Returns the
variables, the theorem's arguments with a dummy at the other positions, and the theorem's
binder types over the preceding arguments. -/
def varPlaceholders (r : Rule) (us : List Level) : FwdM (Array Expr × Array Expr × Array Expr) := do
  let type ← shareCommonWithoutChecks
    (r.type.instantiateLevelParams r.levelParams us)
  let types := binderTypes type r.numArgs
  let mut vars := #[]
  let mut phs := #[]
  for j in [0:r.numArgs] do
    match r.args[j]! with
    | .var _ =>
      let v ← newVar
      let ty := types[j]!.instantiateRev phs
      modify fun s => { s with lctx := s.lctx.mkLocalDecl v.fvarId! `v ty }
      vars := vars.push v
      phs := phs.push v
    | .split _ k =>
      let v ← newVar
      -- (the proof of the split is never inferred: its type mentions the slot's output)
      if k != 5 then
        modify fun s => { s with lctx := s.lctx.mkLocalDecl v.fvarId! `v (types[j]!.instantiateRev phs) }
      phs := phs.push v
    | _ => phs := phs.push default
  return (vars, phs, types)

/-- The templates, arguments, slots, side conditions and slot prefixes of the rule `r` (`fn`, or
`simple` at `x`) over the placeholders `vars`/`phs`. -/
def rulePieces (r : Rule) (us : List Level) (vars phs types : Array Expr) :
    FwdM (Tmpl × Array Expr × Array (Nat × Nat × Nat) × Sides × Array Slot) := do
  let args := r.args.mapIdx fun j a => match a with
    | .var k => vars[k]!
    | .split .. => phs[j]!
    | _ => default
  let idx (s : ArgSource) := (r.args.idxOf? s).getD 0
  let slots := (Array.range r.numSlots).map fun i =>
    (idx (.slotFn i), idx (.slotOut i), idx (.slotProof i))
  -- the slot of each premise `∀ is, S … f f'`: the binders' domains and the prefix (its proof's
  -- type under the binders, without the function and the output) over the placeholders
  let infos ← slots.mapIdxM fun i (_, _, h) => do
    let k := r.slotBinders[i]?.getD 0
    let mut t := types[h]!
    let mut Ts := #[]
    for j in [0:k] do
      let .forallE _ T t' _ := t | unsupported r.thm
      Ts := Ts.push (T.instantiateRev (phs.extract 0 h ++ (Array.range j).map fun m => .bvar (j - 1 - m)))
      t := t'
    let pre ← getPre (← instantiateRevS ((t.appFn!.appFn!).lowerLooseBVars k k) (phs.extract 0 h))
    Slot.ofPre pre Ts (r.slotPacked[i]?.getD false) (r.slotFirst[i]?.getD false)
  return (← getTmpl r us, args, slots, { pos := ← sidesOf r us }, infos)

/-- The rules of the hypotheses of the local context (the caller's: the context at the call, one
pass over it) whose conclusion is an application of one of the relations `rels`: compiled with
`compileHypothesis` for the relation they state and kept, when `fn` or `simple`, under their `head`
in the order of the context. The engine's lookup (`visitOpen`) filters by relation. -/
def collectLocalRules (rels : Array Name) : FwdM Unit := do
  let mut m : NameMap (Array Rule) := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let concl := ty.getForallBody
    let some S := concl.getAppFn.constName? | continue
    unless rels.contains S do continue
    let some rel ← getRelDecl? S | continue
    unless concl.isAppOfArity S rel.nargs do continue
    let r ← compileHypothesis rel d.toExpr ty
    if r.kind == .simple || r.kind == .fn then
      m := m.insert r.head ((m.find? r.head).getD #[] |>.push r)
  modify fun s => { s with localRules := m }

/-- The `comp` rule of the relation `rel`. -/
def compRuleOf (rel : RelDecl) : FwdM CompRule := do
  let some c ← getLambdaRule? rel.name .comp
    | throwError "data_synth: {rel.name} has no composition rule"
  let n := c.numArgs
  let .lam _ _ (.app (.bvar kf) (.app (.bvar kg) _)) _ := c.fn | unsupported c.fn
  -- the premise of the function at the position `j`: (function, output, proof) and prefix
  let types ← argTypes c
  let prem (j : Nat) : FwdM (Option ((Nat × Nat × Nat) × Expr × Name)) :=
    (Array.range n).findSomeM? fun h => do
      let ty := types[h]!
      let some S := ty.getAppFn.constName? | return none
      let some d ← getRelDecl? S | return none
      if ty.isAppOfArity S d.nargs && ty.appFn!.appArg! == .bvar (n - 1 - j) then
        return some ((j, n - 1 - ty.appArg!.bvarIdx!, h), ty.appFn!.appFn!, S)
      else return none
  let (some (f, pf, fRel), some (g, pg, gRel)) := (← prem (n - kf), ← prem (n - kg))
    | unsupported c.fn
  return { rule := c, f, g, fRel, gRel, pf, pg }

/-- The `comp` rule of the engine's relation, read once per run. -/
def compRule : FwdM CompRule := do
  if let some c := (← get).comp? then return c
  let r ← compRuleOf (← read).rel
  modify fun s => { s with comp? := some r }
  return r

/-- The premise of the entry `q` of `r` in a message: its name in the theorem, with the binders of a
premise under binders (`hf (∀ i, …)`). A `simple` rule's argument is the `g` premise of the `comp`
rule. -/
def premiseName (r : Rule) (q : Nat) : FwdM String := do
  if r.kind == .simple then
    let c ← compRule
    return toString (argNames c.rule)[c.g.2.2]!
  let some s := r.entries[q]? | return "?"
  let some j := r.args.idxOf? (.slotProof s) | return "?"
  let name := (argNames r)[j]!
  let mut t := r.type
  for _ in [0:j] do
    let .forallE _ _ b _ := t | break
    t := b
  let mut bs : Array Name := #[]
  if let .forallE _ T _ _ := t then
    let mut u := T
    for _ in [0:r.slotBinders[s]?.getD 0] do
      let .forallE n _ b _ := u | break
      bs := bs.push n
      u := b
  return if bs.isEmpty then toString name
    else s!"{name} (∀ {" ".intercalate (bs.map toString).toList}, …)"

/-- The `let` rule of the relation `rel` (`LetRule`): `g` and `f` from the function
`fun x => let y := g x; f y x`, the premises by their function argument (`g` bare, `f` under
`fun yx => …`), `g'`/`f'` their outputs. -/
def letRuleOf (rel : RelDecl) : FwdM LetRule := do
  let some c ← getLambdaRule? rel.name .letE
    | throwError "data_synth: {rel.name} has no let rule"
  let n := c.numArgs
  let .lam _ _ (.letE _ _ (.app (.bvar kg) _) (.app (.app (.bvar kf) _) _) _) _ := c.fn
    | unsupported c.fn
  let (g, f) := (n - kg, n + 1 - kf)
  let types ← argTypes c
  let mut hg? : Option (Nat × Nat × Expr) := none
  let mut hf? : Option (Nat × Nat × Expr) := none
  for h in [0:n] do
    let ty := types[h]!
    let some S := ty.getAppFn.constName? | continue
    let some d ← getRelDecl? S | continue
    unless ty.isAppOfArity S d.nargs do continue
    let .bvar k := ty.getArg! d.outArg | continue
    let prem := (h, n - 1 - k, ty.appFn!.appFn!)
    match ty.getArg! d.fnArg with
    | .bvar kg' => if kg' == n - 1 - g then hg? := some prem
    | .lam .. => hf? := some prem
    | _ => pure ()
  let (some (hg, g', pg), some (hf, f', pf)) := (hg?, hf?) | unsupported c.fn
  return { rule := c, g, f, g', f', hg, hf, pg, pf }

/-- The `let` rule of the engine's relation, read once per run. -/
def letRule : FwdM LetRule := do
  if let some r := (← get).letR? then return r
  let r ← letRuleOf (← read).rel
  modify fun s => { s with letR? := some r }
  return r

/-- The `proj` rule of the relation `rel` (`ProjRule`): `f` the bare function, `g` and `p₁` from
the hypothesis `hf : f = fun x => g (p₁ x)`, `g'`, `hg` from the premise, `p₂ : X → X₂`,
`q : X₁ → X₂ → X` by their types, `hp₁` the remaining hypothesis about `p₁`. -/
def projRuleOf (rel : RelDecl) : FwdM ProjRule := do
  let some c ← getLambdaRule? rel.name .proj
    | throwError "data_synth: {rel.name} has no proj rule"
  let n := c.numArgs
  let .bvar kf := c.fn | unsupported c.fn
  let f := n - 1 - kf
  let types ← argTypes c
  let mut hf? : Option (Nat × Nat × Nat) := none
  let mut hg? : Option (Nat × Nat × Expr) := none
  for h in [0:n] do
    let ty := types[h]!.consumeTypeAnnotations
    if ty.isAppOfArity ``Eq 3 && ty.getArg! 1 == .bvar (n - 1 - f) then
      let .lam _ _ (.app (.bvar kg) (.app (.bvar kp) (.bvar 0))) _ := ty.getArg! 2
        | unsupported c.fn
      hf? := some (h, n - kg, n - kp)
    else if let some S := ty.getAppFn.constName? then
      if let some d ← getRelDecl? S then
        if ty.isAppOfArity S d.nargs then
          if let .bvar k := ty.getArg! d.outArg then hg? := some (h, n - 1 - k, ty.appFn!.appFn!)
  let (some (hf, g, p₁), some (hg, g', pg)) := (hf?, hg?) | unsupported c.fn
  let .forallE _ (.bvar kX) _ _ := types[f]! | unsupported c.fn
  let .forallE _ (.bvar kX₁) _ _ := types[g]! | unsupported c.fn
  let mut p₂? : Option (Nat × Nat) := none
  let mut q? : Option Nat := none
  let mut hp₁? : Option Nat := none
  let mut hdec? : Option Nat := none
  for h in [0:n] do
    if h == f || h == g || h == p₁ || h == hf || h == hg || h == g' then continue
    match types[h]! with
    | .forallE _ (.bvar a) (.bvar b) _ => if a == kX then p₂? := some (h, n - b)
    | .forallE _ (.bvar a) (.forallE _ _ (.bvar b) _) _ => if a == kX₁ && b == kX + 2 then q? := some h
    | ty =>
      if ty.isAppOf `NumLeanAD.Decomposition then hdec? := some h
      else if ty.hasLooseBVar (n - 1 - p₁) then hp₁? := some h
  let (some (p₂, X₂), some q, some hp₁) := (p₂?, q?, hp₁?) | unsupported c.fn
  return { rule := c, f, g, p₁, p₂, q, g', hg, hf, hp₁, X₂, hdec?, pg }

/-- The `proj` rule of the engine's relation, read once per run. -/
def projRule : FwdM ProjRule := do
  if let some r := (← get).proj? then return r
  let r ← projRuleOf (← read).rel
  modify fun s => { s with proj? := some r }
  return r

/-- `levelsOf`, with a level parameter that no prefix pairs (the `X₂` of the `proj` rule) read off
the sort of the type argument it types, among the assigned `args`. -/
def levelsFromArgs (r : Rule) (ls : List (Level × Level)) (types : Array Expr)
    (args : Array (Option Expr)) : FwdM (List Level) :=
  r.levelParams.mapM fun v => do
    if let some l := ls.lookup (.param v) then return l
    for j in [0:r.numArgs] do
      if types[j]! == .sort (.succ (.param v)) then
        if let some a := args[j]! then
          if let some l := (← Sym.getLevel a).dec then return l
    unsupported r.thm

/-- The same for the `comp` rule `fun x => f (g x)` with the `simple` rule `r` as `f`; the slot is
`g`, whose premise's domain is the goal's and whose codomain is the domain of `r`. The arguments
of `comp` are read off the prefixes of its two premises. -/
def compPieces (r : Rule) (us : List Level) (vars : Array Expr) :
    FwdM (Tmpl × Array Expr × Array (Nat × Nat × Nat) × Sides × Array Slot) := do
  let ts ← getTmpl r us
  let (sargs, done) ← sideVars (← sidesOf r us)
    (r.args.map fun | .var k => vars[k]! | _ => default)
  let (f, f', hf) := (ts.fn.instantiateRev sargs, ts.out.instantiateRev sargs,
    ← mkAppNS ts.thm sargs)
  let c ← compRule
  let n := c.rule.numArgs
  let ((jf, jf', jhf), (jg, jg', jhg)) := (c.f, c.g)
  let (args, ls) := bare n #[(c.pf, ← instantiateRevS ts.pre sargs), (c.pg, (← read).goalPre)]
  let args := args.set! jf f |>.set! jf' f' |>.set! jhf hf
  let some cus := levelsOf c.rule ls | unsupported c.rule.fn
  unless (Array.range n).all fun j => args[j]!.isSome || j == jg || j == jg' || j == jhg do
    unsupported c.rule.fn
  let args := args.map (·.getD default)
  let pg ← shareCommonWithoutChecks (c.pg.instantiateLevelParams c.rule.levelParams cus)
  let gPre ← getPre (← instantiateRevS pg args)
  return (← getTmpl c.rule cus, args, #[(jg, jg', jhg)], { done }, #[← Slot.ofPre gPre])

/-- The terms of one node over placeholder inputs (see `InstTmpl.nodePack`): the inputs and the
pieces. -/
def nodePieces (tmpl : Tmpl) (args : Array Expr) (slots : Array (Nat × Nat × Nat))
    (infos : Array Slot) (sides : Sides) (pre : Pre) (outBody outBodyE congA congB : Expr)
    (spl : Array Expr := #[]) :
    FwdM (Array Expr × Array Expr × Array Expr) := do
  let c ← read
  let m := slots.size
  let sf ← (Array.range (10 * m)).mapM fun _ => newVar
  let nv ← (Array.range 4).mapM fun _ => newVar
  let (F, F', y, S) := (nv[0]!, nv[1]!, nv[2]!, nv[3]!)
  let mut targs := args
  for (f, o, h) in slots, i in [0:m] do
    -- a binder slot's inputs are the families: its function argument is `fun x is => F is x`
    -- (the family `F` itself for a binders-first slot)
    let k := infos[i]!.Ts.size
    let fin := if k > 0 && infos[i]!.bindersFirst then sf[10 * i]! else if infos[i]!.packed then
        -- `fun x acc is => F_in is (x, acc)`, the premise's `fun xa => f xa.1 xa.2 is` up to the
        -- kernel's structure eta
        let XA := infos[i]!.pre.fT.bindingDomain!
        let mk := mkApp2 (mkConst ``Prod.mk XA.getAppFn.constLevels!) (XA.getArg! 0) (XA.getArg! 1)
        let b := mkApp (mkAppN sf[10 * i]! (binderVars k)) (mkApp2 mk (.bvar (k + 1)) (.bvar k))
        let b := (Array.range k).foldr (init := b) fun j b => .lam `i infos[i]!.Ts[j]! b .default
        Expr.lam `x c.X (.lam `acc (XA.getArg! 1) b .default) .default
      else if k == 0 then sf[10 * i]! else
      let b := mkApp (mkAppN sf[10 * i]! (binderVars k)) (.bvar k)
      let b := (Array.range k).foldr (init := b) fun j b => .lam `i infos[i]!.Ts[j]! b .default
      Expr.lam `x c.X b .default
    targs := targs.set! f fin |>.set! o sf[10 * i + 1]! |>.set! h sf[10 * i + 2]!
  -- the side conditions: placeholders, the ones of the rule over the slots' inputs
  let (targs', done) ← sideVars sides.pos targs
  targs := targs'
  let sides := sides.done ++ done
  let (Fv, F'v, hv) := (tmpl.fn.instantiateRev targs, tmpl.out.instantiateRev targs,
    ← mkAppNS tmpl.thm targs)
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppNS F' c.xs)
  -- `e : F x = y` by congruence of `S`, `e' : F' x dx = p` by congruence of `G`; without slots,
  -- `rfl` (`e'` without its argument `p`, which is not known yet)
  let field (k : Nat) := (Array.range m).map fun i => sf[10 * i + k]!
  let pairs (k l : Nat) := (Array.range m).foldl (init := #[]) fun as i =>
    as.push sf[10 * i + k]! |>.push sf[10 * i + l]!
  let (eA, eB) ← if m == 0 then
      pure (← mkAppS₂ (← mkConstS ``Eq.refl [pre.uY]) pre.Y y,
        ← mkAppS (← mkConstS ``Eq.refl [pre.uP]) pre.P)
    else
      pure (← mkAppNS (← mkAppS congA S) (pairs 3 4 ++ field 5),
        ← mkAppNS congB (pairs 6 7 ++ field 8))
  -- a binder slot whose function occurs in the output (the reverse rules' primal `∑ i, f x i`):
  -- `e'` goes through `hA : G₂ (fun is => Fᵢ is x) = G₂ (fun is => (F'ᵢ is x).1)` with `G₂` the
  -- output body as a function of the primal, by `funext` of the relation's `val` (reverse mode)
  let mut eB := eB
  let outT := (Array.range c.xs.size).foldl (fun e _ => e.bindingBody!) tmpl.out
  for (f, _, _) in slots, i in [0:m] do
    let info := infos[i]!
    let k := info.Ts.size
    if k == 0 || !outT.hasLooseBVar (args.size - 1 - f + c.xs.size) then continue
    unless c.xs.size == 1 && m == 1 && !info.packed do unsupported tmpl.out
    let (F_in, F'_in, h_in) := (sf[10 * i]!, sf[10 * i + 1]!, sf[10 * i + 2]!)
    let mut ivs : Array (Expr × Name × Expr) := #[]
    for j in [0:k] do
      let iv ← newVar
      let T := info.Ts[j]!.instantiateRev (ivs.map (·.1))
      modify fun s => { s with lctx := s.lctx.mkLocalDecl iv.fvarId! `i T }
      ivs := ivs.push (iv, `i, T)
    let is := ivs.map (·.1)
    let (P, Y, cpre) := (info.pre.P, info.pre.Y, info.pre.pre)
    let fst (e : Expr) :=
      mkApp3 (mkConst ``Prod.fst P.getAppFn.constLevels!) (P.getArg! 0) (P.getArg! 1) e
    let (Fis, F'is) := (mkApp (mkAppN F_in is) c.x, mkApp (mkAppN F'_in is) c.x)
    let (a₁, a₂) := (closeOver ivs Fis, closeOver ivs (fst F'is))
    let R := cpre.getAppFn
    let val := mkAppN (mkConst (R.constName! ++ `val) R.constLevels!)
      (cpre.getAppArgs ++ #[mkAppN F_in is, mkAppN F'_in is, mkAppN h_in is, c.x])
    let hv := closeOver ivs (mkApp4 (mkConst ``Eq.symm [info.pre.uY]) Y (fst F'is) Fis val)
    let fe ← funextOver ivs Y info.pre.uY a₁ a₂ hv
    let g ← newVar
    let gPad := Expr.lam `x c.X (closeOver ivs (mkAppN g is)) .default
    let G₂ ← closeTelescope #[{ fvarId := g.fvarId!, name := `g, type := info.Y }]
      (instBeta outT (targs.set! f gPad ++ c.xs)) (share := false)
    let hA := congrAt info.uY pre.uP info.Y pre.P a₁ a₂ G₂ fe
    let rhs := mkAppN congB.appArg! (field 7)
    eB := transAt pre.uP pre.P (mkApp G₂ a₁) (mkApp G₂ a₂) rhs hA eB
  -- the raw output body over the slots' `qv` (the proof side) and over their `p` (the emitter's
  -- input: the registered tuples are met by pointer)
  let pv := outBody.instantiateRev (field 7)
  let pd := outBodyE.instantiateRev (field 9)
  return (sf ++ spl ++ sides.map (·.1) ++ nv, #[Fv, F'v, hv, Fx, F'xdx, eA, eB, pv, pd],
    sides.map (·.2))

/-- The restriction lemma `rel.restrict.<proj>` (`RestrictRule`): `g`, `g'`, `hg` from the premise
`hg : R K g g'`, `K` and its instance from the premise's prefix, the structure's type from the domain
of the conclusion's function. -/
def restrictRuleOf (rel : RelDecl) (name : Name) : FwdM RestrictRule := do
  let r ← compileRule rel name
  let n := r.numArgs
  let types ← argTypes r
  let pos (e : Expr) : FwdM Nat := do
    let .bvar k := e | unsupported (mkConst name)
    return n - 1 - k
  let some (hg, pg) ← (Array.range n).findSomeM? fun h => do
      let ty := types[h]!
      unless ty.isAppOfArity rel.name rel.nargs do return none
      return some (h, ty.appFn!.appFn!)
    | unsupported (mkConst name)
  let ty := types[hg]!
  let .lam _ dom _ _ := r.fn | unsupported r.fn
  let (K, instK) := (← pos (pg.getArg! 0), ← pos (pg.getArg! 1))
  let (g, g') := (← pos (ty.getArg! rel.fnArg), ← pos (ty.getArg! rel.outArg))
  return { rule := r, K, instK, g, g', hg, pg, dom }

/-- The restriction lemma of the engine's relation for the projection `proj`, read once per run;
`none` when the relation has no such lemma. -/
def restrictRule (proj : Name) : FwdM (Option RestrictRule) := do
  if let some r := (← get).restricts.find? proj then return r
  let c ← read
  let r ← match ← findStructLemma? (c.rel.name ++ `restrict) proj with
    | some name => some <$> restrictRuleOf c.rel name
    | none => pure none
  modify fun s => { s with restricts := s.restricts.insert proj r }
  return r

/-- The prefix of the engine's relation from the engine's domain (`Ctx.goalPre`: its domain block
and universe level) to the domain of `pre` (a `simple` rule's conclusion at the rule's domain: the
domain block of `pre` becomes the codomain block): the prefix of the argument node of a `simple`
rule restricted to a component. -/
def atDomain (pre : Expr) : FwdM Expr := do
  let c ← read
  let sig ← getConstInfo c.rel.name
  let tys := binderTypes sig.type c.rel.nargs
  let .forallE _ (.bvar bX) (.bvar bY) _ := tys[c.rel.fnArg]! | unsupported pre
  let (iX, iY) := (c.rel.fnArg - 1 - bX, c.rel.fnArg - bY)
  let (.const _ gls, .const _ pls) := (c.goalPre.getAppFn, pre.getAppFn) | unsupported pre
  let paramOf (i : Nat) : FwdM Nat := do
    let .sort u := tys[i]! | unsupported pre
    let .param n := u.getLevelOffset | unsupported pre
    return sig.levelParams.idxOf n
  let (kX, kY) := (← paramOf iX, ← paramOf iY)
  let ls := pls.zipIdx.map fun (l, j) =>
    if j == kX then gls[kX]! else if j == kY then pls[kX]! else l
  let args := (Array.range (c.rel.nargs - 2)).map fun j =>
    if j < iX then pre.getArg! j else if j < iY then c.goalPre.getArg! j
    else pre.getArg! (j - (iY - iX))
  shareCommon (mkAppN (.const c.rel.name ls) args)

/-- Whether `e` is the projection chain `chain` of the engine's variable `x` (`Node.chain`), as a
term: `x` under `chain.size` applications of the projections, the outermost last. -/
partial def isChainTerm (x e : Expr) (chain : Array Name) : Bool :=
  if chain.isEmpty then e == x
  else e.isApp && e.getAppFn.isConstOf chain.back! && isChainTerm x e.appArg! chain.pop

/-- Reads the arguments of a rule off a template `t` (over the arguments as loose bvars) and a
value `v` of the same shape: a bare bvar is assigned (the first value stays) and applications with
the same head constant are read argument by argument; where the shapes differ nothing is read.
`bare` for the instances inside the instances of a product (`Prod.normedAddCommGroup X Y iX iY`:
the components' instances, which the engine's context may not be able to synthesize). -/
partial def readArgs (n : Nat) (t v : Expr) (args : Array (Option Expr)) : Array (Option Expr) :=
  match t with
  | .bvar k => if args[n - 1 - k]!.isNone then args.set! (n - 1 - k) (some v) else args
  | .app .. =>
    let same := match t.getAppFn, v.getAppFn with
      | .const a _, .const b _ => a == b
      | _, _ => false
    if same && t.getAppNumArgs == v.getAppNumArgs then
      (t.getAppArgs.zip v.getAppArgs).foldl (fun a (ta, va) => readArgs n ta va a) args
    else args
  | _ => args

/-- The same for the `simple` rule `r` on the projection chain `chain` of `x` (`Node.chain`, from the
variable outward): the rule at the component, wrapped along the chain from the component outward
with the relation's restriction lemmas (`restrictRule`; `fun xy => g xy.1` with `g` the wrap before).
The structure's parameters at each level are read off the type of the chain's prefix, and the
instances of the other fields off the engine's domain prefix by the lemmas' conclusions (`readArgs`, descending the
chain by the premises' prefixes), else synthesized at the engine's `K` (the rule's may be a
placeholder). The result is a one-slot rule over three synthetic arguments (the chain node's
function, output and proof): its theorem is the wrapped proof under a lambda that ignores them,
its function the outermost lemma's, and its output the lemmas' outputs beta-reduced at `x` with the
chain's term replaced by the primal of the slot's output (so that the emitter reads the chain
node's atom and binds no second projection, and the proof side names it `qv.1`); the slot's prefix
is the rule's at the engine's domain (`atDomain`). -/
def restrictPieces (r : Rule) (us : List Level) (vars : Array Expr) (chain : Array Name) :
    FwdM (Tmpl × Array Expr × Array (Nat × Nat × Nat) × Sides × Array Slot) := do
  let c ← read
  let ts ← getTmpl r us
  let (sargs, done) ← sideVars (← sidesOf r us)
    (r.args.map fun | .var k => vars[k]! | _ => default)
  let (fs, f's, hs) := (ts.fn.instantiateRev sargs, ts.out.instantiateRev sargs,
    ← mkAppNS ts.thm sargs)
  let pre₀ ← instantiateRevS ts.pre sargs
  let rules ← chain.mapM fun proj => do
    let some rr ← restrictRule proj | unsupported (mkConst r.thmName)
    pure rr
  let st ← getStructTable
  -- the types along the chain (`tys[k]` the type of the chain's prefix of length `k`) and the
  -- lemmas' arguments read at each level off the prefix at that type, the engine's at the root
  let mut tys := #[c.X]
  for proj in chain do
    let some C := st.fieldTypeOf? proj tys.back! | unsupported tys.back!
    tys := tys.push C
  let mut reads : Array (Array (Option Expr)) := #[]
  let mut P := c.goalPre
  for j in [0:chain.size] do
    let rr := rules[j]!
    let args := readArgs rr.rule.numArgs rr.rule.pre P (Array.replicate rr.rule.numArgs none)
    reads := reads.push args
    P := rr.pg.instantiateRev (args.map (·.getD default))
  -- the wraps, from the component outward; in the output `f'` the rule's output stays the
  -- variable `gv` until the wraps are beta-reduced (`f'h`, with the rule's output, is the proof's)
  let (gv, gF, g'F, hgF) := (← newVar, ← newVar, ← newVar, ← newVar)
  let mut (f, f', f'h, h, pre) := (fs, gv, f's, hs, pre₀)
  for k in [0:chain.size] do
    let j := chain.size - 1 - k
    let rr := rules[j]!
    let (args, ls) := bare rr.rule.numArgs #[(rr.pg, pre)]
    let mut args := args.set! rr.g (some f) |>.set! rr.g' (some f') |>.set! rr.hg (some h)
    args := readArgs rr.rule.numArgs rr.dom tys[j]! args
    let types ← argTypes rr.rule
    let us ← levelsFromArgs rr.rule ls types args
    let t ← getTmpl rr.rule us
    let synthArgs := (args.set! rr.K (some (c.goalPre.getArg! 0))
      |>.set! rr.instK (some (c.goalPre.getArg! 1))).map (·.getD default)
    for q in [0:rr.rule.numArgs] do
      if args[q]!.isSome then continue
      if let some a := reads[j]![q]! then
        args := args.set! q (some a)
        continue
      let ty := (types[q]!.instantiateLevelParams rr.rule.levelParams us).instantiateRev synthArgs
      args := args.set! q (some (← synthInst (← shareCommon ty)))
    let args' := args.map (·.getD default)
    let argsh := args'.set! rr.g' f'h
    f := t.fn.instantiateRev args'
    f' := t.out.instantiateRev args'
    f'h := t.out.instantiateRev argsh
    h := mkAppN t.thm argsh
    pre ← instantiateRevS t.pre args'
  -- the output at `x`: the wraps beta-reduced, the chain's term the primal of the slot's output,
  -- the rule's output put back
  let body ← Core.betaReduce (mkApp f' c.x)
  let primal := Expr.proj ``Prod 0 (mkApp g'F c.x)
  let body := (body.replace fun e => if isChainTerm c.x e chain then some primal else none)
    |>.replaceFVar gv f's
  let «out» := Expr.lam `x c.X (body.abstract #[gF, g'F, hgF, c.x]) .default
  -- the slot: the chain node, of the rule's domain at the engine's domain
  let gPre ← getPre (← atDomain pre₀)
  let thm := Expr.lam `g gPre.fT (.lam `g' gPre.f'T
    (.lam `hg (mkApp2 gPre.pre (.bvar 1) (.bvar 0)) h .default) .default) .default
  return ({ thm, pre, fn := f, «out» }, #[default, default, default], #[(0, 1, 2)], { done },
    #[← Slot.ofPre gPre])

/-- `e = ∀ x₁ … xₙ, b` at `args` (`n = args.size`), without reducing: `b[args]`. -/
def instForall (e : Expr) (args : Array Expr) : Expr := Id.run do
  let mut b := e
  for _ in [0:args.size] do b := b.bindingBody!
  return b.instantiateRev args

/-- The lens of the disjoint projection chains `chains` (each from the variable outward) of a
variable of type `X` (`HasRevFDerivUpdate.Lens`), as a proof term built from `Lens.self`, the steps
`Lens.step.<proj>` and `pair` (the disjointness of `pair` by `rfl`: the projections of the
constructors reduce), with its `get` and `set` read off its type: `get x` the chains' terms as a
right-nested tuple in the order of `chains`. `K`, `instK` the scalar and its instance. -/
def lensOfChains (K instK X : Expr) (chains : Array (Array Name)) : MetaM (Expr × Expr × Expr) := do
  let st ← getStructTable
  let rec ofChain (X : Expr) : List Name → MetaM Expr
    | [] => mkAppOptM `NumLeanAD.Lens.self #[K, instK, X, none, none, none, none]
    | proj :: rest => do
      let X ← whnfR X
      let some C := st.fieldTypeOf? proj X
        | throwError "data_synth: a lens through{indentExpr X}"
      let inner ← ofChain C rest
      -- the step at `inner`, at the structure's type `X`: `Lens K (fun s : X => g s.f) (…)`
      let some lem ← findStructLemma? `NumLeanAD.Lens.step proj
        | throwError "data_synth: no lens step of {proj}"
      let c ← mkConstWithFreshMVarLevels lem
      let (mvs, bis, concl) ← forallMetaTelescope (← inferType c)
      let innerTy ← inferType inner
      let some h ← mvs.findM? fun m => do
          let t ← inferType m
          return t.isAppOf `NumLeanAD.Lens
        | throwError "data_synth: the lens step of {proj} takes no lens"
      unless ← isDefEq (← inferType h) innerTy do
        throwError "data_synth: the lens step of {proj} at{indentExpr innerTy}"
      h.mvarId!.assign inner
      unless ← isDefEq (concl.getArg! 2) X do
        throwError "data_synth: the lens step of {proj} at{indentExpr X}"
      for m in mvs, bi in bis do
        if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
          m.mvarId!.assign (← synthInstance (← inferType m))
      instantiateMVars (mkAppN c mvs)
  let parts (h : Expr) : MetaM (Expr × Expr) := do
    let ty ← whnfR (← inferType h)
    let args := ty.getAppArgs
    return (args[args.size - 2]!, args[args.size - 1]!)
  let ls ← chains.mapM fun ch => ofChain X ch.toList
  let mut h := ls.back!
  for k in [1:ls.size] do
    let h₁ := ls[ls.size - 1 - k]!
    let (g₁, _) ← parts h₁
    let (_, s₂) ← parts h
    let X₂ := (← inferType (← parts h).1).bindingBody!
    let hd ← withLocalDeclD `b X₂ fun b => withLocalDeclD `x X fun x => do
      mkLambdaFVars #[b, x] (← mkEqRefl (← Core.betaReduce (mkApp g₁ x)))
    let _ := s₂
    h ← mkAppM `NumLeanAD.Lens.pair #[h₁, h, hd]
  let (get, set) ← parts h
  return (h, get, set)

/-- The universe levels of the constant `n` from the values of some of its binders of type
`Type u` (binder index, value): `u` is the value's universe. -/
def constLevels (n : Name) (binders : Array (Nat × Expr)) : MetaM (List Level) := do
  let ci ← getConstInfo n
  let mut ty := ci.type
  let mut tys : Array Expr := #[]
  while ty.isForall do
    tys := tys.push ty.bindingDomain!
    ty := ty.bindingBody!
  let mut m : Std.HashMap Name Level := {}
  for (i, v) in binders do
    match tys[i]! with
    | .sort (.succ (.param u)) => m := m.insert u (← getDecLevel v)
    | t => throwError "data_synth: constLevels: binder {i} of {n} is{indentExpr t}"
  return ci.levelParams.map (m.getD · .zero)

/-- The pieces of a `simple` rule over a tuple (`HasRevFDerivUpdate` of `fun p => foo.uncurried …
p`) applied at the disjoint projection chains `chains` of `x` through their lens: one
`HasRevFDerivUpdate.restrictLens`, the output's `get x` the primal of the slot's output (the tuple's
node), as `restrictPieces` does for one chain. The lemma is applied by `mkAppN` (the template is
over placeholders: the kernel checks the instance), the lens's laws at the engine's domain. -/
def lensPieces (r : Rule) (us : List Level) (vars : Array Expr) (chains : Array (Array Name)) :
    FwdM (Tmpl × Array Expr × Array (Nat × Nat × Nat) × Sides × Array Slot) := do
  let c ← read
  let ts ← getTmpl r us
  let (sargs, done) ← sideVars (← sidesOf r us)
    (r.args.map fun | .var k => vars[k]! | _ => default)
  let (fs, f's, hs) := (ts.fn.instantiateRev sargs, ts.out.instantiateRev sargs,
    ← mkAppNS ts.thm sargs)
  let pre₀ ← instantiateRevS ts.pre sargs
  let (gv, gF, g'F, hgF) := (← newVar, ← newVar, ← newVar, ← newVar)
  let (h, body, pre, f) ← inCtx do
    let (ds, ps) := (c.goalPre.getAppArgs, pre₀.getAppArgs)
    let (hL, get, set) ← lensOfChains ds[0]! ds[1]! c.X chains
    let n := `NumLeanAD.HasRevFDerivUpdate.restrictLens
    -- the relation's prefix is `K`, its instance, then the domain and the codomain, each with its four
    -- instances; the lemma's binders are `K X Z X₁`: the rule's codomain `Z`, its domain `X₁`
    let lvls ← constLevels n #[(0, ds[0]!), (2, ds[2]!), (7, ps[7]!), (12, ps[2]!)]
    let lem := Expr.const n lvls
    let args (g' hg : Expr) : Array Expr :=
      ds.extract 0 7 ++ ps.extract 7 12 ++ ps.extract 2 7 ++ #[get, set, hL, fs, g', hg]
    let h := mkAppN lem (args f's hs)
    let lty ← instantiateTypeLevelParams (← getConstInfo n).toConstantVal lvls
    -- the conclusion with the rule's output the variable `gv`, beta-reduced at `x`, `get x` the
    -- primal of the slot's output, then the rule's output put back
    let concl := instForall lty (args gv default)
    let concl' := instForall lty (args f's hs)
    let b ← Core.betaReduce (mkApp concl.appArg! c.x)
    let getX ← Core.betaReduce (mkApp get c.x)
    let primal := Expr.proj ``Prod 0 (mkApp g'F c.x)
    let b := b.replace fun e => if e == getX then some primal else none
    return (h, b, concl'.appFn!.appFn!, concl'.appFn!.appArg!)
  let body := body.replaceFVar gv f's
  let outT := Expr.lam `x c.X (body.abstract #[gF, g'F, hgF, c.x]) .default
  let pre ← shareCommon pre
  let gPre ← getPre (← atDomain pre₀)
  let thm := Expr.lam `g gPre.fT (.lam `g' gPre.f'T
    (.lam `hg (mkApp2 gPre.pre (.bvar 1) (.bvar 0)) h .default) .default) .default
  return ({ thm, pre, fn := f, «out» := outT }, #[default, default, default], #[(0, 1, 2)],
    { done }, #[← Slot.ofPre gPre])

/-- The placeholders of the rule's split (`ArgSource.split`), in the order of `splitParts`. -/
def splitPlaceholders (r : Rule) (phs : Array Expr) : Array Expr :=
  (Array.range splitParts.size).filterMap fun k =>
    (r.args.findIdx? fun | .split _ q => q == k | _ => false).map (phs[·]!)

/-- The template of the rule `r` at the levels `us` under `mode` (through the `comp` rule, or
restricted to a component), built once per run on placeholders and abstracted over them. -/
def mkInstTmpl (r : Rule) (us : List Level) (mode : InstMode) : FwdM InstTmpl := do
  let c ← read
  let key := (mode.name r, us, (⟨c.goalPre⟩ : ExprPtr))
  if let some t := (← get).instTmpls[key]? then return t
  let lctx := (← get).lctx
  let (vars, phs, types) ← varPlaceholders r us
  let (tmpl, args, slots, sides, infos) ← match mode with
    | .direct => rulePieces r us vars phs types
    | .comp => compPieces r us vars
    | .restrict chain => restrictPieces r us vars chain
    | .lens chains => lensPieces r us vars chains
  -- the side conditions over the variables alone (the slots' arguments are placeholders yet)
  let (args, sides, vars, preSides) ← do
    let mut (args, pos, vs, ps) := (args, #[], vars, #[])
    for (j, t) in sides.pos do
      let ty ← instantiateRevS t args
      if (ty.find? (·.isConstOf `_inhabitedExprDummy)).isSome then
        pos := pos.push (j, t)
      else
        let sv ← newVar
        modify fun s => { s with lctx := s.lctx.mkLocalDecl sv.fvarId! `s ty }
        ps := ps.push (ty.abstract vs)
        args := args.set! j sv
        vs := vs.push sv
    pure (args, { sides with pos }, vs, ps)
  let (pre, outBody, outBodyE, congA, congB) ← mkInstCore tmpl args slots infos
  -- likewise the side conditions a mode has placed already (`comp`, `restrict`) that the prefix reads
  let (sides, vars, preSides) := Id.run do
    let mut (done, vs, ps) := (#[], vars, preSides)
    for (sv, ty) in sides.done do
      if pre.pre.containsFVar sv.fvarId! then
        ps := ps.push (ty.abstract vs)
        vs := vs.push sv
      else done := done.push (sv, ty)
    return ({ sides with done }, vs, ps)
  let (inputs, pieces, sideTypes) ←
    nodePieces tmpl args slots infos sides pre outBody outBodyE congA congB (splitPlaceholders r phs)
  modify fun s => { s with lctx }
  -- plain terms (kernel-only and the emitter's input): not hash-consed, see `instBeta`
  let pack (es : Array Expr) (xs : Array Expr) : Expr := (mkAppN (.sort .zero) es).abstract xs
  -- the inputs are the slots' fields, the sides' placeholders, then `F`, `F'`, `y`, `S`
  let sideScope := vars ++ inputs.extract 0 (inputs.size - 4)
  let t : InstTmpl := {
    instPack := pack #[pre.pre, pre.fT, pre.f'T, pre.Y, pre.P, pre.eqY, pre.eqP, pre.preT.ty,
      pre.insts] vars
    nodePack := pack pieces (vars ++ inputs ++ c.xs)
    numSlots := slots.size, slotBinders := infos.map (·.Ts.size)
    hasFam := infos.any fun i => i.Ts.size > 0 || i.packed
    sides := sideTypes.map (·.abstract sideScope)
    preSides
    uY := pre.uY, uP := pre.uP, uβ := pre.preT.lvl }
  modify fun s => { s with instTmpls := s.instTmpls.insert key t }
  return t

/-- The instance of the template `t` at the values `vars`, cached by `key`. -/
def instantiateInst (key : Name × Array Expr) (t : InstTmpl) (vars : Array Expr) :
    FwdM RuleInst := do
  let mut vars := vars
  for ty in t.preSides do
    vars := vars.push (← dischargeSide (ty.instantiateRev vars) key.1)
  -- plain instantiation (see `applyInst`); the codomain, by whose pointer `canon` finds the
  -- prefix, is a variable's value and keeps its pointer
  let ps := (t.instPack.instantiateRev vars).getAppArgs
  let pre ← canon {
    pre := ps[0]!, fT := ps[1]!, f'T := ps[2]!, Y := ps[3]!, P := ps[4]!, uY := t.uY, uP := t.uP
    eqY := ps[5]!, eqP := ps[6]!, preT := { e := ps[0]!, ty := ps[7]!, lvl := t.uβ }
    insts := ps[8]! }
  let i : RuleInst := { key, tmpl := t, vars, pre }
  modify fun s => { s with insts := s.insts.insert key i }
  return i

/-- The rule `r` at the match `res` under `mode`: `fn` or `simple` at `x` as it is; the `comp` rule
with the `simple` rule `r` for `f`, the slot `g`; or `r` restricted to the component of `x` that a
projection chain selects, the slot the chain's node (`restrictPieces`). -/
def ruleInst (r : Rule) (res : MatchUnifyResult) (mode : InstMode := .direct) : FwdM RuleInst := do
  let vars := res.args.extract 0 r.numVars
  let key := (mode.name r, vars.push (← read).goalPre)
  if let some i := (← get).insts[key]? then return i
  instantiateInst key (← mkInstTmpl r (res.us.take r.levelParams.length) mode) vars

/-- A new node for the open term `v` in atom form: the instance `i` with the slots `ns`; `S` is `v`
as a function of the atoms of the slots; `chain` is the node's projection chain (`Node.chain`). -/
def applyInst (i : RuleInst) (ns : Array Node) (v S : Expr) (chain : Option (Array Name) := none)
    (splitVals : Array Expr := #[]) : FwdM Node := do
  let pre := i.pre
  -- the heads and, inside a scope, their applications to the parameters (the node's fields)
  let ((F, Fa), (F', F'a), (y, ya)) := (← newFam .decls, ← newFam .decls, ← newFam .eqA)
  let inputs := ns.foldl (init := i.vars) fun as n =>
    as ++ #[n.F, n.F', n.h, n.Fx, n.atom, n.e, n.F'xdx, n.qv, n.e', n.p]
  let inputs := inputs ++ splitVals
  -- the side conditions on the node's inputs (each over the proofs of the ones before)
  let m := i.tmpl.sides.size
  let mut proofs : Array Expr := #[]
  for t in i.tmpl.sides do
    let ty := t.instantiateRev (inputs ++ proofs ++ Array.replicate (m - proofs.size) (.sort .zero))
    proofs := proofs.push (← dischargeSide ty i.key.1)
  -- plain instantiation: these terms are only closed, never matched or memoized, and the closing
  -- pass hash-conses them once
  let c ← read
  let ps := (i.tmpl.nodePack.instantiateRev
    (inputs ++ proofs ++ #[Fa, F'a, ya, S] ++ c.xs)).getAppArgs
  let (Fx, F'xdx) := (ps[3]!, ps[4]!)
  -- the output: the raw body over the slots' `p` (`ps[8]`, their tuples, which the emitter knows
  -- by pointer) through the smart constructor; the proof side has it over their `qv` (`ps[7]`)
  -- and names it `qv`
  let raw := ps[7]!
  let body := ps[8]!
  let eB := if i.tmpl.numSlots == 0 then mkApp ps[6]! raw else ps[6]!
  let (p, qv, bs, bsB, e'v, D) ← if c.xs.size == 2 || !c.normalize then
      let (p, bs, eqs?) ← emitNode i ns pre.P body
      let qv ← if c.normalize then newVar else pure p
      let st ← getStructTable
      let bsB := if c.normalize then
          bs ++ (eqs?.elim #[] fun e => e.twins ++ e.eqs) |>.push (bind qv `q pre.P (nameOut st p ns))
        else bs
      pure (p, qv, bs, bsB, eqOut pre F'xdx raw qv eB eqs?, default)
    else
      let (p, a, bs, eqs?) ← emitOutRev pre body
      let (qv, D, bsB, e'v) ← outputRev pre F'xdx raw a eB ns bs eqs?
      pure (p, qv, bs, bsB, e'v, D)
  pushFam .decls F `F pre.fT ps[0]!
  pushFam .decls F' `F' pre.f'T ps[1]!
  let h ← newDecl .decls `h (← mkAppS₂ pre.pre Fa F'a) ps[2]! true
  pushFam .eqA y `y pre.Y v
  let e ← newDecl .eqA `e (← mkAppS₂ pre.eqY Fx ya) ps[5]! true
  -- inside a scope, `B`'s copy of the bindings and what refers to them are families
  let (bsB, es) ← renameB bsB #[qv, e'v, D]
  let (qv, e'v, D) := (es[0]!, es[1]!, es[2]!)
  modify fun s => { s with
    lctx := s.lctx.mkLocalDecl y.fvarId! `y (closeOver (c.scope.forTele .eqA) pre.Y false)
    outs := s.outs ++ bs, eqB := s.eqB ++ bsB }
  let e' ← newDecl .eqB `e (← mkAppS₂ pre.eqP F'xdx qv) e'v true
  addNode { atom := ya, p, qv, F := Fa, F' := F'a, h, Fx, e, F'xdx, e', pre, slot := ya, D, chain }
    v

/-- Whether `f` is one of the engine's variables (`varBase.k`). A variable of the caller's context
is never one, even when a `const` leaf of another domain or scope registered it as its atom
(`addNode` stores a leaf by its term): it stays a constant everywhere. -/
def isEngineVar (f : FVarId) : FwdM Bool := do
  let base := (← read).varBase
  return match f.name with
    | .num p _ => p == base
    | _ => false

/-- Whether the open term `e` mentions an atom or a family (then it depends on `x`), by a
traversal cached by pointer: the decision under a scope, where `getMaxFVar?` gives a parameter. -/
partial def dependsX (e : Expr) : FwdM Bool := do
  unless e.hasFVar do return false
  if let some b := (← get).dependsX[(⟨e⟩ : ExprPtr)]? then return b
  let r ← match e with
    | .fvar f =>
      let s ← get
      pure ((s.atoms.contains f || s.families.contains f) && (← isEngineVar f))
    | .app f a => dependsX f <||> dependsX a
    | .lam _ t b _ | .forallE _ t b _ => dependsX t <||> dependsX b
    | .letE _ t v b _ => dependsX t <||> dependsX v <||> dependsX b
    | .mdata _ e | .proj _ _ e => dependsX e
    | _ => pure false
  modify fun s => { s with dependsX := s.dependsX.insert ⟨e⟩ r }
  return r

/-- Whether the open term `e` does not depend on `x`: its maximal free variable is the caller's;
when it is a scope's parameter, `dependsX` decides. -/
def isConst (e : Expr) : FwdM Bool := do
  if !e.hasFVar then return true
  let some m ← inCtx (getMaxFVar? e) | return true
  let s ← get
  if s.atoms.contains m || s.families.contains m then return !(← isEngineVar m)
  if s.params.contains m then return !(← dependsX e)
  return true

/-! ## Scopes: premises under binders -/

/-- `α × β` and its `Prod.mk` head, shared, at the levels of `α` and `β`. -/
def mkProd (α β : Expr) : FwdM (Expr × Expr) := do
  let (some u, some v) := ((← Sym.getLevel α).dec, (← Sym.getLevel β).dec) | unsupported α
  return (← mkAppNS (← mkConstS ``Prod [u, v]) #[α, β],
    ← mkAppNS (← mkConstS ``Prod.mk [u, v]) #[α, β])

/-- `Prod.fst`/`Prod.snd` (`i = 0`/`1`) of `e : α × β`, a shared open term. -/
def mkProj (α β e : Expr) (i : Nat) : FwdM Expr := do
  let (some u, some v) := ((← Sym.getLevel α).dec, (← Sym.getLevel β).dec) | unsupported α
  mkAppNS (← mkConstS (if i == 0 then ``Prod.fst else ``Prod.snd) [u, v]) #[α, β, e]

/-- Runs `k` under the binders `bs` (names, types and kinds, each type under the previous binders
as loose bvars): their parameters are fresh variables declared in the context, the scope is pushed
with them, the bindings of `f'` go to a fresh `outs` (the child's program), and `k` gets the
scope. Returns `k`'s result and the child's bindings; the engine's `outs` are restored. -/
def withScope (bs : Array (Name × Expr × ParamKind)) (k : Scope → FwdM α) (ownDomain := false) :
    FwdM (α × Array Binder) := do
  let c ← read
  -- a scope with a domain of its own (a packed slot) reads no value of an enclosing one: its
  -- body's variable is its own `xa`, so its families are over the function parameters and `xa`
  let mut params := if ownDomain then c.scope.params.filter (·.2.2.2 == .fn) else c.scope.params
  let mut own : Array Expr := #[]
  for (n, T, kind) in bs do
    let p ← newVar
    let T := T.instantiateRev own
    modify fun s => { s with
      lctx := s.lctx.mkLocalDecl p.fvarId! n T, params := s.params.insert p.fvarId! }
    params := params.push (p, n, T, kind)
    own := own.push p
  let id ← modifyGet fun s => (s.nextScope, { s with
    nextScope := s.nextScope + 1, stats.scopes := s.stats.scopes + 1 })
  let sc : Scope := { id, params, own := bs.size }
  -- (nor is a node of an enclosing scope reused there: its equations read the enclosing variable)
  let (outs, active) ← modifyGet fun s => ((s.outs, s.activeScopes), { s with
    outs := #[], activeScopes := if ownDomain then #[id] else s.activeScopes.push id })
  let r ← withReader (fun c => { c with scope := sc }) (k sc)
  let childOuts ← modifyGet fun s => (s.outs, { s with outs, activeScopes := active })
  return (r, childOuts)

/-- Whether the field `e` of the node `n` is the application of a family head to the parameters
`ps` of the scope `sc` (a node created in `sc`). -/
def isFamApp (sc : Scope) (n : Node) (e : Expr) (ps : Array (Expr × Name × Expr)) : Bool :=
  n.scope == sc.id && e.getAppFn.isFVar && e.getAppNumArgs == ps.size
    && (e.getAppArgs.zip ps).all fun (a, p, _, _) => a == p

/-- The field `e` of the child node `n` of the scope `sc`, a declaration of the telescope `tele`,
as a family over `sc`'s own parameters of `tele`, in the enclosing scope: the head of the applied
field (applied to the enclosing parameters) for a node of `sc`, `fun ps => e` for a node of an
enclosing scope (the body `fun i => x`). -/
def famOf (sc : Scope) (n : Node) (tele : Tele) (e : Expr) : Expr :=
  if isFamApp sc n e (sc.forTele tele) then e.getBoundedAppFn (sc.ownFor tele).size
  else closeOver (sc.ownFor tele) e

/-- The forced pullback of a binder slot's child (reverse mode, `forceFam`): the tape as the lambda
`fun dz dx => let …; r` (data), and the families `tape` and `t` of `B` applied to the scope's
parameters. -/
structure FamTape where
  (lam tapeF tF qv e' : Expr)

/-- The scope's parameters as lambda binders. -/
def lamsOf (ps : Array (Expr × Name × Expr)) : Array Binder :=
  ps.map fun (p, n, T) => { fvarId := p.fvarId!, name := n, type := T }

/-- Reverse mode: the pullback of the child `child` (the root of a binder slot's body) forced inside
its scope, as `forceChain` forces the body root: its closure replayed under fresh binders `dz dx`
for its parameters, with the tier on and the primal atoms declared, in its own `withTwins`. Data:
the tape closed as `fun dz dx => let …; r`, the second component of the child's program
(`famOut`). Proof side, families of `B` over the scope's parameters: `tape := fun dz dx => <the
tape, the child's bindings renamed>` and `t : ∀ dz dx, Prod.snd qv dz dx = tape dz dx := fun dz
dx => let <tape, twins, Hs>; Eq.trans (congrArg (fun F => F dz dx) (Eq.refl D)) s`, as `cotangent`
builds the body root's `t` (`s` the twins' proof, or `Eq.refl`; the kernel identifies `D dz dx` with
the twin's output, the families opaque, by beta and zeta); then the child's output with the tape
for its pullback, `qv' := (qv.1, tape)`, and `e' : F' xa = qv'` by `t` under `funext`. The family
of the slot is `qv'`, so a term that reads its pullback is identified by the kernel with the replay
of the tape, whether a rewrite fired in the tape or not (`0 + dy`, the cotangent of a `let`). -/
def forceFam (child : Node) : FwdM FamTape := do
  let c ← read
  let s ← get
  let cp := child.pre
  let some (.ctor _ #[_, clo@(.closure ps _ env)] _) := s.pairs[(⟨child.p⟩ : ExprPtr)]?
    | unsupported child.p
  let pairs ← modifyGet fun s => (s.pairs, { s with pairs := {} })
  let t0 ← IO.monoNanosNow
  let ((lams, r, bs, eqs?), es) ← (show EmitM _ from do
      let (lams, _) ← lamBinders ps env
      let (_, r, bs, eqs?) ← withTwins (pure c.X) do
        let v ← applyClosure `dx c.X clo (lams.map fun b => .atom (.fvar b.fvarId))
        return (v, ← v.toExpr)
      return (lams, r, bs, eqs?)).run {
        varBase := c.varBase, nextVar := s.nextVar, pairs, simp? := c.simp?
        lctx? := c.simp?.map fun _ => s.lctx }
  let t1 ← IO.monoNanosNow
  modify fun s => { s with
    nextVar := es.nextVar, pairs := es.pairs, lctx := es.lctx?.getD s.lctx
    stats.emitNanos := s.stats.emitNanos + (t1 - t0)
    stats.emitVisits := s.stats.emitVisits + es.visits
    stats.rewrites := s.stats.rewrites + es.rewrites }
  unless lams.size == 2 do unsupported child.p
  let lam ← closeTelescope (lams ++ bs) r (share := false) (dropUnused := true)
  -- `B`: the child's bindings are families (`renames`); the tape's own binders stay local
  let renB (b : Binder) : FwdM Binder :=
    return { b with type := ← rename b.type, value? := ← b.value?.mapM rename }
  let (bsR, rR) := (← bs.mapM renB, ← rename r)
  let X := c.X
  let uX ← inCtx (Sym.getLevel X)
  let fa (body : Expr) : Expr :=
    lams.foldr (init := body) fun b t => .forallE b.name b.type t .default
  let tapeF ← newDecl .eqB `tape (fa X) (← closeTelescope (lams ++ bsR) rR (share := false))
  let (PbT, Y) := (cp.P.getArg! 1, cp.Y)
  let uPb ← inCtx (Sym.getLevel PbT)
  let snd := mkApp3 (mkConst ``Prod.snd cp.P.getAppFn.constLevels!) Y PbT child.qv
  let (dz, dx) := (Expr.fvar lams[0]!.fvarId, Expr.fvar lams[1]!.fvarId)
  let (lhsQ, lhsD) := (mkApp2 snd dz dx, mkApp2 child.D dz dx)
  let br := congrAt uPb uX PbT X snd child.D (.lam `F PbT (mkApp2 (.bvar 0) dz dx) .default)
    (reflAt uPb PbT child.D)
  let (es, sAt) ← match eqs? with
    | none => pure (#[], reflAt uX X rR)
    | some e =>
      let (tw, eq) := (← e.twins.mapM renB, ← e.eqs.mapM renB)
      let (praw, proof) := (← rename e.praw, ← rename e.proof)
      pure (tw ++ eq, transAt uX X lhsD praw rR (reflAt uX X praw) proof)
  let tv := transAt uX X lhsQ lhsD rR br sAt
  let tBody ← closeTelescope (lams ++ bsR ++ es) tv (share := false)
  let tT := fa (eqAt uX X (mkApp2 snd (.bvar 1) (.bvar 0)) (mkApp2 tapeF (.bvar 1) (.bvar 0)))
  let tF ← newDecl .eqB `t tT tBody true
  -- the child's output with the tape for its pullback: `qv' := (qv.1, tape)` and `F' xa = qv'`, so
  -- that whatever reads the family's pullback is identified with the replay of the tape by the
  -- kernel, a rewrite in the tape (`0 + dy`) or not
  let lv := cp.P.getAppFn.constLevels!
  let fst := mkApp3 (mkConst ``Prod.fst lv) Y PbT child.qv
  let mk := child.p.appFn!.appFn!
  let pair := mkApp2 mk fst tapeF
  let hPb ← funextOver (lams.map fun b => (.fvar b.fvarId, b.name, b.type)) X uX snd tapeF tF
  let cong := congrAt uPb cp.uP PbT cp.P snd tapeF (.lam `D PbT (mkApp2 mk fst (.bvar 0)) .default) hPb
  let qv ← newDecl .eqB `q cp.P pair
  let e' ← newDecl .eqB `e (eqAt cp.uP cp.P child.F'xdx qv)
    (transAt cp.uP cp.P child.F'xdx child.qv qv child.e' cong) true
  return { lam, tapeF, tF, qv, e' }

/-- The family `qvf : ∀ is, P` of the child's `qv` over the scope `sc`'s own parameters (its head
applied to the enclosing parameters for a node of `sc`, else a new family in `B`), and the data
output of the family: with normalization `qvf` itself, the closure of the child's program
`fun ps => let outs; p` over all the active parameters being registered in the emitter's `pairs`
under the head of `qvf` (an application `qvf is` replays it; in reverse mode `p`'s pullback is the
forced tape `ft.lam`); in raw mode
the program over the own parameters (the bindings `childOuts` are raw). -/
def famOut (sc : Scope) (child : Node) (childOuts : Array Binder) (ft? : Option FamTape) :
    FwdM (Expr × Expr) := do
  let c ← read
  let cp := child.pre
  let own := sc.ownFor .eqB
  let (qvHead, qvf) ← if isFamApp sc child child.qv (sc.forTele .eqB) then
      pure (child.qv.getAppFn, child.qv.getBoundedAppFn own.size)
    else
      let a ← newDecl .eqB `q (closeOver own cp.P false) (closeOver own child.qv)
      pure (a.getAppFn, a)
  if c.normalize then
    let pOut := match ft? with
      | some ft => mkApp2 child.p.appFn!.appFn! (child.p.getArg! 2) ft.lam
      | none => child.p
    let prog ← closeTelescope (lamsOf (sc.forTele .eqB) ++ childOuts) pOut (share := false)
      (dropUnused := true)
    let (ps, body) := lamTelescope prog
    modify fun s => { s with pairs := s.pairs.insert ⟨qvHead⟩ (.closure ps body #[]) }
    return (qvf, qvf)
  else
    return (qvf, ← closeTelescope (lamsOf own ++ childOuts) child.p (share := false))

/-- The *family node* of the child `child`, the root of a binder slot's body visited in the scope
`sc` with the bindings `childOuts`: the node the slot stands for, whose fields are the families of
the child's over `sc`'s own parameters (`famOf`): `F : ∀ is, X → Y`, `F' : ∀ is, X → X → P`,
`h : ∀ is, R K (F is) (F' is)`, the atom `y : ∀ is, Y`, `Fx := fun is => F is x`,
`e : Fx = y := funext eᵢ`, `F'xdx := fun is => F' is x dx`, `qv` and `p` from `famOut` and
`e' : F'xdx = qv := funext e'ᵢ`, so that the rule's congruences need no new lemma and its template
takes the families as the slot's inputs. The key entry has the atom at the type `∀ is, Y`. -/
def famNode (sc : Scope) (child : Node) (childOuts : Array Binder) (ft? : Option FamTape := none) :
    FwdM Node := do
  let cp := child.pre
  let fam := famOf sc child
  let child := ft?.elim child fun ft => { child with qv := ft.qv, e' := ft.e' }
  let (qv, p) ← famOut sc child childOuts ft?
  let (atom, Fx, F'xdx) := (fam .eqA child.atom, fam .eqA child.Fx, fam .eqB child.F'xdx)
  let e ← funextOver (sc.ownFor .eqA) cp.Y cp.uY Fx atom (fam .eqA child.e)
  let e' ← funextOver (sc.ownFor .eqB) cp.P cp.uP F'xdx qv (fam .eqB child.e')
  let Y := closeOver (sc.ownFor .eqA) cp.Y false
  let slot ← share (mkSlotCore { e := atom, ty := Y, lvl := ← inCtx (Sym.getLevel Y) } cp.preT
    cp.insts)
  let scope := (← read).scope.id
  return {
    atom, p, qv, F := fam .decls child.F, F' := fam .decls child.F', h := fam .decls child.h, Fx, e
    F'xdx, e', pre := cp, slot, scope }

/-- The right-nested tuple of `vs` with its type (`Unit` for none), each value's type given. -/
def mkTuple (vs tys : Array Expr) : FwdM (Expr × Expr) := do
  if vs.isEmpty then return (mkConst ``Unit, mkConst ``Unit.unit)
  let mut (τ, t) := (tys.back!, vs.back!)
  for k in [1:vs.size] do
    let j := vs.size - 1 - k
    let (P, mk) ← mkProd tys[j]! τ
    t := mkApp2 mk vs[j]! t
    τ := P
  return (τ, t)

/-- The components of a value `t` of the right-nested tuple over `tys` (`mkTuple`). -/
def tupleProjs (t : Expr) (tys : Array Expr) : FwdM (Array Expr) := do
  let mut ps := #[]
  let mut cur := t
  let mut rest := tys
  while rest.size > 1 do
    let (head, tail) := (rest[0]!, rest.extract 1 rest.size)
    let (τ, _) ← mkTuple (tail.map fun _ => default) tail
    ps := ps.push (← mkProj head τ cur 0)
    cur ← mkProj head τ cur 1
    rest := tail
  return if rest.isEmpty then ps else ps.push cur

/-- The family node of a *packed* slot (`packedSlot`): the child `child` is the root of the fold's
body visited in the scope `sc` over the function parameters `is` and the packed domain `xa : X × A`
(`mkXA` the pair head), with the bindings `childOuts`. The functions are the families
`F : ∀ is, X × A → A`, `F'`, `h` of `child`; the slot stands for the argument `f x : A → ∀ is, A`
of the body, so its atom is `y := fun acc is => yᵢ is (x, acc)` (bound in `A`),
`Fx := fun acc is => F is (x, acc)` and `e : Fx = y := funext (fun acc is => eᵢ is (x, acc))`;
on the output side the slot's type is the premise's output type `∀ is, X × A → (X × A →) P`, so
`F'xdx := F'`, `qv` is the family of the child's `qv` over `is xa (dxa)` (`famOut`) and
`e' := funext e'ᵢ`. The rule's output applies `qv` to pairs (`f' i (x, a) (dx, da)`), which the
emitter replays with the pairs as virtual pairs. -/
def famNodePacked (sc : Scope) (child : Node) (childOuts : Array Binder) (ft? : Option FamTape)
    (mkXA : Expr) : FwdM Node := do
  let c ← read
  let cp := child.pre
  let fam := famOf sc child
  let child := ft?.elim child fun ft => { child with qv := ft.qv, e' := ft.e' }
  let (qv, p) ← famOut sc child childOuts ft?
  -- the packed variable's second component and the child's codomain (the same type for a fold)
  let (A, Z) := (cp.fT.bindingDomain!.getArg! 1, cp.Y)
  let ownIs := sc.ownFor .decls
  let is := ownIs.map (·.1)
  let acc ← newVar
  modify fun s => { s with lctx := s.lctx.mkLocalDecl acc.fvarId! `acc A }
  let ps := #[(acc, `acc, A)] ++ ownIs
  let xacc := mkApp2 mkXA c.x acc
  let (F, F', h) := (fam .decls child.F, fam .decls child.F', fam .decls child.h)
  let Fx := closeOver ps (mkApp (mkAppN F is) xacc)
  let Yslot := closeOver ps Z false
  let yc := fam .eqA child.atom
  let y ← newDecl .eqA `y Yslot (closeOver ps (mkApp (mkAppN yc is) xacc))
  modify fun s => { s with
    lctx := s.lctx.mkLocalDecl y.getAppFn.fvarId! `y (closeOver (c.scope.forTele .eqA) Yslot false) }
  let e ← funextOver ps Z cp.uY Fx y (mkApp (mkAppN (fam .eqA child.e) is) xacc) (leaf := true)
  let F'xdx := fam .eqB child.F'xdx
  let e' ← funextOver (sc.ownFor .eqB) cp.P cp.uP F'xdx qv (fam .eqB child.e')
  let slot ← share (mkSlotCore { e := y, ty := Yslot, lvl := ← inCtx (Sym.getLevel Yslot) }
    cp.preT cp.insts)
  return { atom := y, p, qv, F, F', h, Fx, e, F'xdx, e', pre := cp, slot, scope := c.scope.id }

/-- The family node of a binder slot with a split (`binderSlot`): `child` is the root of the body
visited in the scope `sc` over the function parameters `is` and the value parameter `x'`, the
scope's own copy of the domain, so that the families are functions of it, `F : ∀ is, X → Y`, `F'`,
`h`, and the split can state them for every `x'`. The slot stands for the argument `fun is => f x is`
at the goal's variable: the atom is `fun is => yᵢ is x`, `Fx := fun is => F is x`, and `qv`, `e'` are
the child's at `x`. A rule with a split does not read `qv`. -/
def famNodeAtDomain (sc : Scope) (child : Node) (childOuts : Array Binder) (ft : FamTape) :
    FwdM Node := do
  let c ← read
  let cp := child.pre
  let fam := famOf sc child
  let child := { child with qv := ft.qv, e' := ft.e' }
  let (qvf, _) ← famOut sc child childOuts (some ft)
  let ownIs := sc.ownFor .decls
  let is := ownIs.map (·.1)
  let (F, F', h) := (fam .decls child.F, fam .decls child.F', fam .decls child.h)
  let Fx := closeOver ownIs (mkApp (mkAppN F is) c.x)
  let Yslot := closeOver ownIs cp.Y false
  let y ← newDecl .eqA `y Yslot (closeOver ownIs (mkApp (mkAppN (fam .eqA child.atom) is) c.x))
  modify fun s => { s with
    lctx := s.lctx.mkLocalDecl y.getAppFn.fvarId! `y (closeOver (c.scope.forTele .eqA) Yslot false) }
  let e ← funextOver ownIs cp.Y cp.uY Fx y (mkApp (mkAppN (fam .eqA child.e) is) c.x) (leaf := true)
  let F'xdx := closeOver ownIs (mkApp (mkAppN F' is) c.x)
  let qv := closeOver ownIs (mkApp (mkAppN qvf is) c.x)
  let e' ← funextOver ownIs cp.P cp.uP F'xdx qv (mkApp (mkAppN (fam .eqB child.e') is) c.x)
    (leaf := true)
  let slot ← share (mkSlotCore { e := y, ty := Yslot, lvl := ← inCtx (Sym.getLevel Yslot) }
    cp.preT cp.insts)
  return { atom := y, p := qv, qv, F, F', h, Fx, e, F'xdx, e', pre := cp, slot, scope := c.scope.id }

/-- The split of a slot's forced child (`TapeSplit`), after its scope `sc` closed. The scope's own
value parameter `xa` is `(x, a)` for a packed slot, the domain itself otherwise; `x` is what the
caller has at hand, so the backward pass takes it as a parameter `xp`, and a value that is `x` or a
projection chain of it (`Emit.projOf?`) is read from `xp`: an input is never a slot of the tape. The
*live values* are what the forced pullback `ft.lam` still reads, among the child's bindings and
`xa.2`, and `τ` is their tuple's type, which must not depend on the scope. Declares `fP` and `fB`
as families of the enclosing scope, registering their programs with the emitter as closures (as
`famOut` does for `qv`), so that a rule's output replays them; and `hs`, whose proof is the child's
family equation `e'`, then `t` under `funext`, the rest left to the kernel's beta and projections,
which identify `fB` at the tuple with the tape. Returns `τ`, `fP`, `fB`, `hs`. -/
def splitChild (sc : Scope) (child : Node) (childOuts : Array Binder) (ft : FamTape) (XA : Expr)
    (packed : Bool) : FwdM (Expr × Expr × Expr × Expr) := do
  let c ← read
  let cp := child.pre
  let own := sc.ownFor .eqB
  let all := sc.forTele .eqB
  let xa := own.back!.1
  let X := c.X
  let xp ← newVar
  modify fun s => { s with lctx := s.lctx.mkLocalDecl xp.fvarId! `x X }
  let st ← getStructTable
  let isRoot (e : Expr) : Bool :=
    if packed then prodProjOf? e == some (0, xa) else e == xa
  -- the bindings that are chains of `x`, as terms over `xp`
  let mut chains : Std.HashMap FVarId Expr := {}
  for b in childOuts do
    let some v := b.value? | continue
    let rec chainOf (e : Expr) : Option Expr :=
      if isRoot e then some xp
      else if let some f := e.fvarId? then chains[f]?
      else match e with
        | .app h a => if (st.projOf? e).isSome then (chainOf a).map (.app h) else none
        | .proj n i a => (chainOf a).map (.proj n i)
        | .mdata _ a => chainOf a
        | _ => none
    if let some ch := chainOf v then chains := chains.insert b.fvarId ch
  let chainFs := chains.toArray
  let lam := ft.lam.replaceFVars (chainFs.map (Expr.fvar ·.1)) (chainFs.map (·.2))
  let lam := lam.replace fun e => if isRoot e then some xp else none
  -- `xa.2`, or `xa` itself rebuilt from `xp`, is a live value
  let a' ← newVar
  let (sndXa, lam) ← if packed then do
      let A := XA.getArg! 1
      modify fun s => { s with lctx := s.lctx.mkLocalDecl a'.fvarId! `a A }
      let sndXa ← mkProj X A xa 1
      let lam := lam.replace fun e => if prodProjOf? e == some (1, xa) then some a' else none
      let (_, mk) ← mkProd X A
      pure (some (sndXa, A), lam.replaceFVar xa (mkApp2 mk xp a'))
    else pure (none, lam)
  let fvs := (collectFVars {} lam).fvarSet
  let outsLive := childOuts.filter (fvs.contains ·.fvarId)
  let hasA := fvs.contains a'.fvarId!
  let (liveVars, liveVals, tys) :=
    let (vs, as, ts) := (outsLive.map (Expr.fvar ·.fvarId), outsLive.map (Expr.fvar ·.fvarId),
      outsLive.map (·.type))
    match sndXa with
    | some (v, A) => if hasA then (#[a'] ++ vs, #[v] ++ as, #[A] ++ ts) else (vs, as, ts)
    | none => (vs, as, ts)
  let (τ, tupleD) ← mkTuple liveVals tys
  if τ.hasAnyFVar (fun f => all.any (·.1.fvarId! == f) || childOuts.any (·.fvarId == f)) then
    throwError "data_synth: the tape type depends on the fold's step{indentExpr τ}"
  let A := cp.Y
  let (Pτ, mkP) ← mkProd A τ
  let a := child.p.getArg! 2
  -- the forward pass: the child's program returning the value and the live values
  let fPT := closeOver own Pτ false
  let fP ← newDecl .decls `fP fPT (closeOver own (mkApp2 mkP (← rename a) (← rename tupleD)))
  let fPprog ← closeTelescope (lamsOf all ++ childOuts) (mkApp2 mkP a tupleD) (share := false)
    (dropUnused := true)
  let (ps, body) := lamTelescope fPprog
  modify fun s => { s with pairs := s.pairs.insert ⟨fP.getAppFn⟩ (.closure ps body #[]) }
  -- the backward pass: over the function parameters, `xp`, and the live values as the projections
  -- of the tape
  let t ← newVar
  modify fun s => { s with lctx := s.lctx.mkLocalDecl t.fvarId! `t τ }
  let lamT := lam.replaceFVars liveVars (← tupleProjs t tys)
  let xB : Expr × Name × Expr := (xp, `x, X)
  let tB : Expr × Name × Expr := (t, `t, τ)
  let PbT := cp.P.getArg! 1
  let fB ← newDecl .decls `fB
    (closeOver own.pop (.forallE `x X (.forallE `t τ PbT .default) .default) false)
    (closeOver (own.pop ++ #[xB, tB]) lamT)
  let fBprog ← closeTelescope (lamsOf (all.pop ++ #[xB, tB])) lamT (share := false)
  let (ps, body) := lamTelescope fBprog
  modify fun s => { s with pairs := s.pairs.insert ⟨fB.getAppFn⟩ (.closure ps body #[]) }
  -- the proof: `F' is xa = qv = (qv.1, qv.2) = (qv.1, tape)`
  let (uP, uPb) := (cp.uP, ← inCtx (Sym.getLevel PbT))
  let lv := cp.P.getAppFn.constLevels!
  let (snd, fst) := (mkApp3 (mkConst ``Prod.snd lv) A PbT child.qv,
    mkApp3 (mkConst ``Prod.fst lv) A PbT child.qv)
  let (dz, dx) := (← newVar, ← newVar)
  modify fun s => { s with lctx := (s.lctx.mkLocalDecl dz.fvarId! `dz A).mkLocalDecl dx.fvarId! `dx XA }
  let hPb ← funextOver #[(dz, `dz, A), (dx, `dx, XA)] XA (← inCtx (Sym.getLevel XA)) snd ft.tapeF ft.tF
  let mk := child.p.appFn!.appFn!
  let pair := mkApp2 mk fst ft.tapeF
  let cong := congrAt uPb uP PbT cp.P snd ft.tapeF (.lam `D PbT (mkApp2 mk fst (.bvar 0)) .default) hPb
  let hsV := transAt uP cp.P child.F'xdx child.qv pair child.e' cong
  let hs ← newDecl .decls `hs (closeOver own (eqAt uP cp.P child.F'xdx pair) false)
    (closeOver own hsV) true
  return (τ, fP, fB, hs)

/-- The values of the rule's split (`splitPlaceholders`' order), from its slot's `Node.split?`: the
storage and its instance come from `TapeStack τ n S` at the match, `S` an `outParam`. `none` (the
rule does not apply, and the next one is tried) when there is no instance: the tape has no storage,
a closure-valued slot for one, unless the program provides it. -/
def splitValues (r : Rule) (res : MatchUnifyResult) (ns : Array Node) : FwdM (Option (Array Expr)) := do
  let some q := r.slotSplit.findIdx? id | return some #[]
  let some (τ, fP, fB, hs) := ns[q]!.split? | unsupported r.thm
  let some instPos := r.args.findIdx? (· == .split q 2) | unsupported r.thm
  let us := res.us.take r.levelParams.length
  let types := binderTypes r.type r.numArgs
  let (S, inst?) ← inCtx do
    let S ← mkFreshExprMVar (← Meta.inferType τ)
    let vals := (r.args.extract 0 instPos).map fun
      | .var k => res.args[k]!
      | .split _ 0 => τ
      | .split _ 1 => S
      | _ => default
    let ty := (types[instPos]!.instantiateLevelParams r.levelParams us).instantiateRev vals
    let inst? ← Meta.synthInstance? ty
    return (← instantiateMVars S, inst?)
  let some inst := inst? | do
    modify fun s => { s with failure := some s!"no `TapeStack` for the tape of {r.thmName}" }
    return none
  return some #[τ, S, inst, fP, fB, hs]

/-- The type of a node's atom, as its key entry states it (`∀ is, Y` for a family node). -/
def atomType (n : Node) : Expr := n.slot.getArg! 0

/-- The `pi` rule of the relation `rel` (`PiRule`): `f` and the binder's domain from the function
`fun x i => f x i`, `f'` and the prefix from the premise `hf : ∀ i, R K (fun x => f x i) (f' i)`
(their loose bvars for the binder lowered away). -/
def piRuleOf (rel : RelDecl) : FwdM PiRule := do
  let some c ← getLambdaRule? rel.name .pi
    | throwError "data_synth: {rel.name} has no pi rule"
  let n := c.numArgs
  let .lam _ _ (.lam iName D (.app (.app (.bvar kf) (.bvar 1)) (.bvar 0)) _) _ := c.fn
    | unsupported c.fn
  if D.hasLooseBVar 0 then unsupported c.fn
  let (f, dom) := (n + 1 - kf, D.lowerLooseBVars 1 1)
  let types ← argTypes c
  for h in [0:n] do
    let .forallE _ _ cc _ := types[h]! | continue
    unless cc.isAppOfArity rel.name rel.nargs do continue
    let .lam _ _ (.app (.app (.bvar kf') (.bvar 0)) (.bvar 1)) _ := cc.getArg! rel.fnArg | continue
    let .app (.bvar kf'') (.bvar 0) := cc.getArg! rel.outArg | continue
    let pf := cc.appFn!.appFn!
    if n + 1 - kf' != f || pf.hasLooseBVar 0 then continue
    return { rule := c, f, f' := n - kf'', hf := h, pf := pf.lowerLooseBVars 1 1, dom, iName }
  unsupported c.fn

/-- The `pi` rule of the engine's relation, read once per run. -/
def piRule : FwdM PiRule := do
  if let some r := (← get).piR? then return r
  let r ← piRuleOf (← read).rel
  modify fun s => { s with piR? := some r }
  return r

/-- Whether `T` (without loose bound variables) is no normed group, so that a value of it is no node
of the engine: a `let nw : ℕ := d + m + 1`, which is inlined. -/
def isDiscrete (T : Expr) : FwdM Bool := do
  if T.hasLooseBVars then return false
  -- `Sym.getLevel T` is the level of `T`'s sort: `u + 1` for `T : Type u`
  let some u := (← inCtx (Sym.getLevel T)).dec | return false
  inCtx (return (← Sym.synthInstance? (mkApp (mkConst `NormedAddCommGroup [u]) T)).isNone)

/-- The constructor applications of `e` that rebuild a term from its projections, `(c.1, c.2)`, as
`c` (structure eta, which the kernel identifies): a fold's step at `(x, acc)` calling a primitive of
one tuple argument is the primitive at the engine's variable. Only along the spine of constructors. -/
partial def etaCtor (st : StructTable) (e : Expr) : Expr :=
  match st.ctorApp? e with
  | none => e
  | some info =>
    let fs := e.getAppArgs.extract info.numParams
    let fs' := fs.map (etaCtor st)
    let isField (j : Nat) (f : Expr) : Option Expr :=
      match st.projOf? f with
      | some (i, c) => if i == j && !f.isProj then some c else none
      | none => none
    let cs := fs'.zipIdx.map fun (f, j) => isField j f
    match cs[0]?.join with
    | some c =>
      if cs.all (· == some c) then c else mkAppN (e.getBoundedAppFn info.numFields) fs'
    | none =>
      if fs' == fs then e else mkAppN (e.getBoundedAppFn info.numFields) fs'

/-- `let n : T := v; b` under the environment `env` as `letIn v (fun n => b)`, the application
`letIn`'s rules match: a `let` under a binder in reverse mode, where the node has no let levels. -/
def letInOf (n : Name) (T v b : Expr) (env : Array Expr) : FwdM Expr := do
  let f ← instantiateRevS (.lam n T b .default) env
  let .forallE _ T' Z _ ← inCtx (Sym.inferType f) | unsupported f
  if Z.hasLooseBVars then unsupported f
  let us := [← inCtx (Sym.getLevel T'), ← inCtx (Sym.getLevel Z)]
  mkAppNS (← mkConstS `NumLeanAD.letIn us) #[T', Z, ← instantiateRevS v env, f]

mutual

/-- The node of `e` under the environment `env` (bound variable ↦ atom): `let`s are walked, the
rest is instantiated and visited as an open term. -/
partial def visit (e : Expr) (env : Array Expr) : FwdM Node := do
  match e with
  | .letE n T v b _ =>
    -- forward mode walks it; reverse mode sums the variable's cotangents first, by `letIn`'s rules,
    -- but an alias is the variable and `let y := v; y` is `v` (what `do` notation elaborates to)
    if (← read).xs.size == 1 then
      if b == .bvar 0 then visit v env
      else if v.isBVar || v.isFVar then visit b (env.push (← instantiateRevS v env))
      else visitOpen (← letInOf n T v b env)
    else if ← isDiscrete T then visit b (env.push (← instantiateRevS v env))
    else visit b (env.push (← visit v env).atom)
  | .mdata _ e => visit e env
  | _ => visitOpen (← instantiateRevS e env)

/-- The node of the lambda `v = fun i => b` (the `pi` rule, forward mode): `b` is visited in a
scope with the parameter `i` (`withScope`), so that the child's declarations are families over
`i`, and the rule is applied to the families (`famOf`): `f := fun x i => Fᵢ x`, `f' := F'ᵢ`,
`hf := hᵢ`. The atom is `y := fun i => yᵢ` (bound in `A`), `e := funext eᵢ`, the raw output body is
the rule's over the family `qvᵢ` of the child's `qv` (as a slot's `qv` stands for its output), and
`e'` is the congruence of the output body as a function of the family (`G₁`) over `funext e'ᵢ`,
then the emitter's proof; in reverse mode the output's primal `fun i => f x i` is the family's
primal `fun i => (qvᵢ).1` (materialized by the emitter) and `e'` first bridges `F' x` to it by the
relation's `val` (`hA`). The child's program `fun ps => let outs; p` is registered in the emitter's
`pairs` under the family's head as a closure, which the body replays (reverse: `forceFam`'s tape).
A nested lambda is a nested scope. -/
partial def piNode (v : Expr) : FwdM Node := do
  let c ← read
  let .lam iN T b _ := v | unsupported v
  let pr ← piRule
  let r := pr.rule
  unless T.getAppFn.constName? == pr.dom.getAppFn.constName?
      && T.getAppNumArgs == pr.dom.getAppNumArgs do
    inCtx <| throwError "data_synth: the pi rule of {c.rel.name} needs a binder of type \
      {pr.dom.getAppFn}, in{indentExpr v}"
  let ((child, sc, ft?), childOuts) ← withScope #[(iN, T, .fn)] fun sc => do
    let child ← visit b #[sc.params.back!.1]
    -- reverse mode: the child's pullback is forced inside its scope
    let ft? ← if c.xs.size == 1 && c.normalize then some <$> forceFam child else pure none
    return (child, sc, ft?)
  -- the rule's arguments: `K`, `X`, `Y` and the instances off the child's prefix, `n` off the
  -- domain, `f`, `f'`, `hf` the families
  let (args, ls) := bare r.numArgs #[(pr.pf, child.pre.pre), (pr.dom, T)]
  let some us := levelsOf r ls | unsupported v
  let t ← getTmpl r us
  let fam := famOf sc child
  let Ff := fam .decls child.F
  let fv := Expr.lam `x c.X (.lam iN T (mkApp2 Ff (.bvar 0) (.bvar 1)) .default) .default
  let args := args.set! pr.f (some fv) |>.set! pr.f' (some (fam .decls child.F'))
    |>.set! pr.hf (some (fam .decls child.h))
  let some args := args.mapM id | unsupported v
  let pre ← canon (← getPre (← instantiateRevS t.pre args))
  let F ← newDecl .decls `F pre.fT (t.fn.instantiateRev args)
  let F' ← newDecl .decls `F' pre.f'T (t.out.instantiateRev args)
  let h ← newDecl .decls `h (← mkAppS₂ pre.pre F F') (mkAppN t.thm args) true
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppNS F' c.xs)
  -- `A`: the atom `y := fun i => yᵢ` and `e : F x = y := funext eᵢ`
  let cp := child.pre
  let (ownA, ownB) := (sc.ownFor .eqA, sc.ownFor .eqB)
  let y ← newDecl .eqA `y pre.Y (closeOver ownA child.atom)
  let e ← newDecl .eqA `e (← mkAppS₂ pre.eqY Fx y)
    (← funextOver ownA cp.Y cp.uY Fx y (fam .eqA child.e)) true
  -- the family `qvf` of the child's `qv` and its data output (`famOut`); the output body over the
  -- family: `f' i xs := g i`, and `f x i := (g i).1` when the output mentions `f` (the reverse
  -- rules' primal `fun i => f x i`, the family's primal materialized)
  let child := ft?.elim child fun ft => { child with qv := ft.qv, e' := ft.e' }
  let (qvf, pdata) ← famOut sc child childOuts ft?
  let outT := outBody t.out c.xs.size
  let fInOut := outT.hasLooseBVar (r.numArgs - 1 - pr.f + c.xs.size)
  let (PbT, Y) := (cp.P.getArg! 1, cp.Y)
  let fst (e : Expr) := mkApp3 (mkConst ``Prod.fst cp.P.getAppFn.constLevels!) Y PbT e
  -- for a lambda `g = fun i => gb` its body is substituted, else `g i`
  let at_ (g : Expr) (lift : Nat) : Expr := match g with
    | .lam _ _ gb _ => gb.liftLooseBVars 0 lift
    | g => mkApp g (.bvar lift)
  let pad (g : Expr) : Expr :=
    Expr.lam iN T ((Array.range c.xs.size).foldr (init := at_ g c.xs.size)
      fun _ b => .lam `x c.X b .default) .default
  let padF (g : Expr) : Expr :=
    Expr.lam `x c.X (.lam iN T (fst (at_ g 0)) .default) .default
  let withFam (g : Expr) (as : Array Expr) : Array Expr :=
    let as := as.set! pr.f' (pad g)
    if fInOut then as.set! pr.f (padF g) else as
  -- the materialized lambdas over the index get the source's binder name, not the rule's
  let srcName (e : Expr) : Expr := e.replace fun e => match e with
    | .lam n T' b bi => if n == pr.iName && T' == T then some (.lam iN T' b bi) else none
    | _ => none
  let praw := srcName (instBeta outT (withFam qvf args ++ c.xs))
  -- `G₁ := fun a => body over the family marker a`, `cong : G₁ (fun i => F'ᵢ x) = G₁ qvf` by
  -- `congrSlots₁` of `funext e'ᵢ`
  let a ← newVar
  let αP := closeOver ownB cp.P false
  let uαP ← inCtx (Sym.getLevel αP)
  let G₁ ← closeTelescope #[{ fvarId := a.fvarId!, name := `a, type := αP }]
    (instBeta outT (withFam a args ++ c.xs)) (share := false)
  let F'xdx_in := fam .eqB child.F'xdx
  let cong ← mkAppNS (← congrSlots [uαP, pre.uP] #[αP, pre.P])
    #[G₁, F'xdx_in, qvf, ← funextOver ownB cp.P cp.uP F'xdx_in qvf (fam .eqB child.e')]
  -- the primal `f x i` of the output: `hA : F' x = G₁ (fun i => F'ᵢ x)` by the relation's `val`
  let eBase ← if !fInOut then pure cong else do
    let αY := closeOver ownA Y false
    let uαY ← inCtx (Sym.getLevel αY)
    let (a₁, a₂) := (fam .eqA child.Fx, closeOver ownA (fst child.F'xdx))
    let R := cp.pre.getAppFn
    let val := mkAppN (mkConst (R.constName! ++ `val) R.constLevels!)
      (cp.pre.getAppArgs ++ #[child.F, child.F', child.h, c.x])
    let hv := closeOver ownA (mkApp4 (mkConst ``Eq.symm [cp.uY]) Y (fst child.F'xdx) child.Fx val)
    let fe ← funextOver ownA Y cp.uY a₁ a₂ hv
    let g ← newVar
    let gPad := Expr.lam `x c.X (.lam iN T (mkApp g (.bvar 0)) .default) .default
    let G₂ ← closeTelescope #[{ fvarId := g.fvarId!, name := `g, type := αY }]
      (instBeta outT (args.set! pr.f gPad ++ c.xs)) (share := false)
    let hA := congrAt uαY pre.uP αY pre.P a₁ a₂ G₂ fe
    pure (transAt pre.uP pre.P (mkApp G₂ a₁) (mkApp G₂ a₂) praw hA cong)
  let (p, qv, D, bs, bsB, e'v) ← if !c.normalize then
      -- raw: the output bound as `let p := …`, as every node's, over the family's program
      let pv ← newVar
      let bs := #[bind pv `p pre.P (srcName (instBeta outT (withFam pdata args ++ c.xs)))]
      pure (pv, pv, default, bs, bs, eBase)
    else if c.xs.size == 2 then
      let (p, bs, eqs?) ← emitOut pre.P praw `s
      let qv ← newVar
      let bsB := bs ++ (eqs?.elim #[] fun e => e.twins ++ e.eqs) |>.push (bind qv `q pre.P p)
      pure (p, qv, default, bs, bsB, eqOut pre F'xdx praw qv eBase eqs?)
    else
      let (p, a, bs, eqs?) ← emitOutRev pre praw
      let (qv, D, bsB, e'v) ← outputRev pre F'xdx praw a eBase #[] bs eqs?
      pure (p, qv, D, bs, bsB, e'v)
  let (bsB, es) ← renameB bsB #[qv, e'v, D]
  let (qv, e'v, D) := (es[0]!, es[1]!, es[2]!)
  modify fun s => { s with
    lctx := s.lctx.mkLocalDecl y.getAppFn.fvarId! `y (closeOver (c.scope.forTele .eqA) pre.Y false)
    outs := s.outs ++ bs, eqB := s.eqB ++ bsB }
  let e' ← newDecl .eqB `e (← mkAppS₂ pre.eqP F'xdx qv) e'v true
  addNode { atom := y, p, qv, F, F', h, Fx, e, F'xdx, e', pre, slot := y, D } v

/-- The node of the open term `v`, memoized by its pointer: an atom, a constant (`const` rule), a
lambda (`pi` rule), or an application of a constant, by the first rule of its head that applies. -/
partial def visitOpen (v : Expr) : FwdM Node := do
  let v' := etaCtor (← getStructTable) v
  if v' != v then return ← visitOpen (← shareCommon v')
  let s ← get
  let X := (← read).X
  -- a node created under a binder is never reused outside it, nor one of another domain (a
  -- constant of a let level or of a fold's packed body) outside that domain
  let active (n : Node) := s.activeScopes.contains n.scope && n.pre.fT.bindingDomain! == X
  if let some n := v.fvarId?.bind (s.atoms[·]?) then if active n then return n
  if let some n := s.memo[(⟨v⟩ : ExprPtr)]? then if active n then return n
  if ← isConst v then
    return ← leafNode .const (← preOf (← inCtx (Sym.inferType v))).pre v
  if v.isLambda then return ← piNode v
  let hd := v.getAppFn
  if hd.isConst || hd.isFVar then
    let c ← read
    let head := if hd.isConst then hd.constName! else hd.fvarId!.name
    -- the local hypotheses first (a function variable's body has no other rules), then the
    -- engine's rules and the `simple` rules of the `comp` rule's `f` premise relation
    let fRel := (c.fRel?.map (·.1)).getD c.rel.name
    let mut rs := ((s.localRules.find? head).getD #[]).filter fun r =>
      r.relName == c.rel.name || (r.relName == fRel && r.kind == .simple)
    if hd.isConst then
      rs := rs ++ (← getRules c.rel.name head)
      if let some (fRel, _) := c.fRel? then
        rs := rs ++ (← getRules fRel head).filter (·.kind == .simple)
    if rs.isEmpty then noRule v
    let ty ← inCtx (Sym.inferType v)
    let body : Typed := { e := v, ty, lvl := ← Sym.getLevel ty }
    -- a primitive with several named arguments at disjoint projection chains of `x`: its
    -- accumulating rule over the tuple, through their lens (`tryLens`); else the rules below
    if hd.isConst then
      let (scopes, outs, created) := ((← get).activeScopes, (← get).outs, (← get).created.size)
      try
        if let some n ← tryLens body then
          modify fun s => { s with memo := s.memo.insert ⟨v⟩ n }
          return n
      catch ex =>
        modify fun s => { s with activeScopes := scopes, outs, failure := none }
        forgetNodes created
        if (← getOptions).getBool `data_synth.debugMatch then
          logInfo m!"data_synth: the lens of {head} failed: {ex.toMessageData}"
    -- the rules in order; a rule that fails (a premise without a rule) or does not match is
    -- recorded and the next one is tried: what it left behind is complete nodes and dead
    -- declarations; the scope stack and the program of the enclosing scope are restored
    let mut fails : Array String := #[]
    for r in rs do
      let (scopes, outs, created) := ((← get).activeScopes, (← get).outs, (← get).created.size)
      try
        if let some n ← tryRule r body then
          modify fun s => { s with memo := s.memo.insert ⟨v⟩ n }
          return n
        fails := fails.push s!"{← ruleName r}: the body does not match"
      catch ex =>
        modify fun s => { s with activeScopes := scopes, outs }
        forgetNodes created
        let reason ← match (← get).failure with
          | some m => pure m
          | none => pure (flatten (← ex.toMessageData.toString))
        modify fun s => { s with failure := none }
        if (← getOptions).getBool `data_synth.debugMatch then
          logInfo m!"data_synth: {r.thmName} failed: {reason}"
        fails := fails.push s!"{← ruleName r}: {reason}"
    noRule v fails
  noRule v

/-- The node of the argument `a : ∀ is, Y` at a slot with `k` binders: `a` as a lambda telescope
of length `k` (eta-expanded if it is not one), its body visited in a scope with the binders as
parameters (`withScope`), and the family node of the body's root (`famNode`). With a split, the
scope has the domain as its own value parameter as well, for which the body's variable stands
(`famNodeAtDomain`, `splitChild`). -/
partial def binderSlot (a : Expr) (k : Nat) (split := false) : FwdM Node := do
  let mut bs : Array (Name × Expr) := #[]
  let mut b := a
  for _ in [0:k] do
    let .lam n T b' _ := b | break
    bs := bs.push (n, T)
    b := b'
  let (binders, body) ← if bs.size == k then pure (bs, b) else do
    let mut t ← inCtx (Sym.inferType a)
    let mut ds := #[]
    for _ in [0:k] do
      let .forallE n T t' _ := t | unsupported a
      ds := ds.push (n, T)
      t := t'
    pure (ds, (mkAppN a (binderVars k)).headBeta)
  let c ← read
  if split then
    let mark := (← get).eqB.size
    let scopeBs := (binders.map fun (n, T) => (n, T, ParamKind.fn)).push (`x, c.X, .val)
    let ((child, sc, ft), childOuts) ← withScope scopeBs (ownDomain := true) fun sc => do
      let x' := (sc.ownFor .eqB).back!.1
      let body := body.replace fun e => if e == c.x then some x' else none
      withDomain #[x'] c.X c.goalPre do
        let child ← visit body ((sc.ownFor .decls).map (·.1))
        return (child, sc, ← forceFam child)
    modify fun s => { s with
      decls := s.decls ++ s.eqB.extract mark s.eqB.size, eqB := s.eqB.extract 0 mark }
    let n ← famNodeAtDomain sc child childOuts ft
    return { n with split? := some (← splitChild sc child childOuts ft c.X false) }
  let ((child, sc, ft?), childOuts) ← withScope (binders.map fun (n, T) => (n, T, .fn)) fun sc => do
    let child ← visit body ((sc.ownFor .decls).map (·.1))
    -- reverse mode: the child's pullback is forced inside its scope
    let ft? ← if c.xs.size == 1 && c.normalize then some <$> forceFam child else pure none
    return (child, sc, ft?)
  famNode sc child childOuts ft?

/-- The node of the argument `a : A → ∀ is, A` at a packed slot with `k` binders (the fold's
body): `a` as a lambda telescope `fun acc is => body` (eta-expanded if it is not one), the body
visited under a scope with the function parameters `is` and the packed domain `xa : X × A` (a
value parameter; forward mode adds the tangent `dxa`), which is the engine's variable there
(`withDomain`, with the `id` prefix at `X × A`), the body's `x` and `acc` replaced by `xa.1` and
`xa.2` once; then the family node of the body's root (`famNodePacked`). In reverse mode the
child's pullback is forced inside the scope (`forceFam`, over the packed domain). -/
partial def packedSlot (a : Expr) (k : Nat) (split := false) : FwdM Node := do
  let c ← read
  let mut bs : Array (Name × Expr) := #[]
  let mut b := a
  for _ in [0:k + 1] do
    let .lam n T b' _ := b | break
    bs := bs.push (n, T)
    b := b'
  let (binders, body) ← if bs.size == k + 1 then pure (bs, b) else do
    let mut t ← inCtx (Sym.inferType a)
    let mut ds := #[]
    for _ in [0:k + 1] do
      let .forallE n T t' _ := t | unsupported a
      ds := ds.push (n, T)
      t := t'
    pure (ds, (mkAppN a (binderVars (k + 1))).headBeta)
  let A := binders[0]!.2
  let (XA, mkXA) ← mkProd c.X A
  let pre ← idPreOf XA
  -- the binders `is` under `acc` must not depend on it
  let mut scopeBs : Array (Name × Expr × ParamKind) := #[]
  for j in [0:k] do
    let (n, T) := binders[j + 1]!
    if T.hasLooseBVar j then unsupported a
    scopeBs := scopeBs.push (n, T.lowerLooseBVars j 1, .fn)
  scopeBs := scopeBs.push (`xa, XA, .val)
  -- the tangent's type: the output's second argument at the packed domain (`XA` in forward mode,
  -- its batch in vectorized forward mode)
  if c.xs.size == 2 then
    let dXA ← do
      let .forallE _ _ (.forallE _ f'T _ _) _ ← inCtx (Sym.inferType pre) | pure XA
      match f'T with
      | .forallE _ _ (.forallE _ T _ _) _ => if T.hasLooseBVars then pure XA else pure T
      | _ => pure XA
    scopeBs := scopeBs.push (`dxa, dXA, .tan)
  let mark := (← get).eqB.size
  let ((child, sc, ft?), childOuts) ← withScope scopeBs (ownDomain := true) fun sc => do
    let own := sc.ownFor .eqB
    let xs := (own.extract k own.size).map (·.1)
    let xa := xs[0]!
    -- (`Expr.replaceFVar` would go through `abstract`/`instantiate1`, wrong under loose bvars)
    let xT ← mkProj c.X A xa 0
    let body := body.replace fun e => if e == c.x then some xT else none
    let env := #[← mkProj c.X A xa 1] ++ (sc.ownFor .decls).map (·.1)
    withDomain xs XA pre do
      let child ← visit body env
      let ft? ← if c.xs.size == 1 && c.normalize then some <$> forceFam child else pure none
      return (child, sc, ft?)
  -- with a split, the rule's instance reads the scope's equations, which mention no variable of an
  -- enclosing scope: they are declarations, before the binder of the goal's variable
  if split then
    modify fun s => { s with
      decls := s.decls ++ s.eqB.extract mark s.eqB.size, eqB := s.eqB.extract 0 mark }
  let n ← famNodePacked sc child childOuts ft? mkXA
  unless split do return n
  let some ft := ft? | unsupported a
  return { n with split? := some (← splitChild sc child childOuts ft XA true) }

/-- `foo … a b …` where `foo` has an accumulating rule over the tuple of its named arguments (the
`simple` rule of `foo.uncurried`, `autodiff`) and the named arguments are disjoint projection
chains of `x` (`Node.chain`): the rule applied at `foo.uncurried … (a, b, …)` through the lens of
the chains (`InstMode.lens`), so that the pullback accumulates into their components of the
cotangent in place (E17). `none` when it does not apply. -/
partial def tryLens (body : Typed) : FwdM (Option Node) := do
  let c ← read
  let v := body.e
  let .const foo ls := v.getAppFn | return none
  let env ← getEnv
  unless env.contains (c.rel.name ++ `restrictLens) do return none
  -- the tuple of the arguments active at this call, if `foo` has one (`(subsets := true)`:
  -- `foo.arg_bc.uncurried`), else of all its named arguments
  let binders := (← getConstInfo foo).type.getForallBinderNames
  let mut active := "arg_"
  for a in v.getAppArgs, n in binders do
    unless ← isConst a do active := active ++ n.toString
  let subsetName := foo ++ Name.mkSimple active ++ `uncurried
  let uncName := if env.contains subsetName then subsetName else foo ++ `uncurried
  unless env.contains uncName do return none
  let rs ← getRules c.rel.name uncName
  if rs.isEmpty then return none
  let some info := env.find? uncName | return none
  let some value := info.value? | return none
  let fooInfo ← getConstInfo foo
  let uls := info.levelParams.map fun n =>
    ((fooInfo.levelParams.zip ls).find? (·.1 == n)).map (·.2) |>.getD Level.zero
  let value := value.instantiateLevelParams info.levelParams uls
  let vargs := v.getAppArgs
  -- the positions of the named arguments (in the tuple's order) and the values of the other
  -- binders of `foo.uncurried`, read off its body `foo … p.1 p.2.1 …`
  let parsed? ← inCtx <| lambdaTelescope value fun xs b => do
    let p := xs.back!
    let ys := xs.pop
    let bargs := b.getAppArgs
    unless b.getAppFn.isConstOf foo && bargs.size == vargs.size do return none
    let mut ysv : Array (Option Expr) := ys.map fun _ => none
    let mut named : Array (Nat × Nat) := #[]
    for h : j in [0:bargs.size] do
      let a := bargs[j]
      if let some i := ys.idxOf? a then
        ysv := ysv.set! i (some vargs[j]!)
      else if a.containsFVar p.fvarId! then
        -- the entry `k` of the tuple: `(p.2…2).1` with `k` `snd`s, or the last `p.2…2`
        let (outerFst, inner) := if a.isAppOfArity ``Prod.fst 3 then (true, a.appArg!) else (false, a)
        let mut e := inner
        let mut k := 0
        while e.isAppOfArity ``Prod.snd 3 do
          e := e.appArg!
          k := k + 1
        unless e == p do return none
        let _ := outerFst
        named := named.push (k, j)
    unless ysv.all (·.isSome) do return none
    return some (ysv.map (·.get!), (named.qsort (·.1 < ·.1)).map (·.2))
  let some (ysv, positions) := parsed? | return none
  if positions.size < 2 then return none
  -- the named arguments' nodes: disjoint, non-empty projection chains of `x`
  let mut chains : Array (Array Name) := #[]
  for j in positions do
    let n ← visit vargs[j]! #[]
    let some ch := n.chain | return none
    if ch.isEmpty then return none
    chains := chains.push ch
  for h₁ : a in [0:chains.size] do
    for h₂ : b in [0:chains.size] do
      if a != b then
        let (ca, cb) := (chains[a], chains[b])
        if ca.size ≤ cb.size && cb.extract 0 ca.size == ca then return none
  let tup ← inCtx do
    let es := positions.map (vargs[·]!)
    let mut t := es.back!
    for k in [1:es.size] do t ← mkAppM ``Prod.mk #[es[es.size - 1 - k]!, t]
    pure t
  let v' ← shareCommon (mkAppN (.const uncName uls) (ysv.push tup))
  let body' : Typed := { body with e := v' }
  if (← getOptions).getBool `data_synth.debugMatch then
    logInfo m!"data_synth: {foo} at the chains {chains} of x, through their lens"
  for r in rs do
    if let some n ← tryRule r body' (lens? := some chains) then return some n
  return none

/-- The rule `r` on the application `body`: the arguments at the entries of `r` are visited (a
constant one is a constant node; at a binder slot, `binderSlot`, at a packed one, `packedSlot`),
the others must not depend on `x`; then the application with the atoms of these nodes is
matched. -/
partial def tryRule (r : Rule) (body : Typed) (lens? : Option (Array (Array Name)) := none) :
    FwdM (Option Node) := do
  let args := body.e.getAppArgs
  if (← getOptions).getBool `data_synth.debugMatch then
    logInfo m!"data_synth: tryRule {r.thmName} on{indentExpr body.e}"
  unless r.pos.all (· < args.size) do
    if (← getOptions).getBool `data_synth.debugMatch then
      logInfo m!"data_synth: {r.thmName}: {args.size} arguments, positions {r.pos}"
    return none
  -- a proof argument (`Rule.proofArgs`) may depend on `x`: the pattern holes it, and the proof
  -- side's equations are under `x`
  for h : j in [0:args.size] do
    unless r.pos.contains j || r.proofArgs.contains j || (← isConst args[j]) do
      if (← getOptions).getBool `data_synth.debugMatch then
        logInfo m!"data_synth: {r.thmName}: the argument {j} is not constant{indentExpr args[j]}"
      return none
  let es ← r.pos.zipIdx.mapM fun (j, q) => do
    let sl := if r.kind == .simple then none else r.entries[q]?
    let k := (sl.bind (r.slotBinders[·]?)).getD 0
    try
      if (sl.bind (r.slotPacked[·]?)).getD false then
        packedSlot args[j]! k (split := (sl.bind (r.slotSplit[·]?)).getD false)
      else if k == 0 then visit args[j]! #[]
      else binderSlot args[j]! k (split := (sl.bind (r.slotSplit[·]?)).getD false)
    catch ex =>
      if (← getOptions).getBool `data_synth.debugMatch then
        logInfo m!"data_synth: {r.thmName}: slot {j} threw: {ex.toMessageData}; failure \
          {(← get).failure}"
      -- the failure names the premise and the subterm it was tried on, with the reason
      let reason ← match (← get).failure with
        | some m => pure m
        | none => pure (flatten (← ex.toMessageData.toString))
      let sub ← ppFlat args[j]!
      let prem ← premiseName r q
      modify fun s => { s with failure := some s!"premise {prem} on {sub}: {reason}" }
      throw ex
  let args := (r.pos.zip es).foldl (init := args) fun args (j, n) => args.set! j n.atom
  let v ← mkAppNS body.e.getAppFn args
  if let some n := (← get).memo[(⟨v⟩ : ExprPtr)]? then
    if (← get).activeScopes.contains n.scope && n.pre.fT.bindingDomain! == (← read).X then
      return n
  -- a `simple` rule of the engine's relation applies at `x` directly, else through `comp`, whose
  -- `f` premise is of `fRel?`'s relation when that is set (then the rule must be of it); a `fn`
  -- rule's premises must be of the engine's relation; the key's entries carry the prefixes of the
  -- rule's relation
  let c ← read
  let own := r.relName == c.rel.name
  let atX := r.kind == .simple && es[0]!.atom == c.x
  -- a `simple` rule of the engine's relation on a projection chain of `x` (`Node.chain`) applies
  -- at the component when the relation has the restriction lemmas for the chain
  let chain? ← match r.kind == .simple && own && !atX && lens?.isNone, es[0]!.chain with
    | true, some ch =>
      if !ch.isEmpty && (← ch.allM fun p => return (← restrictRule p).isSome) then pure (some ch)
      else pure none
    | _, _ => pure none
  if let some ch := chain? then
    if (← getOptions).getBool `data_synth.debugMatch then
      logInfo m!"data_synth: {r.thmName}: a simple rule at the projection chain {ch} of x, \
        restricted to the component"
  -- (a rule of the sibling relation at `x`, a hypothesis `hf : HasRevFDeriv K f f'` in an
  -- accumulating synthesis, goes through `comp` with `x`'s identity node as `g`)
  if r.kind == .simple then
    unless (atX && own) || chain?.isSome || (lens?.isSome && own)
        || r.relName == (c.fRel?.map (·.1)).getD c.rel.name do
      if (← getOptions).getBool `data_synth.debugMatch then
        logInfo m!"data_synth: {r.thmName}: a simple rule of {r.relName} not at x"
      return none
  else unless r.slotRels.all (· == c.rel.name) do
    if (← getOptions).getBool `data_synth.debugMatch then
      logInfo m!"data_synth: {r.thmName}: slot relations {r.slotRels} in {c.rel.name}"
    return none
  let slots ← es.mapM fun n => if own then pure n.slot else fSlot n
  -- the codomain's instances, for a rule whose pattern copies one (synthesized once per type)
  let cod ← if r.hasCod then do
      let p ← try some <$> preOf body.ty catch ex => do
        if (← getOptions).getBool `data_synth.debugMatch then
          logInfo m!"data_synth: {r.thmName}: no prefix at the codomain {body.ty}: {ex.toMessageData}"
        pure none
      match p with
      | some p =>
        let cargs := p.pre.getAppArgs
        let insts ← c.codInstArgs.mapM fun q => do
          let e := cargs[q]!
          let ty ← inCtx (Sym.inferType e)
          return { e, ty, lvl := ← inCtx (Sym.getLevel ty) : Typed }
        share (mkInsts insts)
      | none => pure (mkConst ``True)
    else pure (mkConst ``True)
  let key ← share (mkKey { body with e := v } slots cod)
  if (← getOptions).getBool `data_synth.debugMatch then
    let fvars ← inCtx <| (collectFVars {} key).fvarIds.mapM fun x => do
      let d ← x.getDecl
      pure m!"{mkFVar x} : {d.type}{if let some v := d.value? then m!" := {v}" else m!""}"
    logInfo m!"data_synth: matching {r.thmName} against{indentExpr key}\nfree variables: {fvars}; \
      metavariables: {key.hasMVar}"
  let some res ← r.pattern.match? key (zetaDelta := false) | do
    if (← getOptions).getBool `data_synth.debugMatch then logInfo m!"data_synth: no match"
    return none
  -- the slots: of a `fn` rule; the argument of a `simple` rule, unless it is `x` itself (through
  -- `comp`, or restricted to the component of a projection chain)
  let (i, ns, slotOf) ← if r.kind == .simple then
      if atX && own then pure (← ruleInst r res, #[], r.entries)
      else
        let mode := match lens?, chain? with
          | some cs, _ => .lens cs
          | none, some ch => .restrict ch
          | none, none => .comp
        pure (← ruleInst r res mode, #[es[0]!], r.entries)
    else
      let ns := (Array.range r.numSlots).map fun s => es[(r.entries.idxOf? s).getD 0]!
      pure (← ruleInst r res, ns, r.entries)
  -- a projection of a registered structure, of the engine's relation, on a chain is a chain
  let chain := if r.kind == .simple && own && (atX || chain?.isSome)
      && ((← getStructTable).projs.contains r.head) then
      es[0]!.chain.map (·.push r.head)
    else none
  -- `v` as a function of the atoms of the slots: `v` without its last arguments if these are the
  -- slots, in order
  let m := ns.size
  let S ← if (Array.range r.pos.size).all fun j =>
      r.pos.size == m && r.pos[j]! == args.size - m + j && slotOf[j]! == j then
      pure (v.getBoundedAppFn m)
    else do
      let mut args := args
      for j in r.pos, s in slotOf do args := args.set! j (← mkBVarS (m - 1 - s))
      let mut S ← mkAppNS v.getAppFn args
      for k in [0:m] do S ← mkLambdaS `a .default (atomType ns[m - 1 - k]!) S
      pure S
  let some splitVals ← splitValues r res ns | return none
  return some (← applyInst i ns v S chain splitVals)

end

/-- `f` without its leading `let`s (and `mdata`): `let c := 2; fun x => c * x` is `fun x => 2 * x`.
Shared again if it changed. -/
def zetaLeading (f : Expr) : SymM Expr := do
  let mut g := f
  repeat
    match g with
    | .letE _ _ v b _ => g := b.instantiate1 v
    | .mdata _ e => g := e
    | _ => break
  if g == f then return f else Sym.shareCommon g

/-- `k` with room for the instances of the engine's tuples: a let telescope's context is a nested product whose
size is the program's, and an `Inner` instance at a tensor counts about twenty towards `synthInstance.maxSize`
(default 128), so that five tensors in a context exceed it. -/
def withTupleInsts {α : Type} (k : MetaM α) : MetaM α :=
  withOptions (fun o => synthInstance.maxSize.set o (max 4096 (synthInstance.maxSize.get o))) k

/-- `f'` and a proof of `goal f'` for `goal = @R K _ X _ _ Y _ _ f`, the relation applied to
everything but the output, `f'` normalized on emit unless `normalize := false` (the Phase 1
output, each node's raw output bound as `let p := …`), with the propositional tier unless
`simp := false`. Side conditions are proved by `discharge?` (run in the engine's context), else
by instance synthesis, else the rule fails (`discharge`). Nothing is checked: the consumer's
kernel check is the only check. -/
def synthFwd (goal : Expr) (normalize := true) (simp := true)
    (discharge? : Option Discharger := none) : MetaM Result := withTupleInsts <| SymM.run do
  let insts ← instCacheSize
  let goal ← shareCommon goal
  let .app goalPre f := goal | throwError "data_synth: not a goal{indentExpr goal}"
  let some rel ← getRelDecl? goalPre.getAppFn.constName
    | throwError "data_synth: not a registered relation{indentExpr goal}"
  -- `f` as `fun x => body`; an eta-reduced `f` is expanded; leading lets are instantiated (the
  -- proof's equations identify `f x` with the body by zeta)
  let f₀ ← zetaLeading f
  let (xn, X, body) ← match f₀ with
    | .lam xn X body _ => pure (xn, X, body)
    | _ =>
      let .forallE xn X _ _ ← Sym.inferType f₀
        | throwError "data_synth: not a function{indentExpr f}"
      pure (xn, X, ← mkAppS f₀ (← mkBVarS 0))
  let varBase ← mkFreshId
  let (x, dx) := (← mkFVarS ⟨.num varBase 0⟩, ← mkFVarS ⟨.num varBase 1⟩)
  -- the tangent's type: the second argument of the output (`X` in forward mode, the batch `XI`
  -- in vectorized forward mode)
  let dX ← do
    let .forallE _ f'T _ _ ← whnfR (← Sym.inferType goal) | pure X
    match f'T with
    | .forallE _ _ (.forallE _ T _ _) _ => if T.hasLooseBVars then pure X else pure T
    | _ => pure X
  let lctx := (← getLCtx).mkLocalDecl x.fvarId! xn X
    |>.mkLocalDecl dx.fvarId! (xn.appendAfter "'") dX
  let simp? ← if simp && normalize then some <$> getSimpTheorems else pure none
  let ctx : Ctx :=
    { rel, instArgs := ← rel.instArgs, codInstArgs := ← rel.codInstArgs, goalPre, X, x,
      dx := some dx, xs := #[x, dx], fRel? := none
      varBase, normalize, simp?, discharge? }
  let run : FwdM Result := do
    collectLocalRules #[rel.name]
    let g ← canon (← getPre goalPre)
    discard <| leafNode .id goalPre x
    let n ← visit body #[x]
    let s ← get
    let bx : Binder := { fvarId := x.fvarId!, name := xn, type := X }
    let bdx : Binder := { fvarId := dx.fvarId!, name := xn.appendAfter "'", type := dX }
    -- without its dead bindings (`A`, `B` and the proof keep theirs: harmless under zeta)
    let f' ← closeTelescope (#[bx, bdx] ++ s.outs) n.p (dropUnused := normalize)
    -- `A`, `B` and the head of the proof under the declarations, then the declarations
    let N := s.decls.size
    -- the proof is consumed by the kernel only: its telescopes are not hash-consed
    let A ← closeTelescope (s.decls ++ #[bx] ++ s.eqA) n.e N (share := false) (split := true)
    let B ← closeTelescope (s.decls ++ #[bx, bdx] ++ s.eqB) n.e' N (share := false) (split := true)
    let head ← mkAppNS (← mkConstS ``fwdTransport [← Sym.getLevel X, g.uY, g.uP,
        ← Sym.getLevel dX])
      #[X, g.Y, g.P, dX, goalPre, n.F, f, n.F', f', n.h]
    let proof ← closeTelescope s.decls
      (mkApp2 (← closeTelescope s.decls head N (share := false)) A B) (share := false)
    let stats := { s.stats with
      templates := s.instTmpls.size, isDefEqFallbacks := (← getThe Sym.State).defEqI.toList.length
      instSyntheses := (← instCacheSize) - insts }
    return { «out» := f', proof, stats }
  (run ctx).run' { lctx }

end NumLeanAD.DataSynth
