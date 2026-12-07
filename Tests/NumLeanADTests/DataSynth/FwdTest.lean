/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Naive
meta import NumLeanADTests.Bench.Harness
meta import NumLeanADTests.DataSynth.Oracle

/-!
# The forward engine on first-order bodies
-/

open Lean Meta Elab NumLeanAD.DataSynth NumLeanADTests

meta section

/-- Closes every side condition with `silentSorry`: the hand-written inputs' divisions have
conditions (`x * x ≠ 0`) false at some `x`, which the checks are not about. -/
def silentSides : Discharger := .ofMeta fun e => pure (some (mkSilentSorry e))

/-- Runs `synthFwd` on `f : X → Y` (the propositional tier on unless `simp := false`): one kernel
check of `goal f' := proof`, no `isDefEq` fallback unless `fallbacks` (a firing rewrite compares
instances), and the instance cache, emptied before the call, has exactly `stats.instSyntheses`
entries after it. With `naive`, `f'` is `isDefEq` to the naive synthesizer's. With `oracle`,
`synthFwd` is run once more without normalization (the Phase 1 output, one `let p := …` per
node) and the oracle on that output must agree up to binder names with the normalized `f'`, or,
if a rewrite fired, with the output of the tier off. With `sides`,
the side conditions are closed by `silentSides`. -/
def fwdCheck (f : Expr) (naive : Bool) (oracle := true) (simp := true) (fallbacks := false)
    (sides := false) : MetaM Result := do
  let discharge? := if sides then some silentSides else none
  let rel := ``NumLeanAD.HasFwdFDeriv
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let goal ← Bench.mkPre rel K f
  modifyThe Meta.State fun s => { s with cache := { s.cache with synthInstance := {} } }
  let r ← synthFwd goal (simp := simp) (discharge? := discharge?)
  let syntheses := (← getThe Meta.State).cache.synthInstance.toList.length
  unless syntheses == r.stats.instSyntheses do
    throwError "fast: {syntheses} instances synthesized, {r.stats.instSyntheses} counted"
  unless fallbacks || r.stats.isDefEqFallbacks == 0 do throwError "fast: isDefEq fallbacks"
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.fwdCheck.thm, levelParams := [], type := mkApp goal r.out,
      value := r.proof }
  if naive then
    let (g', _) ← Naive.synth rel K f
    unless ← isDefEq r.out g' do
      throwError "fast: f' differs from the naive one for{indentExpr f}{indentExpr r.out}"
  if oracle then
    let raw ← synthFwd goal (normalize := false) (discharge? := discharge?)
    let off ← if r.stats.rewrites == 0 then pure r.out
      else (·.out) <$> synthFwd goal (simp := false) (discharge? := discharge?)
    let x := Oracle.normalizeCore raw.out
    unless Oracle.agree x off do
      throwError "fast: the oracle on the raw output{indentExpr raw.out}\ngives{indentExpr x}\n\
        but the engine emits{indentExpr off}"
  return r

-- the seven families: one kernel check each and the oracle agreement (n ≤ 8); on the scalar ones
-- one node per binding and `x`, exactly `2n` output bindings on the let chain, the diamond and
-- repeated squaring and at most `3n` on the composition chain, and the number of instance
-- syntheses is independent of the size; the number of rule templates is independent of the size
-- on every family (at 8 and 32: a small input may use fewer rules)
#eval show MetaM Unit from do
  -- the first seven families: the constant ones and the zero chain are checked below
  for fam in Bench.families.extract 0 7 do
    let mut insts := #[]
    let mut tmpls := #[]
    for n in [2, 4, 8, 32] do
      let r ← fwdCheck (← fam.gen n) (n ≤ 8) (oracle := n ≤ 8)
      let s := r.stats
      let lets := Bench.countLets r.out
      if ["let chain", "diamond", "repeated squaring", "composition chain"].contains fam.name then
        unless s.nodes == n + 1 do throwError "{fam.name} {n}: {s.nodes} nodes"
      if ["let chain", "diamond", "repeated squaring"].contains fam.name then
        unless lets == 2 * n do throwError "{fam.name} {n}: {lets} output bindings"
      if fam.name == "composition chain" then
        unless lets ≤ 3 * n do throwError "{fam.name} {n}: {lets} output bindings"
      insts := insts.push s.instSyntheses
      tmpls := tmpls.push s.templates
    if ["let chain", "diamond", "repeated squaring", "composition chain"].contains fam.name then
      unless insts.all (· == insts[0]!) do throwError "{fam.name}: instance syntheses {insts}"
    unless tmpls[2]! == tmpls[3]! && 0 < tmpls[3]! && tmpls[3]! ≤ 8 do
      throwError "{fam.name}: rule templates {tmpls}"

-- wide projections: `Prod.snd (… (Prod.snd x))` is one node wherever it occurs
#eval show MetaM Unit from do
  let some fam := Bench.families.find? (·.name == "wide projections") | throwError "no family"
  for n in [8, 16, 32] do
    let s := (← fwdCheck (← fam.gen n) false (oracle := n ≤ 8)).stats
    unless s.nodes ≤ 3 * n do throwError "wide projections {n}: {s.nodes} nodes"

-- the emitter's visits grow linearly: at n = 512 at most 9 times those at n = 64 (on the product
-- families the output of a node is a tuple that the next node's output body contains: it is
-- registered by pointer and not walked or rebuilt again). On the chain families the emission of a
-- rule instance's output body is compiled once and instantiated by the later nodes: at least half
-- of the nodes at n = 512 are cached, and the visits do not grow at all; with constants (the
-- package then carries the equalities, and a numeral leaf is part of the shape) at least half of
-- the nodes are still cached. The synthesizer alone: the kernel check of a product-typed statement
-- at n = 512 takes minutes.
#eval show MetaM Unit from do
  let rel := ``NumLeanAD.HasFwdFDeriv
  withOptions (synthInstance.maxSize.set · 4096) do
  for name in ["let chain", "diamond", "repeated squaring", "composition chain", "left product",
      "balanced product", "let chain const", "zero chain"] do
    let some fam := Bench.families.find? (·.name == name) | throwError "no family"
    let stats (n : Nat) : MetaM Stats := do
      return (← synthFwd (← Bench.mkPre rel (mkConst ``Real) (← fam.gen n))).stats
    let (s64, s512) := (← stats 64, ← stats 512)
    unless 0 < s64.emitVisits && s512.emitVisits ≤ 9 * s64.emitVisits do
      throwError "{name}: {s64.emitVisits} emit visits at 64, {s512.emitVisits} at 512"
    if !name.endsWith "product" then
      unless 256 ≤ s512.emitCached do throwError "{name}: {s512.emitCached} cached nodes at 512"
    if !name.endsWith "product" && !name.endsWith "const" && name != "zero chain" then
      unless s512.emitVisits ≤ s64.emitVisits + 64 do
        throwError "{name}: {s512.emitVisits} visits at 512"

def elabFn (stx : TSyntax `term) : MetaM Expr :=
  Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)

-- the hand-written forward inputs of `NaiveTest.lean` (the divisions' side conditions
-- `x * x ≠ 0`, `2 ≠ 0` have no discharger here: `silentSides` closes them)
#eval show MetaM Unit from do
  for stx in [
      ← `(fun x : ℝ => x * x + Real.sin x),
      ← `(fun x : ℝ => let y := x * x; y + x),
      ← `(fun x : ℝ × ℝ => (x.1 * x.2, Real.exp x.2)),
      ← `(fun x : ℝ => x / (x * x)),
      ← `(fun x : ℝ => -x - x),
      ← `(fun x : ℝ => x • x),
      ← `(fun x : ℝ => Real.cos (Real.exp (x * x)) / 2),
      ← `(fun x : ℝ × ℝ × ℝ => let y := x.2.1 • x.2.2; (-y, x.1 - y, (3 : ℝ)))] do
    discard <| fwdCheck (← elabFn stx) true (sides := true)

-- nested `let`s, a repeated value, a variable, constants (of a type that has occurred: no
-- synthesis; of a new type: its instances are synthesized once), a rule parameter, a side
-- condition (`x ≠ 0` of `2 / x`, closed by `silentSides`) and an eta-reduced function
#eval show MetaM Unit from do
  let s := (← fwdCheck (← elabFn (← `(fun x : ℝ => let y := (let a := x * x; a + x); y • x)))
    true (sides := true)).stats
  unless s.nodes == 4 do throwError "{s.nodes} nodes"
  let s := (← fwdCheck (← elabFn (← `(fun x : ℝ => let a := x * x; let b := x * x; a + b)))
    true (sides := true)).stats
  unless s.nodes == 3 do throwError "{s.nodes} nodes"
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => x))) true (sides := true)
  -- with the tier on, the zeros of the tangents of the numerals are rewritten and the lemmas'
  -- instances synthesized (and `f'` is no longer `isDefEq` to the naive one): the tier off here
  let s := (← fwdCheck (← elabFn (← `(fun x : ℝ => (x * 2 + 3) * (2 / x) + Real.exp 3 / 2)))
    true (sides := true) (simp := false)).stats
  unless s.instSyntheses == 0 do throwError "{s.instSyntheses} instance syntheses"
  let s := (← fwdCheck (← elabFn (← `(fun x : ℝ => (x, ((3 : ℝ), (4 : ℝ)), ((3 : ℝ), (4 : ℝ))))))
    true (sides := true)).stats
  -- at most once per type and class; since Lean v4.36 `Meta`'s instance cache keeps the entries of
  -- the earlier checks (keyed by the declarations they depend on), so the growth can be `0`
  unless s.instSyntheses ≤ 4 do
    throwError "{s.instSyntheses} instance syntheses"
  discard <| fwdCheck (← elabFn (← `(fun _ : ℝ => (2 : ℝ)))) true (sides := true)
  discard <| fwdCheck (mkConst ``Real.sin) true (sides := true)

-- the five constant families: one kernel check each, no trivial binding, at most `2n` bindings
-- (fewer on `let chain const` once it has a `+ 3` binding, `n ≥ 6`: its tangent is the atom
-- `dy`), the oracle on the raw output agrees with the tier off (`fwdCheck`), the counters are the
-- same at 8 and 32 (a firing rewrite's instance comparisons and syntheses are cached by pointer
-- and by type), the rewritten values grow with the size
#eval show MetaM Unit from do
  for name in ["let chain const", "diamond const", "repeated squaring const",
      "balanced product const", "zero chain"] do
    let some fam := Bench.families.find? (·.name == name) | throwError "no family"
    let mut counts := #[]
    let mut rewrites := #[]
    for n in [2, 4, 8, 32] do
      let r ← fwdCheck (← fam.gen n) false (oracle := n ≤ 8) (fallbacks := true)
      unless Bench.countTrivialLets r.out == 0 do
        throwError "{name} {n}: a trivial binding in{indentExpr r.out}"
      let lets := Bench.countLets r.out
      unless lets ≤ 2 * n && (name != "let chain const" || n < 6 || lets < 2 * n) do
        throwError "{name} {n}: {lets} bindings"
      counts := counts.push (r.stats.isDefEqFallbacks, r.stats.instSyntheses)
      rewrites := rewrites.push r.stats.rewrites
    unless counts[2]! == counts[3]! && 0 < counts[3]!.1 do throwError "{name}: counters {counts}"
    -- on `balanced product const` the constant leaves `x * 2` and `x + 3` are one node each
    -- (shared input), so only the rewrites of these two values count at every size
    unless rewrites[0]! ≤ rewrites[1]! && rewrites[1]! ≤ rewrites[2]!
        && rewrites[2]! ≤ rewrites[3]! && rewrites[0]! < rewrites[3]! do
      throwError "{name}: rewrites {rewrites}"

-- the zero chain collapses: every binding becomes zero and disappears with its dependents
/-- info: fun x x' => (0, 0) -/
#guard_msgs in
#eval show MetaM Unit from do
  let some fam := Bench.families.find? (·.name == "zero chain") | throwError "no family"
  logInfo m!"{(← fwdCheck (← fam.gen 8) false (fallbacks := true)).out}"

-- an unused binding leaves no binding in `f'`: only the two of `x + x`
#eval show MetaM Unit from do
  let r ← fwdCheck (← elabFn (← `(fun x : ℝ => let a := x * x; x + x))) true
  unless Bench.countLets r.out == 2 do throwError "unused: {Bench.countLets r.out} bindings"

-- a missing rule is reported by the rule that was tried, its premise and the subterm
/--
error: data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  √x✝ + x✝
  HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule: premise hf on √x✝: no rule for Real.sqrt
-/
#guard_msgs in
#eval show MetaM Unit from do
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => Real.sqrt x + x))) false

/-! ## Premises under binders: the `pi` rule on a lambda body (scopes and families) -/

/-- A fixture with premises under binders: `fwdCheck` with the tier off (one kernel check, no
`isDefEq` fallback at all, the oracle on the raw output and, with `naive`, the naive synthesizer's
`f'` up to defeq), then with the tier on (a kernel check, the oracle, fallbacks only from a firing
rewrite's instance comparisons, as on the constant families), both entering `scopes` scopes.
Returns the tier-on `f'`. -/
def binderOut (stx : TSyntax `term) (naive : Bool) (scopes : Nat) : MetaM Expr := do
  let f ← elabFn stx
  let r₀ ← fwdCheck f naive (simp := false)
  let r ← fwdCheck f false (fallbacks := true)
  unless r.stats.rewrites > 0 || r.stats.isDefEqFallbacks == 0 do
    throwError "binders: {r.stats.isDefEqFallbacks} isDefEq fallbacks without a rewrite"
  unless r₀.stats.scopes == scopes && r.stats.scopes == scopes do
    throwError "binders: {r₀.stats.scopes} / {r.stats.scopes} scopes"
  return r.out

-- (1) a body under one binder: the child's bindings land inside the materialized lambda (the
-- constant `↑↑i` bound once, as a non-atomic constant is), the tangent `x * 0 + ↑↑i * x'` is
-- simplified by the tier inside the scope, the equiv's application is a computation, bound once
/--
info: fun x x' =>
  let s :=
    (Equiv.arrowProdEquivProdArrow (Fin 3) (fun i => ℝ) fun i => ℝ) fun i =>
      let y₁ := ↑↑i;
      let y₁_1 := x * y₁;
      let y₂ := y₁ * x';
      (y₁_1, y₂);
  s
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => fun i : Fin 3 => x * ((i : ℕ) : ℝ))) true 1}"

-- (2) nested binders are nested scopes: the inner pi node is the outer scope's child; `↑↑i` is a
-- constant of the inner scope, `x * x` a node of the inner scope over the outer `x`
/--
info: fun x x' =>
  let s :=
    (Equiv.arrowProdEquivProdArrow (Fin 2) (fun i => Fin 2 → ℝ) fun i => Fin 2 → ℝ) fun i =>
      let s :=
        (Equiv.arrowProdEquivProdArrow (Fin 2) (fun j => ℝ) fun j => ℝ) fun j =>
          let y₁ := x * x;
          let y₂ := x * x' + x * x';
          let y₁_1 := ↑↑i;
          let y₁ := y₁ + y₁_1;
          (y₁, y₂);
      s;
  s
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => fun i j : Fin 2 => x * x + ((i : ℕ) : ℝ))) true 2}"

-- (3) an outer node as the family: the body `fun i => x` is the `id` leaf, the equiv is applied
-- to `fun i => (x, x')`
/--
info: fun x x' =>
  let s := (Equiv.arrowProdEquivProdArrow (Fin 3) (fun i => ℝ) fun i => ℝ) fun i => (x, x');
  s
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => fun i : Fin 3 => x)) false 1}"

-- (4) a product domain: the projections of `x` are nodes of the scope
#eval show MetaM Unit from do
  let o ← binderOut (← `(fun x : ℝ × ℝ => fun i : Fin 2 => x.1 * x.2)) false 1
  unless Bench.countLets o == 7 do throwError "pi, product: {Bench.countLets o} bindings in{indentExpr o}"

-- a binder of another type than the rule's `Fin n` is reported
/--
error: data_synth: the pi rule of NumLeanAD.HasFwdFDeriv needs a binder of type Fin, in
  fun b => x✝ * x✝
-/
#guard_msgs in
#eval show MetaM Unit from do
  discard <| fwdCheck (← elabFn (← `(fun x : ℝ => fun b : Bool => x * x))) false

/-! ## Binder slots: the sum rule's premise `∀ i, HasFwdFDeriv K (f · i) (f' i)` -/

-- (1) a sum: the body's bindings land inside the summed lambda (the family's closure replayed
-- where the rule's output applies it), the sum itself a computation bound once
/--
info: fun x x' =>
  let s :=
    ∑ i,
      let y₁ := ↑↑i;
      let y₁_1 := x * y₁;
      let y₂ := y₁ * x';
      (y₁_1, y₂);
  s
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => ∑ i : Fin 3, x * ((i : ℕ) : ℝ))) true 1}"

-- (2) nested sums: the inner sum is a node of the outer scope, its slot a nested scope
/--
info: fun x x' =>
  let s :=
    ∑ i,
      let s :=
        ∑ i_1,
          let y₁ := ↑↑i;
          let y₁_1 := x * y₁;
          let y₂ := y₁ * x';
          let y₁ := ↑↑i_1;
          let y₁_2 := x * y₁;
          let y₂_1 := y₁ * x';
          let y₁ := y₁_1 + y₁_2;
          let y₂ := y₂ + y₂_1;
          (y₁, y₂);
      s;
  s
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut
    (← `(fun x : ℝ => ∑ i : Fin 2, ∑ j : Fin 2, (x * ((i : ℕ) : ℝ) + x * ((j : ℕ) : ℝ)))) true 2}"

-- (3) the sum as an operand: its output is an atom of pair type, projected by the next node
/--
info: fun x x' =>
  let s :=
    ∑ i,
      let y₁ := ↑↑i;
      let y₁_1 := x * y₁;
      let y₂ := y₁ * x';
      (y₁_1, y₂);
  let y := s.1;
  let dy := s.2;
  let y₁ := y * x;
  let y₂ := y * x' + x * dy;
  (y₁, y₂)
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => (∑ i : Fin 3, x * ((i : ℕ) : ℝ)) * x)) true 1}"

-- (4) an outer node as the family: the body `x` is the `id` leaf
/--
info: fun x x' =>
  let s := ∑ i, (x, x');
  s
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => ∑ i : Fin 3, x)) true 1}"

-- (5) a let before the sum: the body's node has a root node as a slot
/--
info: fun x x' =>
  let y₁ := x * x;
  let y₂ := x * x' + x * x';
  let s :=
    ∑ i,
      let y₁_1 := ↑↑i;
      let y₁ := y₁ * y₁_1;
      let y₂ := y₁_1 * y₂;
      (y₁, y₂);
  s
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => let y := x * x; ∑ i : Fin 3, y * ((i : ℕ) : ℝ))) true 1}"

-- the instance syntheses do not depend on the size of the sum's body (2 and 8 nodes), with the
-- tier off (none) and on (the rewrites' lemma instances, once per type and class); the constant
-- comes after the product so that the oracle's binding order is the engine's (a non-atomic
-- constant before a non-leaf sibling is bound earlier by the engine than by the oracle on the raw
-- output, at the root as well)
#eval show MetaM Unit from do
  let mut counts := #[]
  for n in [2, 8] do
    let x := mkIdent `x
    let mut body ← `($x:ident)
    for _ in [1:n] do body ← `($body * $x:ident)
    let f ← elabFn (← `(fun $x:ident : ℝ => ∑ i : Fin 3, $body * ((i : ℕ) : ℝ)))
    let r₀ ← fwdCheck f false (simp := false)
    let r ← fwdCheck f false (fallbacks := true)
    unless r₀.stats.nodes == n + 3 do throwError "sum body {n}: {r₀.stats.nodes} nodes"
    counts := counts.push (r₀.stats.instSyntheses, r.stats.instSyntheses, r.stats.isDefEqFallbacks)
  unless counts[0]! == counts[1]! && counts[0]!.1 == 0 do throwError "sum body: counters {counts}"

/-! ## Packed slots: the fold rule's premise `∀ i, HasFwdFDeriv K (fun xa : X×A => f xa.1 xa.2 i) (f' i)` -/

-- (1) a fold whose body uses the accumulator, `x` and the index: the body is visited over the
-- packed domain `xa : ℝ × ℝ` (its projections resolve to `x` and the accumulator `a` where the
-- rule's output applies the family to the pair `(x, a)`), the fold's lambda carries the body's
-- primal and tangent, the fold is a computation bound once (the `let'` of the rule names it `x`),
-- the tangent `y₂ + 0` of the constant is simplified by the tier; the naive synthesizer agrees
/--
info: fun x x' =>
  let x :=
    Fin.foldl 3
      (fun ada i =>
        let a := ada.1;
        let da := ada.2;
        let y₁ := a * x;
        let y₂ := a * x' + x * da;
        let y₁_1 := ↑↑i;
        let y₁ := y₁ + y₁_1;
        (y₁, y₂))
      (x, x');
  let a := x.1;
  let da := x.2;
  (a, da)
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => Fin.foldl 3 (fun acc i => acc * x + ((i : ℕ) : ℝ)) x))
    true 1}"

-- (2) a fold with a non-trivial `init` (a node of the outer scope, its pair the fold's initial
-- accumulator) and a body that does not use the index: `x * x` is a node of the fold's scope
/--
info: fun x x' =>
  let y₁ := x * 2;
  let y₂ := 2 * x';
  let x :=
    Fin.foldl 2
      (fun ada i =>
        let a := ada.1;
        let da := ada.2;
        let y₁ := x * x;
        let y₂ := x * x' + x * x';
        let y₁ := a + y₁;
        let y₂ := da + y₂;
        (y₁, y₂))
      (y₁, y₂);
  let a := x.1;
  let da := x.2;
  (a, da)
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← binderOut (← `(fun x : ℝ => Fin.foldl 2 (fun acc i => acc + x * x) (x * 2))) true 1}"

end
