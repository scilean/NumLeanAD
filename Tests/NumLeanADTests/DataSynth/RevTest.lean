/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Bench.Harness
meta import NumLeanADTests.Bench.Synthesizers
meta import NumLeanADTests.Spike.Rev
meta import NumLeanADTests.DataSynth.Oracle

/-!
# The reverse engine: bodies without lets, let telescopes, the proof's shape, the final matrix of
the four reverse families, the oracle on the raw output
-/

open Lean Meta Elab NumLeanAD.DataSynth NumLeanADTests

/-! ## A rule with three function slots -/

/-- A function of three arguments, for a rule with three function premises. -/
def fma3 (a b c : ℝ) : ℝ := a * b + c

open NumLeanAD in
/-- `fma3` composed with three functions of `x`: the rule of `a * b + c` through the generic
rules of `*` and `+`, whose output is their composition. -/
@[data_synth]
theorem fma3.arg_a0a1a2.HasRevFDerivUpdate_rule {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [AdjointSpace ℝ X] (f g k : X → ℝ) (f' g' k')
    (hf : HasRevFDerivUpdate ℝ f f') (hg : HasRevFDerivUpdate ℝ g g')
    (hk : HasRevFDerivUpdate ℝ k k') :
    HasRevFDerivUpdate ℝ (fun x => fma3 (f x) (g x) (k x))
      (fun x =>
        let' (a, df) := f' x
        let' (b, dg) := g' x
        let' (c, dk) := k' x
        (fma3 a b c, fun dy dx =>
          let dy₁ := (starRingEnd ℝ) a • dy
          let dy₂ := (starRingEnd ℝ) b • dy
          let dx := dg dy₁ dx
          let dx := df dy₂ dx
          let dx := dk dy dx
          dx)) := by
  unfold fma3
  exact HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule _ _ _ _
    (HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule f g f' g' hf hg) hk

meta section

/-- Closes every side condition with `silentSorry`: the hand-written inputs' divisions have
conditions (`x * x ≠ 0`) false at some `x`, which the checks are not about. -/
def silentSides : Discharger := .ofMeta fun e => pure (some (mkSilentSorry e))

/-- Runs `synthRev` on `f : X → Y` for the relation `rel` (the propositional tier on): one kernel
check of `goal f' := proof`, no `isDefEq` fallback unless a rewrite fired (a firing rewrite
compares instances), and the instance cache, emptied before the call, has exactly
`stats.instSyntheses` entries after it. With `sides`,
the side conditions are closed by `silentSides`. -/
def revCheck (f : Expr) (rel : Name := ``NumLeanAD.HasRevFDeriv) (sides := false) :
    MetaM Result := do
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let goal ← Bench.mkPre rel K f
  modifyThe Meta.State fun s => { s with cache := { s.cache with synthInstance := {} } }
  let r ← synthRev goal (discharge? := if sides then some silentSides else none)
  let syntheses := (← getThe Meta.State).cache.synthInstance.toList.length
  unless syntheses == r.stats.instSyntheses do
    throwError "rev: {syntheses} instances synthesized, {r.stats.instSyntheses} counted"
  unless r.stats.rewrites > 0 || r.stats.isDefEqFallbacks == 0 do
    throwError "rev: {r.stats.isDefEqFallbacks} isDefEq fallbacks without a rewrite"
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.revCheck.thm, levelParams := [], type := mkApp goal r.out,
      value := r.proof }
  return r

def elabFn (stx : TSyntax `term) : MetaM Expr :=
  Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)

def rels : List Name := [``NumLeanAD.HasRevFDeriv, ``NumLeanAD.HasRevFDerivUpdate]

-- the canonical shape: the primal lets, then the cotangent lambda with no tuple and no zero (the
-- `0` of the root conversion is rewritten away by the tier)
/--
info: fun x =>
  let y₁ := x * x;
  let y := Real.exp y₁;
  (y, fun dy =>
    let dy := dy * y;
    let dy₁ := (starRingEnd ℝ) x • dy;
    let dy₂ := (starRingEnd ℝ) x • dy;
    let dx := dy₁ + dy₂;
    dx)
-/
#guard_msgs in
#eval show MetaM Unit from do
  let r ← revCheck (← elabFn (← `(fun x : ℝ => Real.exp (x * x))))
  logInfo m!"{r.out}"

-- a rule with three function slots (`fma3`): the three slots visited, the pullback's
-- contributions accumulated in the rule's order
/--
info: fun x =>
  let y₁ := x * x;
  let y := Real.exp x;
  let y₁_1 := fma3 y₁ x y;
  (y₁_1, fun dy =>
    let dy₁ := (starRingEnd ℝ) y₁ • dy;
    let dy₂ := (starRingEnd ℝ) x • dy;
    let dy₁_1 := (starRingEnd ℝ) x • dy₂;
    let dy₂ := (starRingEnd ℝ) x • dy₂;
    let dx := dy₁ + dy₁_1;
    let dx := dx + dy₂;
    let dx := dx + dy * y;
    dx)
-/
#guard_msgs in
#eval show MetaM Unit from do
  let r ← revCheck (← elabFn (← `(fun x : ℝ => fma3 (x * x) x (Real.exp x))))
  logInfo m!"{r.out}"

-- the same for an Update goal: the pullback takes `dz` and the accumulator `dx`, no zero
#eval show MetaM Unit from do
  let r ← revCheck (← elabFn (← `(fun x : ℝ => Real.exp (x * x)))) ``NumLeanAD.HasRevFDerivUpdate
  unless Bench.countLets r.out == 7 && Bench.countTrivialLets r.out == 0 do
    throwError "update: {Bench.countLets r.out} bindings in{indentExpr r.out}"

-- the hand-written reverse inputs of `NaiveTest.lean` without lets, for both relations (the
-- divisions' side conditions closed by `silentSides`)
#eval show MetaM Unit from do
  for stx in [
      ← `(fun x : ℝ => x * x + Real.sin x),
      ← `(fun x : ℝ => -x - x),
      ← `(fun x : ℝ => x • x),
      ← `(fun x : ℝ => x / (x * x)),
      ← `(fun x : ℝ => Real.cos (Real.exp (x * x)) / 2),
      ← `(fun x : ℝ × ℝ => (x.1 * x.2, Real.exp x.2)),
      ← `(fun _ : ℝ => (2 : ℝ))] do
    for rel in rels do
      discard <| revCheck (← elabFn stx) rel (sides := true)
  -- an eta-reduced function, and an outer variable `c` (a constant node), the theorem closed
  -- over it
  let R := mkConst ``Real
  let mul ← mkAppOptM ``HMul.hMul #[R, R, R, none]
  for rel in rels do
    discard <| revCheck (mkConst ``Real.sin) rel
    withLocalDeclD `c R fun c => do
      let f := Expr.lam `x R (mkApp2 mul c (.bvar 0)) .default
      let goal ← Bench.mkPre rel R f
      let r ← synthRev goal
      withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
        { name := `NumLeanADTests.revCheck.outer, levelParams := [],
          type := ← mkForallFVars #[c] (mkApp goal r.out), value := ← mkLambdaFVars #[c] r.proof }

-- let telescopes over the full context (s5.1): the primal lets, then the root pair whose lambda
-- has no tuple, no trivial binding and no `0 + _`
/--
info: fun x =>
  let y₁ := x * x;
  let y₁ := y₁ + x;
  (y₁, fun dy =>
    let dy₁ := (starRingEnd ℝ) x • dy;
    let dy₂ := (starRingEnd ℝ) x • dy;
    let dx := dy + dy₁;
    let dx := dx + dy₂;
    dx)
-/
#guard_msgs in
#eval show MetaM Unit from do
  let r ← revCheck (← elabFn (← `(fun x : ℝ => let y := x * x; y + x)))
  logInfo m!"{r.out}"

-- the same for an Update goal; a product input with a let and a tuple result, for both
-- relations; the let chain, the diamond and repeated squaring at n ∈ {2, 4} for both relations
-- (kernel checks; no count assertion: the full context has tuple sums at n = 4)
#eval show MetaM Unit from do
  let r ← revCheck (← elabFn (← `(fun x : ℝ => let y := x * x; y + x)))
    ``NumLeanAD.HasRevFDerivUpdate
  unless Bench.countTrivialLets r.out == 0 do
    throwError "let, update: a trivial binding in{indentExpr r.out}"
  for rel in rels do
    discard <| revCheck
      (← elabFn (← `(fun x : ℝ × ℝ × ℝ => let y := x.2.1 • x.2.2; (-y, x.1 - y, (3 : ℝ))))) rel
  for name in ["let chain", "diamond", "repeated squaring"] do
    let some fam := Bench.families.find? (·.name == name) | throwError "no family"
    for n in [2, 4] do
      for rel in rels do
        discard <| revCheck (← fam.gen n) rel

/-- The number of subterms of `e` satisfying `p`. -/
partial def countSub (p : Expr → Bool) (e : Expr) : Nat :=
  (if p e then 1 else 0) + match e with
    | .app f a => countSub p f + countSub p a
    | .lam _ t b _ | .forallE _ t b _ => countSub p t + countSub p b
    | .letE _ t v b _ => countSub p t + countSub p v + countSub p b
    | .mdata _ e | .proj _ _ e => countSub p e
    | _ => 0

/-- `0 + _` (the numeral `0`). -/
def isZeroAdd (e : Expr) : Bool :=
  e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 4).isAppOfArity ``OfNat.ofNat 3
    && (e.getArg! 4).getArg! 1 == mkRawNatLit 0

/-- The number of `*` bindings among the top-level lets of `f = fun x => let …; body`. -/
def mulLevels (f : Expr) : Nat :=
  let (vals, _) := peelLets f.bindingBody!
  (vals.filter (·.isAppOfArity ``HMul.hMul 6)).size

-- the final matrix (s5.6, with `sum chain` since phase-5/s6): the reverse families at n ∈ {2, 4, 8, 32} for both relations, one
-- kernel check each (`revCheck`: 0 `isDefEq` fallbacks unless a rewrite fired, the instance
-- syntheses counted); `countLets` exactly `Spike.Rev.expectedLets` on the three let families for
-- `HasRevFDeriv` (let chain and diamond `3n + n % 2`, repeated squaring `4n`: the spike's
-- zeros-removed tape) and one more for the Update goal (`x`'s first update is `dx + v`), at most
-- `3n` on the composition chain (one node per application and `x`); no trivial binding; for
-- `HasRevFDeriv` exactly one `Prod.mk` (the root pair) and no `0 + _`; instance syntheses and rule
-- templates equal at n = 8 and 32 (no `emitCached` assertion: reverse emissions are not compiled,
-- s4); on the diamond at n = 8 the accumulation: the `HSMul.hSMul` applications in `f'` are exactly
-- twice the `*` levels (each pullback forced once: `dy₁ := conj a • dy`, `dy₂ := conj b • dy`)
#eval show MetaM Unit from do
  for name in Bench.reverseFamilies do
    let some fam := Bench.families.find? (·.name == name) | throwError "no family"
    for rel in rels do
      let update := rel == ``NumLeanAD.HasRevFDerivUpdate
      let mut counters := #[]
      for n in [2, 4, 8, 32] do
        let f ← fam.gen n
        let r ← revCheck f rel
        -- the lift's `hp₁` is proved (s4): no `sorry` term in the proof, so `addDecl` does not scan it
        if r.proof.hasSorry then throwError "{name} {n} {rel}: a `sorry` in the proof"
        let lets := Bench.countLets r.out
        if name == "composition chain" then
          unless r.stats.nodes == n + 1 do throwError "{name} {n} {rel}: {r.stats.nodes} nodes"
          unless lets ≤ 3 * n do throwError "{name} {n} {rel}: {lets} output bindings"
        else if name == "sum chain" then
          -- the chain (and the index cast) once in the sum and once in the fold: `4n + 4`, linear
          unless lets == 4 * n + 4 do throwError "{name} {n} {rel}: {lets} output bindings"
          unless r.stats.nodes == n + 3 do throwError "{name} {n} {rel}: {r.stats.nodes} nodes"
        else
          let expected := Spike.Rev.expectedLets name n + if update then 1 else 0
          unless lets == expected do
            throwError "{name} {n} {rel}: {lets} bindings, the tape has {expected}:{indentExpr r.out}"
        unless Bench.countTrivialLets r.out == 0 do
          throwError "{name} {n} {rel}: a trivial binding in{indentExpr r.out}"
        unless update do
          unless countSub (·.isAppOfArity ``Prod.mk 4) r.out == 1 && countSub isZeroAdd r.out == 0 do
            throwError "{name} {n}: a tuple or a `0 + _` in{indentExpr r.out}"
        if name == "diamond" && n == 8 then
          let smuls := countSub (·.isAppOfArity ``HSMul.hSMul 6) r.out
          unless smuls == 2 * mulLevels f do
            throwError "diamond 8 {rel}: {smuls} smul applications for {mulLevels f} `*` levels"
        counters := counters.push (r.stats.instSyntheses, r.stats.templates)
      unless counters[2]! == counters[3]! do
        throwError "{name} {rel}: instance syntheses and templates at 8 and 32: {counters}"

/-- The oracle (s5.6): the raw output (`synthRev … (normalize := false)`: every node's and level's
output bound as `let p := <the rule's output body>`, the context tuples too, nothing forced), kernel-
checked, then normalized by `Oracle.normalizeCore`, agrees literally with the engine's output with
the tier off (`simp := false`). No `sparse` pin (as `Spike/RevTest.tapeCheck` needs on the spike's
raw output) was needed: the engine's raw pullbacks have no tuple-valued sums, since the operands
are single Update projection rules over the live context and the lift's `p₁`, `p₂`, `q` are
beta-reduced into projection chains at instantiation. -/
def oracleCheck (f : Expr) (rel : Name) : MetaM Unit := do
  let K := mkConst ``Real
  withOptions (synthInstance.maxSize.set · 4096) do
  let goal ← Bench.mkPre rel K f
  let raw ← synthRev goal (normalize := false)
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.revCheck.raw, levelParams := [], type := mkApp goal raw.out,
      value := raw.proof }
  let eng ← synthRev goal (simp := false)
  let nrm := Oracle.normalizeCore raw.out
  unless Oracle.agree nrm eng.out do
    throwError "oracle ({rel}): the normalized raw output{indentExpr nrm}\ndiffers from the \
      engine's with the tier off{indentExpr eng.out}"

-- the oracle on the three let families at n ∈ {2, 4, 8} and the s5.1 let inputs, both relations
#eval show MetaM Unit from do
  for rel in rels do
    oracleCheck (← elabFn (← `(fun x : ℝ => let y := x * x; y + x))) rel
    oracleCheck (← elabFn (← `(fun x : ℝ × ℝ × ℝ => let y := x.2.1 • x.2.2; (-y, x.1 - y, (3 : ℝ)))))
      rel
    for name in ["let chain", "diamond", "repeated squaring"] do
      let some fam := Bench.families.find? (·.name == name) | throwError "no family"
      for n in [2, 4, 8] do
        oracleCheck (← fam.gen n) rel

/-- Walks the spine of a reverse proof, one flat telescope of lets and haves; returns the number
of opaque aliases `let F := (sealed v).1` (the continuations), whether each is followed by its
equation `dF := (sealed v).2` at the same `sealed v`, and the head constant of the root. -/
def spine (proof : Expr) : Nat × Bool × Option Name := Id.run do
  let mut body := proof
  let mut opaques := 0
  let mut paired := true
  repeat
    if body.isLet then
      let v := body.letValue!
      if v.isAppOfArity ``Subtype.val 3 && v.appArg!.isAppOfArity ``NumLeanAD.DataSynth.sealed 2 then
        opaques := opaques + 1
        -- under `F`, the equation's `sealed v` is the alias's lifted over no loose variable of it
        let next := body.letBody!
        unless next.isLet && next.letValue!.isAppOfArity ``Subtype.property 3
            && next.letValue!.appArg! == v.appArg!.liftLooseBVars 0 1 do
          paired := false
      body := body.letBody!
    else if body.isMData then
      body := body.mdataExpr!
    else
      break
  return (opaques, paired, body.getAppFn.constName?)

/-- The head of the value of the root's output equation `e'₀` (s5.4): `B` is the last argument of
the `revTransport` application at the end of the spine, `fun x => <telescope>; e_root` with
`e_root := Eq.trans e' …` (`rootEq`), whose `e'` is resolved through the telescope's binders, and
once more through the root conversion's `congrSlots₁ … e'` for a `HasRevFDeriv` goal. -/
def rootOutEqHead (proof : Expr) : Option Name := Id.run do
  let mut body := proof
  repeat
    if body.isLet then body := body.letBody!
    else if body.isMData then body := body.mdataExpr!
    else break
  unless body.isAppOfArity ``NumLeanAD.DataSynth.revTransport 11 do return none
  let .lam _ _ tele _ := body.appArg! | return none
  -- the binders' values in order, through the inner block `@id T …` of the split telescope; a
  -- `bvar i` inside binder `j` refers to binder `j - 1 - i`
  let mut vals : Array Expr := #[]
  let mut t := tele
  repeat
    if t.isLet then
      vals := vals.push t.letValue!
      t := t.letBody!
    else if t.isMData then t := t.mdataExpr!
    else if t.isAppOfArity ``id 2 then t := t.appArg!
    else break
  let .bvar i := t | return none
  let resolve (j : Nat) (e : Expr) : Option (Nat × Expr) :=
    match e with
    | .bvar i => if i < j then some (j - 1 - i, vals[j - 1 - i]!) else none
    | _ => none
  let some (j, eRoot) := resolve vals.size (.bvar i) | return none
  unless eRoot.isAppOfArity ``Eq.trans 6 do return none
  let some (j, v) := resolve j (eRoot.getArg! 4) | return none
  let v ← if v.isAppOfArity ``NumLeanAD.DataSynth.congrSlots₁ 6 then
      match resolve j (v.getArg! 5) with
      | some (_, v) => pure v
      | none => return none
    else pure v
  return v.getAppFn.constName?

-- the proof's spine: one flat telescope with exactly `n` opaque continuation aliases, each with
-- its equation, before the `revTransport` root on the three families at n ∈ {2, 4, 8, 16} for both
-- relations, kernel-checked; the root's output equation `e'₀` is the congruence chain (s5.4: an
-- `Eq.trans`, no longer `Eq.refl`)
#eval show MetaM Unit from do
  for name in ["let chain", "diamond", "repeated squaring"] do
    let some fam := Bench.families.find? (·.name == name) | throwError "no family"
    for n in [2, 4, 8, 16] do
      for rel in rels do
        let r ← revCheck (← fam.gen n) rel
        let (opaques, paired, root) := spine r.proof
        unless opaques == n && paired && root == some ``NumLeanAD.DataSynth.revTransport do
          throwError "{name} {n} {rel}: {opaques} opaque aliases (paired: {paired}), root {root}"
        unless rootOutEqHead r.proof == some ``Eq.trans do
          throwError "{name} {n} {rel}: the root's output equation is {rootOutEqHead r.proof}"

/-- Synthesis plus the kernel check on the family `name` at `n` through the harness (`Bench.fast`,
`HasRevFDeriv`), median of three. -/
def revTime (name : String) (n : Nat) : MetaM Float := do
  let some fam := Bench.families.find? (·.name == name) | throwError "no family"
  let (rel, K) := (``NumLeanAD.HasRevFDeriv, mkConst ``Real)
  let f ← fam.gen n
  let pre ← Bench.mkPre rel K f
  let mut ts := #[]
  for _ in [0:3] do
    let some (ms, _) ← Bench.runOnce Bench.fast rel K f pre | throwError "rev: timeout at n = {n}"
    ts := ts.push ms
  return Bench.median ts

-- the 32 → 64 smoke: synthesis plus the kernel check on the three let families, not printed
-- (timings belong to `Benchmarks/scripts/bench.sh`); the let chain's ratio asserted below 4 (s5.5, as the
-- spike's)
#eval show MetaM Unit from do
  for name in ["let chain", "diamond", "repeated squaring"] do
    let (t32, t64) := (← revTime name 32, ← revTime name 64)
    if name == "let chain" then
      unless t64 / t32 < 4 do throwError "let chain: ratio {Bench.fmt (t64 / t32) 2} is not below 4"

-- the emitter's visits (s5.5): synthesis only, at n = 64 and 512 on the three let families, at
-- most 9× apart (every pullback closure is replayed once, the cotangents passed as values)
-- (the last level of the first two drops two entries at once, a whole part of the context: one
-- projection, not one per entry)
/--
info: let chain: emitter visits 45523 at n = 64, 367635 at n = 512
---
info: diamond: emitter visits 45523 at n = 64, 367635 at n = 512
---
info: repeated squaring: emitter visits 70930 at n = 64, 566866 at n = 512
-/
#guard_msgs in
#eval show MetaM Unit from do
  for name in ["let chain", "diamond", "repeated squaring"] do
    let some fam := Bench.families.find? (·.name == name) | throwError "no family"
    let mut vs := #[]
    for n in [64, 512] do
      let goal ← Bench.mkPre ``NumLeanAD.HasRevFDeriv (mkConst ``Real) (← fam.gen n)
      let r ← withOptions (synthInstance.maxSize.set · 4096) (synthRev goal)
      vs := vs.push r.stats.emitVisits
    unless vs[1]! ≤ 9 * vs[0]! do throwError "{name}: emitter visits {vs} at n = 64 and 512"
    logInfo m!"{name}: emitter visits {vs[0]!} at n = 64, {vs[1]!} at n = 512"

-- premises under binders (s5): the sum, the pi rule, a sum under a let, nested sums and an outer
-- node as the family, and (s7) folds, whose packed premise is over the domain `ℝ × ℝ`, for both
-- relations, kernel-checked (`revCheck`: 0 `isDefEq` fallbacks unless a rewrite fired, which the
-- let level's cotangent has), at most 2 fallbacks, no trivial binding; the counters do not depend
-- on the size of the sum's body (2 and 8 nodes)
#eval show MetaM Unit from do
  for stx in [
      ← `(fun x : ℝ => ∑ i : Fin 3, x * ((i : ℕ) : ℝ)),
      ← `(fun x : ℝ => fun i : Fin 3 => x * ((i : ℕ) : ℝ)),
      ← `(fun x : ℝ => let y := Real.exp x; ∑ i : Fin 2, y * ((i : ℕ) : ℝ)),
      ← `(fun x : ℝ => ∑ i : Fin 2, ∑ j : Fin 2, x * ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)),
      ← `(fun x : ℝ => ∑ i : Fin 3, x),
      ← `(fun x : ℝ => (∑ i : Fin 3, x * ((i : ℕ) : ℝ)) * x),
      ← `(fun x : ℝ => Fin.foldl 3 (fun acc i => acc * x + ((i : ℕ) : ℝ)) x),
      ← `(fun x : ℝ => Fin.foldl 2 (fun acc i => acc + x * x) (x * 2)),
      ← `(fun x : ℝ => let y := Real.exp x; Fin.foldl 2 (fun acc i => acc * y) x)] do
    for rel in rels do
      let r ← revCheck (← elabFn stx) rel
      unless r.stats.isDefEqFallbacks ≤ 2 && Bench.countTrivialLets r.out == 0 do
        throwError "binders: {r.stats.isDefEqFallbacks} fallbacks, \
          {Bench.countTrivialLets r.out} trivial bindings in{indentExpr r.out}"
  let mut counts := #[]
  for n in [2, 8] do
    let x := mkIdent `x
    let mut body ← `($x:ident)
    for _ in [1:n] do body ← `($body * $x:ident)
    let r ← revCheck (← elabFn (← `(fun $x:ident : ℝ => ∑ i : Fin 3, $body * ((i : ℕ) : ℝ))))
    unless r.stats.nodes == n + 3 && r.stats.scopes == 1 do
      throwError "sum body {n}: {r.stats.nodes} nodes, {r.stats.scopes} scopes"
    counts := counts.push (r.stats.isDefEqFallbacks, r.stats.instSyntheses, r.stats.templates)
  unless counts[0]! == counts[1]! do throwError "sum body: counters {counts}"

end
