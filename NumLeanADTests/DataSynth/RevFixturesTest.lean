module

import NumLeanAD
meta import NumLeanADTests.Bench.Harness

/-!
# User-level fixtures of reverse mode

The shapes `synthRev` gives on the canonical programs: the primal bindings outside, the cotangent
bindings inside the pair's lambda, no tuple-valued binding, no trivial binding and no `0 + _`.
Every output is kernel-checked by `revOut`; the `sorry` warnings are the `proj` rule's side
condition `hp₁`, which the engine discharges with `sorry` (dropped by `#guard_msgs`).
-/

open Lean Meta Elab NumLeanAD NumLeanAD.DataSynth NumLeanADTests

meta section

/-- Synthesizes `rel ℝ f _` (tier on) for the function `stx`, kernel-checks the proof, asserts no
trivial binding and returns `f'`, which `#guard_msgs` prints. -/
def revOut (stx : TSyntax `term) (rel : Name := ``NumLeanAD.HasRevFDeriv) : MetaM Expr := do
  let f ← Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)
  let goal ← Bench.mkPre rel (mkConst ``Real) f
  let r ← withOptions (synthInstance.maxSize.set · 4096) <| synthRev goal
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.revFixtures.thm, levelParams := [], type := mkApp goal r.out,
      value := r.proof }
  unless Bench.countTrivialLets r.out == 0 do throwError "a trivial binding in{indentExpr r.out}"
  return r.out

-- (1) the canonical case: a primal `let y := Real.exp x` (no pair-valued binding), `exp`'s pullback
-- `dy * y` inlined in the cotangent lambda, the two contributions to `y` accumulated, no `0 +`
/--
info: fun x =>
  let y := Real.exp x;
  let y₁ := y * y;
  (y₁, fun dy =>
    let dy₁ := (starRingEnd ℝ) y • dy;
    let dy₂ := (starRingEnd ℝ) y • dy;
    let dx := dy₁ + dy₂;
    let dx := dx * y;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => let y := Real.exp x; y * y))}"

-- (2) a context variable used by the value and the body: `x` receives three contributions, the
-- first of which (`dy`) is not added to a zero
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
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => let y := x * x; y + x))}"

-- (3) constants: the pullback of `+ 3` is the identity (no `* 0`), the one of `x * 2` has only the
-- `2` factor
/--
info: fun x =>
  let y₁ := x * 2;
  let y₁ := y₁ + 3;
  let y₁_1 := y₁ * y₁;
  (y₁_1, fun dy =>
    let dy₁ := (starRingEnd ℝ) y₁ • dy;
    let dy₂ := (starRingEnd ℝ) y₁ • dy;
    let dx := dy₁ + dy₂;
    let dy₂ := (starRingEnd ℝ) 2 • dx;
    dy₂)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => let a := x * 2; let b := a + 3; b * b))}"

-- (4) an unused binding leaves no primal and no cotangent binding
/--
info: fun x =>
  let y₁ := x + x;
  (y₁, fun dy =>
    let dx := dy + dy;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => let a := x * x; x + x))}"

-- (5) a product input and a product output: the cotangent of the result is split once, the
-- cotangent of `x` is the pair of its two accumulated components, no tuple is rebuilt per step
-- (the primal `x.2` is bound twice, once by the value of `y` and once by the body's `exp`)
/--
info: fun x =>
  let y₁ := x.1;
  let y₁_1 := x.2;
  let y₁_2 := y₁ * y₁_1;
  let x₁ := x.2;
  let y := Real.exp x₁;
  ((y₁_2, y), fun dy =>
    let dy_1 := dy.1;
    let dz := dy.2;
    let dy := dz * y;
    let dy₁ := (starRingEnd ℝ) y₁ • dy_1;
    let dy₂ := (starRingEnd ℝ) y₁_1 • dy_1;
    let dx₂ := dy + dy₁;
    (dy₂, dx₂))
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ × ℝ => let y := x.1 * x.2; (y, Real.exp x.2)))}"

-- (6) the accumulating relation: the cotangent lambda takes the accumulator `dx`, whose first
-- update is `dx + dz` and which is never added to a zero
/--
info: fun x =>
  let y₁ := x * x;
  let y₁ := y₁ + x;
  (y₁, fun dz dx =>
    let dx₂ := dx + dz;
    let dy₁ := (starRingEnd ℝ) x • dz;
    let dy₂ := (starRingEnd ℝ) x • dz;
    let dx := dx₂ + dy₁;
    let dx := dx + dy₂;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => let y := x * x; y + x)) ``NumLeanAD.HasRevFDerivUpdate}"

end
