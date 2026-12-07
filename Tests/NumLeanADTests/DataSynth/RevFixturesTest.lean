/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
    let dx₂₂ := dz * y;
    let dy₁ := (starRingEnd ℝ) y₁ • dy_1;
    let dy₂ := (starRingEnd ℝ) y₁_1 • dy_1;
    let dx₂ := dx₂₂ + dy₁;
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

/-! ## Premises under binders (s5): sums and pi, the family's pullback forced once -/

-- (7) a sum: the primal is the sum of the family's primal program, the pullback the fold over the
-- family's tape (inlined, the constant `↑↑i` bound once inside the fold's lambda), from `0`
/--
info: fun x =>
  let y₁ :=
    ∑ i,
      let y₁ := ↑↑i;
      let y₁ := x * y₁;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl 3
        (fun dx i =>
          let y₁ := ↑↑i;
          let dy₂ := (starRingEnd ℝ) y₁ • dy;
          let dx := dx + dy₂;
          dx)
        0;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => ∑ i : Fin 3, x * ((i : ℕ) : ℝ)))}"

-- (8) the same for the accumulating relation: the fold starts from the accumulator `dx`
/--
info: fun x =>
  let y₁ :=
    ∑ i,
      let y₁ := ↑↑i;
      let y₁ := x * y₁;
      y₁;
  (y₁, fun dy dx =>
    let dx :=
      Fin.foldl 3
        (fun dx i =>
          let y₁ := ↑↑i;
          let dy₂ := (starRingEnd ℝ) y₁ • dy;
          let dx := dx + dy₂;
          dx)
        dx;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => ∑ i : Fin 3, x * ((i : ℕ) : ℝ))) ``NumLeanAD.HasRevFDerivUpdate}"

-- (9) the pi rule: the primal is the family's primal as a function of `i`, the pullback the fold
-- of the family's tape on `dy i`
/--
info: fun x =>
  (fun i =>
    let y₁ := ↑↑i;
    let y₁ := x * y₁;
    y₁,
    fun dy =>
    let dx :=
      Fin.foldl 3
        (fun dx i =>
          let y₁ := ↑↑i;
          let dyi := dy i;
          let dy₂ := (starRingEnd ℝ) y₁ • dyi;
          let dx := dx + dy₂;
          dx)
        0;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => fun i : Fin 3 => x * ((i : ℕ) : ℝ)))}"

-- (10) a sum under a let level: the sum's fold is the body level's pullback, composed with the
-- let's value's (`exp`); the context variable `y` is the family's slot
/--
info: fun x =>
  let y := Real.exp x;
  let y₁ :=
    ∑ i,
      let y₁ := ↑↑i;
      let y₁ := y * y₁;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl 2
        (fun dx i =>
          let y₁ := ↑↑i;
          let dy₂ := (starRingEnd ℝ) y₁ • dy;
          let dx := dx + dy₂;
          dx)
        0;
    let dx := dx * y;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => let y := Real.exp x; ∑ i : Fin 2, y * ((i : ℕ) : ℝ)))}"

-- (11) nested sums: the inner sum is a node of the outer scope, its fold replayed inside the
-- outer fold's lambda with the chain through both constants
/--
info: fun x =>
  let y₁ :=
    ∑ i,
      let y₁ :=
        ∑ i_1,
          let y₁ := ↑↑i;
          let y₁ := x * y₁;
          let y₁_1 := ↑↑i_1;
          let y₁ := y₁ * y₁_1;
          y₁;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl 2
        (fun dx i =>
          let dx :=
            Fin.foldl 2
              (fun dx i_1 =>
                let y₁ := ↑↑i;
                let y₁_1 := ↑↑i_1;
                let dy₂ := (starRingEnd ℝ) y₁_1 • dy;
                let dy₂ := (starRingEnd ℝ) y₁ • dy₂;
                let dx := dx + dy₂;
                dx)
              dx;
          dx)
        0;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut
    (← `(fun x : ℝ => ∑ i : Fin 2, ∑ j : Fin 2, x * ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)))}"

/-! ## Packed slots (s7): folds, the body's pullback over the packed domain `ℝ × ℝ` -/

-- (12) a fold: the primal is the fold of the body's primal program paired with the accumulated
-- pullback (the rule's `(b, fun da dx => …)`), the body's tape (over the packed domain, forced
-- once) inlined in the fold's lambda at the pair `(dx, 0)`, so the contribution to `x` is
-- accumulated into `dx` and the one to the accumulator starts from `0` (the tier is off inside
-- the materialized lambda, so `0 + dy₂` stays); the final pullback runs the fold's and `init`'s
/--
info: fun x =>
  let x :=
    Fin.foldl 3
      (fun adf i =>
        let a := adf.1;
        let df := adf.2;
        let y₁ := a * x;
        let y₁_1 := ↑↑i;
        let y₁ := y₁ + y₁_1;
        (y₁, fun da dx =>
          let dy₁ := (starRingEnd ℝ) a • da;
          let dy₂ := (starRingEnd ℝ) x • da;
          let dx₁ := dx + dy₁;
          let dx₂ := 0 + dy₂;
          let x := df dx₂ dx₁;
          let da := x.1;
          let dx := x.2;
          (da, dx)))
      (x, fun da dx => (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun dy =>
    let x := df dy 0;
    let da := x.1;
    let dx := x.2;
    let dx := dx + da;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => Fin.foldl 3 (fun acc i => acc * x + ((i : ℕ) : ℝ)) x))}"

-- (13) the same for the accumulating relation: the final pullback starts the fold's from the
-- accumulator `dx`
/--
info: fun x =>
  let x :=
    Fin.foldl 3
      (fun adf i =>
        let a := adf.1;
        let df := adf.2;
        let y₁ := a * x;
        let y₁_1 := ↑↑i;
        let y₁ := y₁ + y₁_1;
        (y₁, fun da dx =>
          let dy₁ := (starRingEnd ℝ) a • da;
          let dy₂ := (starRingEnd ℝ) x • da;
          let dx₁ := dx + dy₁;
          let dx₂ := 0 + dy₂;
          let x := df dx₂ dx₁;
          let da := x.1;
          let dx := x.2;
          (da, dx)))
      (x, fun da dx => (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun da dx =>
    let x := df da dx;
    let da := x.1;
    let dx := x.2;
    let dx := dx + da;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => Fin.foldl 3 (fun acc i => acc * x + ((i : ℕ) : ℝ)) x))
    ``NumLeanAD.HasRevFDerivUpdate}"

-- (14) a fold with a non-trivial `init`: its pullback (`• 2`) runs after the fold's
/--
info: fun x =>
  let y₁ := x * 2;
  let x :=
    Fin.foldl 2
      (fun adf i =>
        let a := adf.1;
        let df := adf.2;
        let y₁ := x * x;
        let y₁ := a + y₁;
        (y₁, fun da dx =>
          let dx₂ := 0 + da;
          let dy₁ := (starRingEnd ℝ) x • da;
          let dy₂ := (starRingEnd ℝ) x • da;
          let dx₁ := dx + dy₁;
          let dx₁ := dx₁ + dy₂;
          let x := df dx₂ dx₁;
          let da := x.1;
          let dx := x.2;
          (da, dx)))
      (y₁, fun da dx => (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun dy =>
    let x := df dy 0;
    let da := x.1;
    let dx := x.2;
    let dy₂ := (starRingEnd ℝ) 2 • da;
    let dx := dx + dy₂;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => Fin.foldl 2 (fun acc i => acc + x * x) (x * 2)))}"


-- (15) a value used more than once is let-bound by the engine (E16): the fold's result consumed
-- as `a.1 + a.2` is pulled back once, on the summed cotangent `(dy, dy)`, whether the program
-- writes the `let` or not (the zeta-reduced form of (16) gives the same output)
/--
info: fun x =>
  let x :=
    Fin.foldl 3
      (fun adf i =>
        let a := adf.1;
        let df := adf.2;
        let x₁ := a.1;
        let x₁_1 := x.1;
        let y₁ := x₁ * x₁_1;
        let x₁_2 := a.2;
        let x₁_3 := x.2;
        let y₁_1 := x₁_3 * x₁;
        let y₁_2 := x₁_2 + y₁_1;
        ((y₁, y₁_2), fun da dx =>
          let dy := da.1;
          let dz := da.2;
          let dy₁ := (starRingEnd ℝ) x₁ • dy;
          let dy₂ := (starRingEnd ℝ) x₁_1 • dy;
          let dx' := dx.1;
          let dy' := dx.2;
          let dx₁₁ := dx' + dy₁;
          let dx₂₁ := 0 + dy₂;
          let dx₂₂ := 0 + dz;
          let dy₁ := (starRingEnd ℝ) x₁_3 • dz;
          let dy₂ := (starRingEnd ℝ) x₁ • dz;
          let dx₂₁ := dx₂₁ + dy₁;
          let dx₁₂ := dy' + dy₂;
          let x := df (dx₂₁, dx₂₂) (dx₁₁, dx₁₂);
          let da := x.1;
          let dx := x.2;
          (da, dx)))
      (x, fun da dx => (da, dx));
  let a := x.1;
  let df := x.2;
  let y₁ := a.1;
  let y₁_1 := a.2;
  let y₁ := y₁ + y₁_1;
  (y₁, fun dy =>
    let x := df (dy, dy) 0;
    let da := x.1;
    let dx := x.2;
    let dx := dx + da;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  let step ← `(fun (s : ℝ × ℝ) (i : Fin 3) => (s.1 * x.1, s.2 + x.2 * s.1))
  let f₁ ← `(fun x : ℝ × ℝ => let a := Fin.foldl 3 $step x; a.1 + a.2)
  let f₂ ← `(fun x : ℝ × ℝ => (Fin.foldl 3 $step x).1 + (Fin.foldl 3 $step x).2)
  let (o₁, o₂) := (← revOut f₁, ← revOut f₂)
  unless o₁ == o₂ do throwError "the let form and the zeta-reduced form differ"
  logInfo m!"{o₁}"

-- (16) the same for a value used twice outside projections: `(exp x - x) * (exp x - x)` pulls
-- back through `exp` once, on `dy₁ + dy₂`
/--
info: fun x =>
  let y := Real.exp x;
  let y₁ := y - x;
  let y₁_1 := y₁ * y₁;
  (y₁_1, fun dy =>
    let dy₁ := (starRingEnd ℝ) y₁ • dy;
    let dy₂ := (starRingEnd ℝ) y₁ • dy;
    let dx := dy₁ + dy₂;
    let dx_1 := dx * y;
    let dx := -dx;
    let dx := dx_1 + dx;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  logInfo m!"{← revOut (← `(fun x : ℝ => (Real.exp x - x) * (Real.exp x - x)))}"

end
