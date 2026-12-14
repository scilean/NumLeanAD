/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Bench.Harness

/-!
# Ported tests of SciLean's `data_synth` (`Test/data_synth/basic.lean`, `hasrevfderiv.lean`)

`R ↦ ℝ`, `Idx n ↦ Fin n`, `i.1.toNat ↦ ((i : ℕ) : ℝ)`, `X ↦ ℝ`. Each case is synthesized by the
engine (the tier on), its proof kernel-checked, and `f'` pinned: printed under
`#guard_msgs (info, drop warning)` (the `sorry` warnings are the `proj` rule's side condition
`hp₁`), or, for the long outputs, as the number of bindings and the hash of the term; then
`∃ f', R ℝ f f'` is closed by `data_synth`. The outputs are this engine's normal forms, not
SciLean's text (names and splitting differ). The local-hypothesis cases are in `LocalHypTest`.

Not ported: `let _ : Nat := 42; x`, and `match` on a pair (no rule for
`match`).
-/

open Lean Meta Elab NumLeanAD NumLeanAD.DataSynth NumLeanADTests

meta section

/-- Synthesizes `rel ℝ f _` for the source `src` (with `x₀ : ℝ` in the context if `x₀`), kernel-checks
the proof, asserts no trivial binding and logs `f'` (`full`) or its binding count and hash. -/
def portOut (src : String) (rel : Name) (x₀ : Bool := false) (full : Bool := true) : MetaM Unit := do
  let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term src)
  let go (xs : Array Expr) : MetaM Unit := do
    let f ← Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)
    let goal ← Bench.mkPre rel (mkConst ``Real) f
    let r ← withOptions (synthInstance.maxSize.set · 4096) <| synthRev goal
    withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
      { name := `NumLeanADTests.ported.thm, levelParams := [],
        type := ← mkForallFVars xs (mkApp goal r.out), value := ← mkLambdaFVars xs r.proof }
    unless Bench.countTrivialLets r.out == 0 do throwError "a trivial binding in{indentExpr r.out}"
    if full then logInfo m!"{r.out}"
    else logInfo m!"{Bench.countLets r.out} bindings, hash {r.out.hash}"
  if x₀ then withLocalDeclD `x₀ (mkConst ``Real) fun x => go #[x] else go #[]

end

-- `HasRevFDerivUpdate`

/--
info: fun x =>
  (x, fun dx dx' =>
    let dx := dx' + dx;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => x" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => x) f' := ⟨_, by data_synth⟩

/--
info: fun x => (x₀, fun x dx => dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun _ : ℝ => x₀" ``NumLeanAD.HasRevFDerivUpdate (x₀ := true)
example (x₀ : ℝ) : ∃ f', HasRevFDerivUpdate ℝ (fun _ : ℝ => x₀) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := 42 * x;
  (y₁, fun dy dx =>
    let dy₁ := (starRingEnd ℝ) 42 • dy;
    let dx := dx + dy₁;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "let c : ℝ := 42; fun x : ℝ => c * x" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (let c : ℝ := 42; fun x : ℝ => c * x) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := x₀ + x;
  let y₁ := x + y₁;
  (y₁, fun dz dx =>
    let dx₂ := dx + dz;
    let dx := dx₂ + dz;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => let y := x₀ + x; x + y" ``NumLeanAD.HasRevFDerivUpdate (x₀ := true)
example (x₀ : ℝ) : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => let y := x₀ + x; x + y) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  (x, fun dx dx' =>
    let dx := dx' + dx;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => let _ := x; x" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => let _ := x; x) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  (fun i =>
    let y₁ := ↑↑i;
    let y₁ := y₁ • x;
    y₁,
    fun dy dx =>
    let dx :=
      Fin.foldl 3
        (fun dx i =>
          let y₁ := ↑↑i;
          let dyi := dy i;
          let dx_1 := (starRingEnd ℝ) y₁ • dyi;
          let dx := dx + dx_1;
          dx)
        dx;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun (x : ℝ) (i : Fin 3) => ((i : ℕ) : ℝ) • x" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun (x : ℝ) (i : Fin 3) => ((i : ℕ) : ℝ) • x) f' := ⟨_, by data_synth⟩

/-- info: 9 bindings, hash 857927629 -/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun (x : ℝ) (i j : Fin 3) => ((i : ℕ) + (j : ℕ) : ℝ) • x" ``NumLeanAD.HasRevFDerivUpdate (full := false)
example : ∃ f', HasRevFDerivUpdate ℝ (fun (x : ℝ) (i j : Fin 3) => ((i : ℕ) + (j : ℕ) : ℝ) • x) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  (x, fun dx dx' =>
    let dx := dx' + dx;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => let y := x; y" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => let y := x; y) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := x * x;
  let y₁_1 := y₁ * x;
  let y₁_2 := y₁_1 * x;
  let y₁_3 := y₁_2 * x;
  (y₁_3, fun dy dx =>
    let dy₁ := (starRingEnd ℝ) y₁_2 • dy;
    let dy₂ := (starRingEnd ℝ) x • dy;
    let dx := dx + dy₁;
    let dy₁ := (starRingEnd ℝ) y₁_1 • dy₂;
    let dy₂ := (starRingEnd ℝ) x • dy₂;
    let dx := dx + dy₁;
    let dy₁ := (starRingEnd ℝ) y₁ • dy₂;
    let dy₂ := (starRingEnd ℝ) x • dy₂;
    let dx := dx + dy₁;
    let dy₁ := (starRingEnd ℝ) x • dy₂;
    let dy₂ := (starRingEnd ℝ) x • dy₂;
    let dx := dx + dy₁;
    let dx := dx + dy₂;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => x * x * x * x * x" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => x * x * x * x * x) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := x ^ 2;
  (y₁, fun dy dx =>
    let dz := (starRingEnd ℝ) (2 * x) * dy;
    let dx := dx + dz;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => x ^ 2" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => x ^ 2) f' := ⟨_, by data_synth⟩

/-- info: 21 bindings, hash 3343460331 -/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ × ℝ => x.1 * x.2 * x.1 * x.1 * x.2" ``NumLeanAD.HasRevFDerivUpdate (full := false)
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ × ℝ => x.1 * x.2 * x.1 * x.1 * x.2) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := x.1;
  let y₁_1 := x.2;
  let x₁ := y₁_1.1;
  let y₁_2 := y₁ * x₁;
  (y₁_2, fun dy dx =>
    let dy₁ := (starRingEnd ℝ) y₁ • dy;
    let dy₂ := (starRingEnd ℝ) x₁ • dy;
    let dx₁ := dx.1;
    let dxy := dx.2;
    let dx' := dxy.1;
    let dy' := dxy.2;
    let dx₂₁ := dx' + dy₁;
    let dx₁ := dx₁ + dy₂;
    (dx₁, dx₂₁, dy'))
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ × ℝ × ℝ => x.1 * x.2.1" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ × ℝ × ℝ => x.1 * x.2.1) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := x + x;
  (y₁, fun dy dx =>
    let dx := dx + dy;
    let dx := dx + dy;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => let y := x; y + y" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => let y := x; y + y) f' := ⟨_, by data_synth⟩

/-- info: 81 bindings, hash 2537500940 -/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x" ``NumLeanAD.HasRevFDerivUpdate (full := false)
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x*x) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := x.1;
  (y₁, fun dx dxy =>
    let dx' := dxy.1;
    let dy' := dxy.2;
    let dx₁ := dx' + dx;
    (dx₁, dy'))
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ × ℝ × ℝ × ℝ => x.1" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ × ℝ × ℝ × ℝ => x.1) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := x * x;
  let y₁_1 := y₁ * y₁;
  (y₁_1, fun dz dx =>
    let dy₁ := (starRingEnd ℝ) y₁ • dz;
    let dy₂ := (starRingEnd ℝ) y₁ • dz;
    let dx_1 := dy₁ + dy₂;
    let dy₁ := (starRingEnd ℝ) x • dx_1;
    let dy₂ := (starRingEnd ℝ) x • dx_1;
    let dx := dx + dy₁;
    let dx := dx + dy₂;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => let y := x * x; let z := y * y; z" ``NumLeanAD.HasRevFDerivUpdate
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => let y := x * x; let z := y * y; z) f' := ⟨_, by data_synth⟩

/-- info: 21 bindings, hash 2429499830 -/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => let x₁ := x * x; let x₂ := x * x₁; let x₃ := x * x₂; let x₄ := x * x₃; x * x₄" ``NumLeanAD.HasRevFDerivUpdate (full := false)
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => let x₁ := x * x; let x₂ := x * x₁; let x₃ := x * x₂; let x₄ := x * x₃; x * x₄) f' := ⟨_, by data_synth⟩

/-- info: 57 bindings, hash 3443550723 -/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ × ℝ × ℝ × ℝ × ℝ => let a := x.1 * x.2.2.2.2; let b := x.2.1 * x.2.2.2.2; let c := x.2.2.1 * x.2.2.2.2; let d := x.2.2.2.1 * x.2.2.2.2; a * b * c * d" ``NumLeanAD.HasRevFDerivUpdate (full := false)
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => let a := x.1 * x.2.2.2.2; let b := x.2.1 * x.2.2.2.2; let c := x.2.2.1 * x.2.2.2.2; let d := x.2.2.2.1 * x.2.2.2.2; a * b * c * d) f' := ⟨_, by data_synth⟩

/-- info: 27 bindings, hash 1303987237 -/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ × ℝ => let a := x.1 * x.1 * x.2; let b := x.1 * x.2 * x.2; a * b" ``NumLeanAD.HasRevFDerivUpdate (full := false)
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ × ℝ => let a := x.1 * x.1 * x.2; let b := x.1 * x.2 * x.2; a * b) f' := ⟨_, by data_synth⟩

-- `HasRevFDeriv`

/--
info: fun x => (x, fun x => x)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => x" ``NumLeanAD.HasRevFDeriv
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x) f' := ⟨_, by data_synth⟩

/--
info: fun x => (x₀, fun dy => 0)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun _ : ℝ => x₀" ``NumLeanAD.HasRevFDeriv (x₀ := true)
example (x₀ : ℝ) : ∃ f', HasRevFDeriv ℝ (fun _ : ℝ => x₀) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := 42 * x;
  (y₁, fun dy =>
    let dy₁ := (starRingEnd ℝ) 42 • dy;
    dy₁)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "let c : ℝ := 42; fun x : ℝ => c * x" ``NumLeanAD.HasRevFDeriv
example : ∃ f', HasRevFDeriv ℝ (let c : ℝ := 42; fun x : ℝ => c * x) f' := ⟨_, by data_synth⟩

/--
info: fun x =>
  let y₁ := x₀ + x;
  let y₁ := x + y₁;
  (y₁, fun dy =>
    let dx := dy + dy;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => let y := x₀ + x; x + y" ``NumLeanAD.HasRevFDeriv (x₀ := true)
example (x₀ : ℝ) : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => let y := x₀ + x; x + y) f' := ⟨_, by data_synth⟩

/--
info: fun x => (x, fun dy => dy)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  portOut "fun x : ℝ => let _ := x; x" ``NumLeanAD.HasRevFDeriv
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => let _ := x; x) f' := ⟨_, by data_synth⟩
