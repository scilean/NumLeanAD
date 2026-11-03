module

import NumLeanAD
meta import NumLeanADTests.Bench.Harness

/-!
# GradBench's `llsq` at `m = 4`, end to end

`y(x) = ½ ∑_{i<N} (s_i − ∑_{j<m} x_j t_i^j)²` with `t_i = −1 + 2i/(N−1)`, `s_i = sign t_i` and
`N = 1024`, written within the supported surface: `x` a right-nested product, the inner sum unrolled
into `x₀ + x₁ * t + x₂ * t ^ 2 + x₃ * t ^ 3`, the square as `d * d` (no `^` rule) and `t` written
out at every occurrence (reverse mode takes no `let` under the sum's binder). `Bench.llsq 4` builds
the same term (`GeneratorsTest` checks they are definitionally equal). Both engines synthesize it,
the `f'` are pinned as `PortedTest` pins them, and the simproc form rewrites `revFDeriv ℝ llsq₄`.
-/

open Lean Meta Elab NumLeanAD NumLeanAD.DataSynth NumLeanADTests

/-- GradBench's `llsq` with four coefficients and 1024 data points. -/
noncomputable def llsq₄ (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  ∑ i : Fin 1024, (1/2 : ℝ) *
    ((Real.sign (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) -
        (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) +
          x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 2 +
          x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 3)) *
      (Real.sign (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) -
        (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) +
          x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 2 +
          x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 3)))

meta section

/-- Synthesizes `rel ℝ (fun x => llsq₄ x) _` with `llsq₄` unfolded (what `unfold llsq₄` leaves
to `data_synth` in the examples below), kernel-checks the proof, asserts no trivial binding and
logs `f'`, as `portOut` of `PortedTest`. -/
def llsqOut (rel : Name) : MetaM Unit := do
  let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term "fun x : ℝ × ℝ × ℝ × ℝ => llsq₄ x")
  let f ← Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)
  let f ← deltaExpand f (· == ``llsq₄)
  let goal ← Bench.mkPre rel (mkConst ``Real) f
  let r ← withOptions (synthInstance.maxSize.set · 4096) <|
    if rel == ``NumLeanAD.HasRevFDeriv then synthRev goal else synthFwd goal
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.llsq.thm, levelParams := [], type := mkApp goal r.out, value := r.proof }
  unless Bench.countTrivialLets r.out == 0 do throwError "a trivial binding in{indentExpr r.out}"
  logInfo m!"{r.out}"

end

-- forward mode; the `sorry` warnings are the `proj` rule's side condition `hp₁`
-- TODO(pin): fill from the first run
/--
info: fun x x' =>
  let s :=
    ∑ i,
      let y₁ := 1 / 2;
      let y₁_1 := (-1 + 2 * ↑↑i / (1024 - 1)).sign;
      let y₁_2 := x.1;
      let y₂ := x'.1;
      let y₁_3 := x.2;
      let y₂_1 := x'.2;
      let x₁ := y₁_3.1;
      let x₂ := y₂_1.1;
      let y₁_4 := -1 + 2 * ↑↑i / (1024 - 1);
      let y₁_5 := x₁ * y₁_4;
      let y₂_2 := y₁_4 * x₂;
      let y₁_6 := y₁_2 + y₁_5;
      let y₂ := y₂ + y₂_2;
      let x₁ := y₁_3.2;
      let x₂ := y₂_1.2;
      let x₁_1 := x₁.1;
      let x₂_1 := x₂.1;
      let y₁_7 := (-1 + 2 * ↑↑i / (1024 - 1)) ^ 2;
      let y₁_8 := x₁_1 * y₁_7;
      let y₂_3 := y₁_7 * x₂_1;
      let y₁_9 := y₁_6 + y₁_8;
      let y₂ := y₂ + y₂_3;
      let x₁ := x₁.2;
      let x₂ := x₂.2;
      let y₁_10 := (-1 + 2 * ↑↑i / (1024 - 1)) ^ 3;
      let y₁_11 := x₁ * y₁_10;
      let y₂_4 := y₁_10 * x₂;
      let y₁_12 := y₁_9 + y₁_11;
      let y₂ := y₂ + y₂_4;
      let y₁_13 := y₁_1 - y₁_12;
      let y₂ := -y₂;
      let y₁_14 := y₁_13 * y₁_13;
      let y₂ := y₁_13 * y₂ + y₁_13 * y₂;
      let y₁_15 := y₁ * y₁_14;
      let y₂ := y₁ * y₂;
      (y₁_15, y₂);
  s
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  llsqOut ``NumLeanAD.HasFwdFDeriv
example : ∃ f', HasFwdFDeriv ℝ (fun x => llsq₄ x) f' := ⟨_, by unfold llsq₄; data_synth⟩

-- reverse mode
-- TODO(pin): fill from the first run
/--
info: fun x =>
  let y₁ :=
    ∑ i,
      let y₁ := 1 / 2;
      let y₁_1 := (-1 + 2 * ↑↑i / (1024 - 1)).sign;
      let y₁_2 := x.1;
      let y₁_3 := x.2;
      let x₁ := y₁_3.1;
      let y₁_4 := -1 + 2 * ↑↑i / (1024 - 1);
      let y₁_5 := x₁ * y₁_4;
      let y₁_6 := y₁_2 + y₁_5;
      let x₁ := y₁_3.2;
      let x₁_1 := x₁.1;
      let y₁_7 := (-1 + 2 * ↑↑i / (1024 - 1)) ^ 2;
      let y₁_8 := x₁_1 * y₁_7;
      let y₁_9 := y₁_6 + y₁_8;
      let x₁ := x₁.2;
      let y₁_10 := (-1 + 2 * ↑↑i / (1024 - 1)) ^ 3;
      let y₁_11 := x₁ * y₁_10;
      let y₁_12 := y₁_9 + y₁_11;
      let y₁_13 := y₁_1 - y₁_12;
      let y₁_14 := y₁_13 * y₁_13;
      let y₁ := y₁ * y₁_14;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl 1024
        (fun dx i =>
          let y₁ := 1 / 2;
          let y₁_1 := (-1 + 2 * ↑↑i / (1024 - 1)).sign;
          let y₁_2 := x.1;
          let y₁_3 := x.2;
          let x₁ := y₁_3.1;
          let y₁_4 := -1 + 2 * ↑↑i / (1024 - 1);
          let y₁_5 := x₁ * y₁_4;
          let y₁_6 := y₁_2 + y₁_5;
          let x₁ := y₁_3.2;
          let x₁_1 := x₁.1;
          let y₁_7 := (-1 + 2 * ↑↑i / (1024 - 1)) ^ 2;
          let y₁_8 := x₁_1 * y₁_7;
          let y₁_9 := y₁_6 + y₁_8;
          let x₁ := x₁.2;
          let y₁_10 := (-1 + 2 * ↑↑i / (1024 - 1)) ^ 3;
          let y₁_11 := x₁ * y₁_10;
          let y₁_12 := y₁_9 + y₁_11;
          let y₁_13 := y₁_1 - y₁_12;
          let dy₁ := (starRingEnd ℝ) y₁ • dy;
          let dy₁_1 := (starRingEnd ℝ) y₁_13 • dy₁;
          let dy₂ := (starRingEnd ℝ) y₁_13 • dy₁;
          let dy := -dy₁_1;
          let dx' := dx.1;
          let dy' := dx.2;
          let dx₁ := dx' + dy;
          let dy₂_1 := (starRingEnd ℝ) y₁_4 • dy;
          let dx₂ := dy' + (dy₂_1, 0);
          let dy₂_2 := (starRingEnd ℝ) y₁_7 • dy;
          let dx₂ := dx₂ + (0, dy₂_2, 0);
          let dy₂_3 := (starRingEnd ℝ) y₁_10 • dy;
          let dx₂ := dx₂ + (0, 0, dy₂_3);
          let dy := -dy₂;
          let dx₁ := dx₁ + dy;
          let dy₂ := (starRingEnd ℝ) y₁_4 • dy;
          let dx₂ := dx₂ + (dy₂, 0);
          let dy₂ := (starRingEnd ℝ) y₁_7 • dy;
          let dx₂ := dx₂ + (0, dy₂, 0);
          let dy₂ := (starRingEnd ℝ) y₁_10 • dy;
          let dx₂ := dx₂ + (0, 0, dy₂);
          (dx₁, dx₂))
        0;
    dx)
-/
#guard_msgs (info, drop warning) in
#eval show MetaM Unit from do
  llsqOut ``NumLeanAD.HasRevFDeriv
example : ∃ f', HasRevFDeriv ℝ (fun x => llsq₄ x) f' := ⟨_, by unfold llsq₄; data_synth⟩

-- the simproc form: the right-hand side is the pinned reverse output above, as a term
-- TODO(pin): replace `PLACEHOLDER` by the right-hand side the simproc leaves (the goal after
-- `simp only [revFDeriv_simproc]` on a wrong right-hand side shows it)
example : revFDeriv ℝ llsq₄ =
  (fun x =>
      (∑ x_1 : Fin 1024,
          1 / 2 *
            (((-1 + 2 * ((x_1 : ℕ) : ℝ) / (1024 - 1)).sign -
                (x.1 + x.2.1 * (-1 + 2 * ((x_1 : ℕ) : ℝ) / (1024 - 1)) + x.2.2.1 * (-1 + 2 * ((x_1 : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                  x.2.2.2 * (-1 + 2 * ((x_1 : ℕ) : ℝ) / (1024 - 1)) ^ 3)) *
              ((-1 + 2 * ((x_1 : ℕ) : ℝ) / (1024 - 1)).sign -
                (x.1 + x.2.1 * (-1 + 2 * ((x_1 : ℕ) : ℝ) / (1024 - 1)) + x.2.2.1 * (-1 + 2 * ((x_1 : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                  x.2.2.2 * (-1 + 2 * ((x_1 : ℕ) : ℝ) / (1024 - 1)) ^ 3))),
        fun dy =>
        Fin.foldl 1024
          (fun dx (i : Fin 1024) =>
            (dx.1 +
                  -((starRingEnd ℝ)
                        ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)).sign -
                          (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) + x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                            x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3)) •
                      (starRingEnd ℝ) (1 / 2) • dy) +
                -((starRingEnd ℝ)
                      ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)).sign -
                        (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) + x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                          x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3)) •
                    (starRingEnd ℝ) (1 / 2) • dy),
              dx.2 +
                          ((starRingEnd ℝ) (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) •
                              -((starRingEnd ℝ)
                                    ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)).sign -
                                      (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) +
                                          x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                                        x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3)) •
                                  (starRingEnd ℝ) (1 / 2) • dy),
                            0) +
                        (0,
                          (starRingEnd ℝ) ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2) •
                            -((starRingEnd ℝ)
                                  ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)).sign -
                                    (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) +
                                        x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                                      x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3)) •
                                (starRingEnd ℝ) (1 / 2) • dy),
                          0) +
                      (0, 0,
                        (starRingEnd ℝ) ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3) •
                          -((starRingEnd ℝ)
                                ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)).sign -
                                  (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) +
                                      x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                                    x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3)) •
                              (starRingEnd ℝ) (1 / 2) • dy)) +
                    ((starRingEnd ℝ) (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) •
                        -((starRingEnd ℝ)
                              ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)).sign -
                                (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) + x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                                  x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3)) •
                            (starRingEnd ℝ) (1 / 2) • dy),
                      0) +
                  (0,
                    (starRingEnd ℝ) ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2) •
                      -((starRingEnd ℝ)
                            ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)).sign -
                              (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) + x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                                x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3)) •
                          (starRingEnd ℝ) (1 / 2) • dy),
                    0) +
                (0, 0,
                  (starRingEnd ℝ) ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3) •
                    -((starRingEnd ℝ)
                          ((-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)).sign -
                            (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) + x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 2 +
                              x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)) ^ 3)) •
                        (starRingEnd ℝ) (1 / 2) • dy))))
          0)) := by
  unfold llsq₄; simp only [revFDeriv_simproc]
