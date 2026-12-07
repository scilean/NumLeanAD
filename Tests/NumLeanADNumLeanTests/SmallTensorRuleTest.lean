/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `SmallTensor` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R` the engine applies the rules of
`Rules/NumLean/SmallTensor/Rules.lean` to small vectors `SmallTensor R h(3)`: the builder `⊞`
(`SmallTensor.ofFn1`), reads at a `Fin` and at a `Nat` index (the bound `2 < 3` by the discharger's
`decide` stage), `dot`, `cross₃` and `•` by a varying scalar (the pullback with `dot`, not the
hierarchy's `inner`, which is not NumLean's `SmallTensor.instInner`). One raw output is pinned.
-/

open NumLean (SmallTensor SmallTensorOps RealModelOps LawfulRealModelOps ToReal)
open NumLean.Tensor (Rank Shape)
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]
  {Rs' : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs'] (c y : SmallTensor R h(3))

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : SmallTensor R h(3) => x.dot y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : SmallTensor R h(3) => x.dot x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : SmallTensor R h(3) => SmallTensor.cross₃ x c) f' :=
  ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : SmallTensor R h(3) => SmallTensor.cross₃ c x) f' :=
  ⟨_, by data_synth⟩

/-- A read at a `Nat` index: the bound `2 < 3` is a closed decidable side condition. -/
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : SmallTensor R h(3) => x[2] * x[0]) f' := ⟨_, by data_synth⟩

/-- The builder over reads at `Fin` indices, and `•` by a varying scalar. -/
example : letI := rclikeOfOps R
    ∃ f' : SmallTensor R h(3) → SmallTensor R h(3) × (SmallTensor R h(3) → SmallTensor R h(3)),
      HasRevFDeriv R (fun x : SmallTensor R h(3) =>
        (x.dot x) • (⊞ (i : Fin 3) => x[i] * x[(2 : Fin 3)] : SmallTensor R h(3))) f' :=
  ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f' : SmallTensor R h(3) → SmallTensor R h(3) → SmallTensor R h(3) × SmallTensor R h(3),
      HasFwdFDeriv R (fun x : SmallTensor R h(3) =>
        (x.dot x) • (⊞ (i : Fin 3) => x[i] * x[(2 : Fin 3)] : SmallTensor R h(3))) f' :=
  ⟨_, by data_synth⟩

-- The engine's raw output for `x ↦ (x ⨯ c) · y`: `cross₃` pulls back as two cross products, `dot`
-- as two scalings (the constant arguments' pullbacks dropped as dead `let`s; the `0 + dy` of the
-- accumulating form removed by `normed_zero_add`).
/--
info: fun x =>
  let y₁ := x.cross₃ c;
  let y₁ := y₁.dot y;
  (y₁, fun dy =>
    let dy := dy • y;
    let dy := c.cross₃ dy;
    dy)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : SmallTensor R h(3) => (SmallTensor.cross₃ x c).dot y) f' :=
  ⟨_, by data_synth_trace⟩
