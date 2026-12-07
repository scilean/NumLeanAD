/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean

/-!
# `@[data_synth_simp]`, `@[data_synth_disch]`: the attributes

Registered apart from `Simp.lean` and `Discharge.lean` because an attribute declared by
`initialize` is available only to the modules that import this one.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta

initialize dataSynthSimpExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `data_synth_simp
    "a rewrite the AD engine applies to every derivative it emits"

/-- `@[data_synth_simp]`: a rewrite the AD engine applies while it builds a derivative.

Each piece of a derivative is simplified with these lemmas as it is emitted, before the pieces
are combined. The default set removes zeros and identities (`0 + x`, `x * 0`, `c • 0`, `x * 1`,
`1 • x`, `(0 : X × Y).1`, …), which the chain rule produces everywhere (the derivative of a
constant is `0`, the seed of a gradient is `1`), so the emitted program has no `0 + …` chains and
needs no separate `simp` pass. Add a lemma only if it is a cheap, always-good simplification: it
runs on every emitted value. `attribute [local data_synth_simp] …` scopes one to a file. -/
syntax (name := Parser.Attr.data_synth_simp) "data_synth_simp" : attr

initialize dataSynthDischExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `data_synth_disch
    "a fact the AD engine uses to prove side conditions of rules"

/-- `@[data_synth_disch]`: a fact the AD engine uses to prove the side conditions of its rules.

Some rules hold only under a condition, e.g. the rule of `f x / c` needs `c ≠ 0`. Before giving
up, the engine looks for the condition among the hypotheses in context and simplifies it with
these lemmas, which split a condition into simpler ones (`a * b = 0 ↔ a = 0 ∨ b = 0`,
`x⁻¹ = 0 ↔ x = 0`, `x ^ n = 0 ↔ x = 0 ∧ n ≠ 0`) and settle numerals (`(2 : ℝ) ≠ 0`). For conditions that need real
reasoning, pass a tactic instead: `data_synth (disch := tac)`, `@[autodiff x (disch := tac)]`. -/
syntax (name := Parser.Attr.data_synth_disch) "data_synth_disch" : attr

end NumLeanAD.DataSynth
