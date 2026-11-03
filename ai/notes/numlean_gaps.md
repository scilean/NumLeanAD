# NumLean gaps met while writing the AD rules

One entry per gap: what, where hit, proposed signature. Nothing here is worked around by editing
NumLean.

## Two `AdjointSpace`, two `HasAdjoint`

- **What.** `NumLean.AdjointSpace` (`NumLean/Mathlib/AdjointSpace/Basic.lean:79`, a `Prop` mixin
  over a fixed `Inner`) and `_root_.AdjointSpace` of NumLeanAD
  (`NumLeanAD/Mathlib/AdjointSpace/Basic.lean:72`, data: `core : InnerProductSpace.Core`);
  `NumLean.HasAdjoint` (`NumLean/Mathlib/AdjointSpace/Adjoint.lean:44`, a `Prop` structure) and
  `_root_.HasAdjoint` of NumLeanAD. Same names, same purpose, different classes.
- **Where hit.** `NumLeanAD/NumLean/Basic.lean`: with `open NumLean`, `AdjointSpace R (R^[n])` is
  ambiguous. The modules under `NumLeanAD/NumLean/` open `NumLean` only for named declarations
  and write `_root_.AdjointSpace`.
- **Proposed.** One `AdjointSpace` for both repos. NumLeanAD's engine is free of NumLean, so the
  class should live in NumLean (or a shared Mathlib-only package) and NumLeanAD import it:
  `class AdjointSpace (𝕜 E) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] extends Norm₂ E`
  with `core`, `norm₂_sq_eq_re_inner`, `inner_top_equiv_norm` as in NumLeanAD, and
  `structure HasAdjoint (f : E → F) (f' : F → E) : Prop` with `adjoint_inner_left`.

## `RealModelOps R Rs` is invisible to the rule compiler

- **What.** A rule stated over `[RealModelOps R Rs]` mentions the instance only through its
  projections (`RealModelOps.toROps R Rs inst`, `…toArrayType`, …), which the engine's pattern
  compiler holes (`Rule.lean`, `compileHead`: a non-variable instance argument is a hole), so the
  variable `inst` is never determined by a match and the rule compiles to kind `other`.
- **Where hit.** `NumLeanAD/NumLean/Rules/Dot.lean`, first version of the `dot` rules.
- **Workaround.** The rules are stated over the component classes of `Lawful.lean`'s section
  (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]`), which occur bare; a use site with
  `[RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]` instantiates them by projection.
- **Proposed.** Nothing in NumLean; the engine could learn to read a bundled instance off a
  projection (`C.toParent R Rs inst` with `inst` bare), or rules keep the component form.

## `rclikeOfRCOps` is `@[reducible]` and unfolds to a structure with a `let`

- **What.** `rclikeOfRCOps K` is a `@[reducible]` def whose body is `{ Bridge.instNormedFieldOfOps
  … with … }` (a `let __src := …` and lambdas, e.g. `smul := fun r x => …`). Lean's `Sym` matcher
  unfolds every `@[reducible]` declaration of a pattern (`Sym.preprocessType`,
  `unfoldReducible`; instances are `instanceReducible` and stay), so a pattern that copies the
  instance (`Key.inst`) gets binders and a masked type (`checkTypeMask`), and the rule is rejected.
- **Where hit.** `Rule.lean`, `compileHead`: the copies of the entries' instance arguments that
  expose missing variables. Fixed on the engine side (`selectCopies`: no copy whose head is
  `.reducible`; the exposed variables are read off `Tensor.instNormedAddCommGroup`).
- **Proposed.** `rclikeOfRCOps` as `instanceReducible` (`@[instance_reducible]` or a local
  instance wrapper) rather than `@[reducible]`, if `with_reducible_and_instances rfl` at `ℝ` still
  holds.

## `assuming … rewrite_by simp only [revFDeriv_simproc]` fails on a NumLean term (engine side)

- **What.** `(revFDeriv R (fun x => x.dot y) x).2 dr`, and even `(revFDeriv R (fun x : R => x * x)
  x).2 dr`, under `assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R)`:
  every rule fails with "the body does not match". The same term in a tactic block (`example …
  := by simp only [revFDeriv_simproc]`, with `letI := rclikeOfRCOps R` in the statement or as a
  `letI` in the proof) succeeds, and `assuming` with plain Mathlib terms succeeds
  (`NumLeanADTests/AssumingTest.lean`). `data_synth.debugMatch` shows the engine's key in the
  failing case with the `RCLike R` argument as a local variable named after the `letI` binder
  (`inst`), where the working case has the unfolded `rclikeOfRCOps` (`let __src := …;
  RCLike.mk …`); for the `dot` rule the constant slot `y` then fails with "no hypothesis
  HasRevFDerivUpdate R x _". The elaborated term handed to the `conv` has no such variable
  (trace `NumLeanAD.assuming`). Not understood tonight; `Term.runTactic` instead of `Tactic.run`
  and `conv => lhs` instead of `Conv.convert` made no difference.
- **Where hit.** `NumLeanADNumLeanTests/DotTest.lean`, `pullbackDotSynth` (pinned failure).
- **Next.** Compare the engine's `pre` in both runs under `pp.explicit` right after `synthRev`'s
  entry (`Rev.lean:938`); check `Sym.shareCommon` / `unfoldReducible` on a term that is a
  `let`-free application in one case and reaches the engine inside a `let` body in the other.
