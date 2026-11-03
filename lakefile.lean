import Lake
open Lake DSL System

package «NumLeanAD» where
  version := v!"0.1.0"
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

require NumLean from git
  "git@github.com:scilean/NumLean.git" @ "v4.35.0"

@[default_target] lean_lib «NumLeanAD» where
  roots := #[`NumLeanAD]
  globs := #[Glob.one `NumLeanAD]

@[default_target] lean_lib «NumLeanADTests» where
  roots := #[`NumLeanADTests]
  globs := #[Glob.one `NumLeanADTests]

/-- The AD rules for NumLean's `Tensor`: the one library that imports NumLean. `Glob.one` on the
root, so that `lake build NumLeanAD` never compiles NumLean. -/
lean_lib «NumLeanADNumLean» where
  roots := #[`NumLeanADNumLean]
  globs := #[Glob.one `NumLeanADNumLean]

lean_lib «NumLeanADNumLeanTests» where
  roots := #[`NumLeanADNumLeanTests]
  globs := #[Glob.one `NumLeanADNumLeanTests]
