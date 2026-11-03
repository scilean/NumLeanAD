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
