# NumLeanAD baseline and retention inventory

## 2026-10-02: Lean 4.34.1 smoke baseline

Tomáš authorized a minimal cached-Mathlib upgrade without recovering the old AD implementations, then requested the Lean module system for the active files.

### Original baseline

- Original HEAD: `156457c5df5b74300d760b5dd4968ca4651a399a`.
- Toolchain: Lean 4.30.0.
- Direct dependency: NumLean at `89d65bfb3e43ee290ba88ff915c961c798f440af` from `https://github.com/lecopivo/NumLean`.
- Inherited Mathlib: `v4.30.0`, `c5ea00351c28e24afc9f0f84379aa41082b1188f`.
- Library root: `NumLeanAD.lean` imported `NumLeanAD.Basic`, the old `FwdDeriv` tactic, and NumLean. The unrestricted library glob included experimental submodules.
- Default test target: `NumLeanAD.Meta.Tactic.FwdDerivSym.Test`.
- Executable: `numleanad`, rooted at `Main.lean` (NumLean array greeting).
- An old-toolchain baseline build was deliberately not attempted: the user requested the minimal upgrade rather than recovery of these attempts.

### Active baseline

- Lean 4.34.1 and direct Mathlib `v4.34.1`, revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- `NumLeanAD.lean`: module-system root publicly importing Mathlib.
- `Tests.lean`: module-system test root importing NumLeanAD and proving natural-number addition by zero.
- `Main.lean`: module-system standalone smoke import of Mathlib; no executable target.
- `NumLeanAD` and `NumLeanADTests` build only their explicit root globs. Default `lake build` no longer traverses the old AD/tactic/test trees.
- The NumLean dependency was removed from the active manifest. Add a compatible reproducible pin when the rebuilt AD implementation needs it.

### Disconnected, not deleted or migrated

- `NumLeanAD/Basic.lean`, `NumLeanAD/AD/`, and `NumLeanAD/Mathlib/`.
- `NumLeanAD/Meta/Tactic/FwdDeriv/`, `FwdDeriv2/`, `FwdDerivNew/`, `FwdDerivSym/`, and their entry modules.
- Old tests under `Tests/` and the former symbolic-tactic test root.
- Old benchmark runners/data.

The earlier sources remain for Phase 2's selective inventory. No claim is made that they compile on 4.34.1 or that incomplete AD rules are verified.

### Existing local work

Pre-existing normalization edits, the deleted benchmark autosave, other autosave files, and untracked benchmark directories were left in place as observed. They have not been checkpointed or reviewed for bulk deletion. The bump is committed as `2af0fe7cec443476d0892f8ebead7a5d54967deb` (`Bump to v4.34.1`); the investigation, probes, and workflow plan are checkpointed separately. No toolchain tag was created.

### Cache and verification evidence

`lake update` ran Mathlib's cache-fetch hook. It compiled the cache executable/support code, decompressed **8,907 already-cached files**, and reported no files to download. No `Mathlib.*` module was compiled.

Passed:

```bash
lean --version                             # 4.34.1
lake build --no-build Mathlib               # up to date, 8923 jobs
lake build                                 # only NumLeanAD and Tests compiled
lake env lean Main.lean
lake build --no-build NumLeanAD NumLeanADTests  # up to date, 8927 jobs
lean ai/notes/DataSynthSymmProbe.lean        # 21 passing assertions
```

Initial non-module-system import attempts timed out on the busy machine. They were superseded by the successful module-system build; these delays were project import processing, not Mathlib compilation.

## Phase 2 inventory

Pending: inspect individual historical components, select proved mathematics and independent semantic fixtures, and record extract/delete decisions here before retiring their tracked sources.
