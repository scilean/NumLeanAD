# Restarting the work (paused 2026-11-04 16:30 for a machine restart)

Read first: `ai/notes/overnight_report.md` (status, numbers, next steps), `ai/notes/overnight_decisions.md` (every
decision with its reason, chronological), then this file for the mechanics.

## Where everything is

| branch | worktree | head | state |
|---|---|---|---|
| `plan/data-synth-fast-plan-phase-6` | `~/Documents/NumLeanAD` | pushed | goal 1 (Lean 4.34.1), the report, decisions, this note |
| `ad/numlean-rules` | `~/Documents/NumLeanAD-rules` | e1b3c3b, pushed | the integration branch (Lean 4.35.0): engine, rules, GradBench, tape lane, `autodiff`, `derive_ad_structure`, `for_all_fast`; E16, E17 and the tape form of `autodiff` landed last |
| `ad/ba-ht` | `~/Documents/NumLeanAD-scalar` | 35ec907, pushed, **red** | ba and ht Jacobians (hypotheses form) merged with E15 (`ad/ofFn-forward-tape`); 9 errors in `Ba.lean` from the E15 × ba interaction; a fix agent was on it (see its last commit, if any, on `ad/ba-ht`) |
| `ad/ofFn-forward-tape` | `~/Documents/NumLeanAD-ofFn` | 4ec1fa7, pushed, green | E15: `ofFn` rules store each component's `(value, pullback)` once; already merged into `ad/ba-ht` |
| `ad/tape-lane` | `~/Documents/NumLeanAD-derive` | ca057b9, pushed | merged into `ad/numlean-rules`; the hand-written tape programs, `tapebench`, the note |
| `gradbench/timing`, `gradbench/primals`, `ad/rules-*`, `ad/derive-structure`, `ad/autodiff-command`, `ad/for-all-fast`, `ad/gradients` | (gradbench worktree on `gradbench/timing`) | merged | records only |

Every worktree's `.lake` is built for its branch; `lake build` after the restart is incremental. Never `lake clean`,
never build Mathlib (`lake exe cache get` only after a manifest change). The shared stash is empty; never bare `git stash`.

## What was in flight at the pause

1. **Engine lane, `ad/numlean-rules`:** E16 (sum the cotangents of a value used through several projections, 97e3e9e),
   E17 (route a one-argument primitive's pullback into the accumulator in place, 10a4a5d), the tape form of `autodiff`
   (`foo.Tape`, `foo.revDerivPrimal`, `foo.revDerivPullback`, the tape theorem, e1b3c3b). Its final report may still be
   missing: check the commits' messages and `ai/notes/tape_reverse_mode.md`'s "What the engine needs" for what is left
   (the engine-emitted tape form of `Llsq.gradient` against the hand-written one, pins, smoke timings).
2. **Fix of the E15 × ba interaction, `ad/ba-ht`:** `rodriguesRotatePoint.revDeriv` and `project.revDeriv` fail to
   synthesize once the `ofFn` rules store the component pairs in a `Vector`; cause unknown at the pause (candidates in
   the agent's brief: an `assuming` normalization survivor from `Vector`'s instances, the `ite` branch now inside the
   stored pullback, or the side condition out of the discharger's scope). Also requested in the same files: the wording
   that the ba/ht hypotheses are used only at the arguments and never to derive a contradiction, with a verification
   of that claim at every use site.
3. **Pinned quiet timings owed** (the other account ran Houdini all afternoon): `gradbench-time` for gmm, lstm, det,
   kmeans, ba, ht against `scripts/gradbench_manual_time.py`; `tapebench` for the tape-form numbers (`benchmarks/GRADBENCH.md`
   and the report carry smoke numbers flagged as such for E15, E16, E17, the tape forms, ba, ht). Quiet rule: 1- and 5-min
   load under 1.5, no other `lean`/`lake`, `taskset -c 3`, 50 reps.

## Next steps, in order (decided)

1. Merge `ad/ba-ht` into `ad/numlean-rules` once it is green (the fix above), full build of every target
   (`lake build NumLeanAD NumLeanADTests NumLeanADNumLean NumLeanADNumLeanTests NumLeanADGradBench NumLeanADGradBenchTests gradbench gradbench-time microbench tapebench`), push.
2. **The `ofFn` sweep** (Tomáš: "too fond of `Tensor.ofFn`"): the primals spell elementwise arithmetic as `ofFn`
   (Ba 66, 69, 72, 122, 128, 132, 142, 216; GradientDescent 38, 48, 61; Ht 85; Saddle 32; Lstm 117, 123; and any
   hand-written rule witness). Rewrite to tensor operators and slices (`pt + rxp`, `L • proj`, `x - eta • gx`,
   `cam[3:6]&`), keep `ofFn` only for gathers and index maps; gradients re-synthesized (pins change), reference
   checks unchanged, re-timed quiet.
3. Quiet timings (item 3 above), then `benchmarks/GRADBENCH.md` and the report updated from smoke to quiet.
4. Then, by decision: views lane (G22: slice rules for the read direction, in-place `InjectiveView` accumulation);
   `SymM` caches kept across synthesis runs; `let` under a binder in reverse mode; the unsafe mode made first-class in
   `autodiff` (`(unsafe := true)`, today `set_option data_synth.sorrySides true`). NOT now: pointwise `HasRevFDerivAt`
   relations (Tomáš: a major refactor; design in `ai/notes/domain_restricted_ad.md`); the `Nat`/`USize` indexing cost
   (kept as a measured constant).

## How to resume

Start a session in `~/Documents/NumLeanAD`; the memory directory has the project, machine and working-style notes.
Check `git -C <worktree> status` in every worktree and `git log --oneline -3`; `git fetch` and compare with origin (the
`for` loops in this session retried pushes because GitHub refused the SSH key intermittently). CI is red until the
secret `NUMLEAN_TOKEN` exists in the repository settings (the workflow fetches the private NumLean over HTTPS with it).
Work as before: one agent per lane in its own worktree, disjoint files, briefs that name the files owned, commits that
build, pins changed only with a reason, decisions logged, smoke numbers flagged, quiet numbers only on a quiet machine.
