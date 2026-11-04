# Restarting the work (paused 2026-11-04 16:30 for a machine restart)

Read first: `ai/notes/overnight_report.md` (status, numbers, next steps), `ai/notes/overnight_decisions.md` (every
decision with its reason, chronological), then this file for the mechanics.

## Update 2026-11-04 evening (read this first; supersedes the state table and step 1 below)

**Step 1 done: `ad/ba-ht` merged, `ad/numlean-rules` at d23598d, pushed, every target green incl. `tapebench`.** E21 worked
around on the rule side (reverse `ofFn` folds' bodies have no `let` of the rule's `X`; the engine cache bug stays open). New
E22: E16's `shareLets` undid E18's workaround in `rodriguesRotatePoint`, so the divisor is the primitive `Ba.invNorm`. KMeans'
`sqDist` pin took E15's stored pairs, which there allocate closures with no forward value to keep: **time this quiet**
(E15 may need a case for pullbacks reading no forward value). Hypotheses wording done in Ba/Ht, enforced by
`NumLeanADGradBenchTests/HypothesesUseTest.lean` (walks the proof terms; three negative cases confirmed it fails).
Now: step 2, the `ofFn` sweep, on `ad/numlean-rules` in `~/Documents/NumLeanAD-rules`.

Tomas left for the night and asked for the work to continue; a session-only resume check runs hourly (20:37 to about 08:30), so
a closed session needs `claude --continue`. The memory directory was found empty. `NumLeanAD-gradbench` has a stray
`#Llsq.lean#` and is one commit behind origin: left alone.

## Where everything is

| branch | worktree | head | state |
|---|---|---|---|
| `plan/data-synth-fast-plan-phase-6` | `~/Documents/NumLeanAD` | pushed | goal 1 (Lean 4.34.1), the report, decisions, this note |
| `ad/numlean-rules` | `~/Documents/NumLeanAD-rules` | e1b3c3b, pushed | the integration branch (Lean 4.35.0): engine, rules, GradBench, tape lane, `autodiff`, `derive_ad_structure`, `for_all_fast`; E16, E17 and the tape form of `autodiff` landed last |
| `ad/ba-ht` | `~/Documents/NumLeanAD-scalar` | f1cb5a8, pushed, **red** | ba and ht Jacobians (hypotheses form) merged with E15 (`ad/ofFn-forward-tape`); `Ba.lean:79` fails (E21, cause found, fix pending) |
| `ad/ofFn-forward-tape` | `~/Documents/NumLeanAD-ofFn` | 4ec1fa7, pushed, green | E15: `ofFn` rules store each component's `(value, pullback)` once; already merged into `ad/ba-ht` |
| `ad/tape-lane` | `~/Documents/NumLeanAD-derive` | ca057b9, pushed | merged into `ad/numlean-rules`; the hand-written tape programs, `tapebench`, the note |
| `gradbench/timing`, `gradbench/primals`, `ad/rules-*`, `ad/derive-structure`, `ad/autodiff-command`, `ad/for-all-fast`, `ad/gradients` | (gradbench worktree on `gradbench/timing`) | merged | records only |

Every worktree's `.lake` is built for its branch; `lake build` after the restart is incremental. Never `lake clean`,
never build Mathlib (`lake exe cache get` only after a manifest change). The shared stash is empty; never bare `git stash`.

## State at the pause (both agents stopped cleanly, every worktree clean and pushed)

1. **Engine lane, `ad/numlean-rules` (e1b3c3b, green):** E16 done (`Rev.shareLets`: a value used more than once is
   let-bound before the reverse telescope and pulled back once; lstm jacobian 1.6× smoke); E17 done for one-argument
   primitives (`revFDerivUpdate` + simproc, `autodiff` generates `foo.revDerivUpdate` and a priority-1100 `simple` Update
   rule applied at the variable or a projection chain; kmeans no zero per point); left: several named arguments on
   projection chains keep the `fn` rule's `dx + da`. Tape form PARTIAL: `autodiff foo in x (rules := tape)` produces
   `foo.Tape`, `foo.revDerivPrimal`, `foo.revDerivPullback` and `foo.arg_x.HasRevFDerivTape_uncurried` (pinned, Float64
   bit-identical); NOT done: the engine-level mode (the attribute and rule compiler take one output, so
   `HasRevFDerivTape` cannot be a registered relation), the fold tape rule at a packed slot, `Llsq.gradient` in tape form
   through the engine, the engine-vs-hand-written timing. Design of what is left: `ai/notes/tape_reverse_mode.md`
   "What the engine needs".
2. **E15 × ba on `ad/ba-ht` (f1cb5a8, red, cause found, not fixed):** `rodriguesRotatePoint.revDeriv` is ill-typed: two
   `ofFn` rule instances at different let levels share the hash-consed subterm `let dyi := dy[i]; let dx := df' dyi dx; dx`
   and the inner `let dx` carries the other instance's context type (an engine cache keyed by the shared subterm;
   gaps note **E21** with the reproducer `scratchpad/Min.lean`-shape: `let a := rot.dot rot; let w := ⊞ i => rot[i] * a;
   let tmp := w.dot pt; ⊞ i => pt[i] * tmp + w[i]`). Proposed rule-side workaround: spell the four reverse `ofFn` rules'
   fold bodies without a `let` of the rule's `X` (`Fin.foldl n (fun dx i => ydf[i].2 dy[i] dx) dx`), re-pin
   `OfFnRuleTest`; or fix the engine cache. Also not done there: the ba/ht wording on the hypotheses (used only at the
   arguments, never to derive a contradiction) and its verification over the proofs' use sites (`Ba.lean` partially
   verified: `hrot` enters only through `simp [hrot, ite_true]` at the single branch condition and the dischargers at the
   divided quantities; `Ht.lean` not inspected).
3. **Pinned quiet timings owed** (the other account ran Houdini all afternoon): `gradbench-time` for gmm, lstm, det,
   kmeans, ba, ht against `scripts/gradbench_manual_time.py`; `tapebench`; the E15/E16/E17 before/after. `benchmarks/GRADBENCH.md`
   and the report carry smoke numbers flagged as such. Quiet rule: 1- and 5-min load under 1.5, no other `lean`/`lake`,
   `taskset -c 3`, 50 reps.

## Next steps, in order (decided)

1. Fix E21 (rule-side workaround or the engine cache), the ba/ht wording and verification, then merge `ad/ba-ht` into `ad/numlean-rules`, full build of every target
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
