# Restarting the work (paused 2026-11-04 16:30 for a machine restart)

Read first: `ai/notes/overnight_report.md` (status, numbers, next steps), `ai/notes/overnight_decisions.md` (every
decision with its reason, chronological), then this file for the mechanics.

## Update 2026-11-05 evening (read this first)

**Tomas's goal, working autonomously until he stops it:** every GradBench benchmark in reasonable shape: optimized until clearly blocked by a NumLean gap (logged), and idiomatic with **no benchmark-specific hacks**: a clean primal with a few `@[autodiff ...]` annotations, or the explicit `autodiff` command in harder cases. Low priority, only after that: vectorized forward/reverse (dense first), monadic forms (old SciLean). Rejected: unrolling a recursion to differentiate it; `(seal := true)` (a kernel-opaque program, "awful hack").

All on **`ad/gradbench-pass`** (`~/Documents/NumLeanAD-rules`, pushed). Done so far:
- `det` differentiates the recursion: `revStep` synthesized with the level below as a local-hypothesis rule, `detRev` by structural recursion, `detRev_rule` by induction; every `ell`, default grid valid to 11, l5 21.8 µs (smoke; unrolled 20.5 quiet). Gaps E24, E25, E26.
- `@[autodiff x (opts)]` attribute; default unfolding includes `for_all_simp` and a new simp set `ad_inline`; `sum` unfolds through `for_all_simp`. Benchmarks are primals with annotations, gradients one-liners (`(primal.revDeriv x).2 1`).

Audit, what is left, worst first:
1. `autodiff` of a structural recursion, generating what `Det.lean` writes by hand (base, step with hypothesis, program, induction). `det` then is `@[autodiff A] def detByMinor`. E26 (`m + 1 + 1` vs `m + 2`) belongs in it.
2. Hand-written derivatives: `particle` (`eulerFwd`, `eulerRev`, driver), `saddle` (envelope `outerGrad`), `kmeans` (`argmin`, `dir`'s Hessian). Idea: a value-branch `ite` rule whose side condition is that the condition is constant (false in general, honest as a reported `sorry` under `(unsafe := true)`): frozen branch semantics, as every AD tool. With recursion this should synthesize the Euler driver.
3. Primals bent for the engine: `lstm` (`stepBody Ps`, `readLayer`, `writeLayer`), `gmm` (`compTerm p`, `qTimesX ql`, "one argument so it accumulates": E17 for several arguments), `ba` (`invNorm`, E18), `ht` (literal `22`), repeated `(assuming := …)`/`(disch := …)`, `(disch := scalar_ne_zero)` not default. Some docstrings cite gaps that are stale since `let` under a binder works.
4. Optimize, then log what blocks in NumLean. Largest gaps: `ht` jacobian 74-97× C++ (forward mode, 26 columns), `ba`, then `gmm`. Re-time quiet; `benchmarks/GRADBENCH.md` needs a new section.
5. `master`: fast-forward when the full grid is valid on the landed code. Scratch tools: a kernel-blame walk (proof-term subterm timing with `Kernel.isDefEq`) is described in E24; venv in the scratchpad needs recreating (pydantic, dataclasses-json); run the grid from the worktree's own binary or set `LD_LIBRARY_PATH` (`$ORIGIN` rpath). Pins with `#eval` need `lake build`, not `lake env lean`.

## Update 2026-11-05 afternoon (read this first; paused for a restart)

Tomas's plan: merge (done, `ad/numlean-rules` at 496c80a), then a **complete pass over all GradBench evals, then update NumLeanAD `master`** (he asked for this; `master` is an ancestor of `ad/numlean-rules`, so it fast-forwards), then back to NumLean for the gaps including views (G22), then NumLeanAD again.

Work in progress on **`ad/gradbench-pass`** (`~/Documents/NumLeanAD-rules`, pushed, full target build NOT yet run on it):
- `saddle` and `particle`: all four modes engine-derived, validated end to end. Nested AD needs no machinery: unfolding the inner gradient to arithmetic is enough (Tomas's point, confirmed). `InvPow` rules added. Still written out: `saddle`'s envelope form of the outer derivative, `particle`'s Euler driver.
- **Full default grid through GradBench's evals (`scripts/gradbench_run.py`, venv in the scratchpad needs recreating: pydantic, dataclasses-json):** passes for llsq, lse, ode, kmeans, gmm, lstm, ba, ht big (both variants). **Fails: `det` gradient for ell 6 to 11** (the eval's default is 5 to 11; `Json.lean` serves the unrolled 1 to 5 only). Not finished: `ht --model small` at full grid (stopped by the restart).

Next: (1) `det` gradient to ell = 11; (2) full target build on the branch, `HypothesesUseTest` for `particle`'s `hr`, tool note `ai/notes/gradbench_tool.md` is stale; (3) finish the grid, merge, update `master` (fast-forward, no force). Ideas logged for `ht` (vectorized `X → X^[I] → Y × Y^[I]`, runtime sparsity, SciLean's prototypes and sparse formats) are in the gaps note, not for now.

## Update 2026-11-05 morning

Tomas's decision: pursue the tape form of reverse mode; the engine supports **both** forms, and storage policy lives in the program, never in the engine.
All of it is on **`ad/tape-folds`** in `~/Documents/NumLeanAD-rules`, pushed, every target green, **not merged** into `ad/numlean-rules`. Read
`ai/notes/tape_reverse_mode.md` there, "Status of that design".

- A `let` under a binder works in reverse mode (`letIn_rule`, `letIn_const_rule`). Opt-in stack rules for `for_all_fast`, `Fin.foldl`, `Tensor.ofFn` with `TapeSplit`.
- `autodiff (rules := tape)` gives a primitive's tape programs and file-local rules; an input is read from the arguments, never stored.
- Served, quiet against `fd083e3`: `llsq` n64 m128 481 → 28.6 µs (hand 15.5: the agreed bar, under 2×, is met), `gmm` d10 191 → 98 (hand 58). Others within 3%. `det` in tape form lost (20.5 → 25.5) and stays closure. Stored `ofFn` rules retired (E15). `(unsafe := true)` added.
- **`assuming … rewrite_by` used to drop its proof, so no `def`'s proof ever reached the kernel.** It now adds the equation as a theorem. That found two defects, both fixed (gaps note E23).
- Decisions for Tomas: merging into `ad/numlean-rules`; the views lane needs API and spec lemmas in NumLean itself (G22); whether a by-bone Jacobian for `ht` is in scope (gaps note). Open, no decision needed: several named arguments in place when one is not a chain (`gmm`'s `qTimesX`), `SymM` caches across runs (not started).

## Update 2026-11-04 evening (supersedes the state table and next steps 1-3 below)

**Next steps 1, 2 and 3 are done. `ad/numlean-rules` at fd083e3, pushed, every target green incl. `tapebench`.** What is next is step 4,
by Tomas's decision; nothing was started on it.

- E21 worked around on the rule side; the engine cache bug stays open. E22 (new): `shareLets` undid E18's workaround, so `Ba.invNorm`
  is a primitive. Hypotheses wording done in Ba/Ht and enforced by `HypothesesUseTest` over the proof terms.
- Sweep done (`Ba`, `Ht`, `GradientDescent`, `Saddle`). Not swept, by reason: gathers (no slice rules until the views lane), `Lstm` 117/123
  (elementwise product has no rule), `Ht` 207/235/247 (index maps).
- Quiet numbers in `benchmarks/GRADBENCH.md`, last section. **For Tomas's eye: E15's default was reversed** (his 14:55 decision, made before
  these numbers). Stored pairs are opt-in, `gmm` opts in. Reason and how to undo: `overnight_decisions.md`, last entries.
- Not done: E15/E16/E17 timed in isolation is only partly done (E16, E17 bisected; E15 attributed by removing it, not timed alone). `microbench`
  ran at its default 20 reps. `ht`'s jacobian at 74-97x C++ is the largest gap and is uninvestigated.
- Machine: the memory directory was found empty. `NumLeanAD-gradbench` has a stray `#Llsq.lean#` and is one commit behind origin: left alone.
  `NumLeanAD-derive` was used for the bisect and restored to `ad/tape-lane`; its `.lake` is now built for 45275eb, so it rebuilds incrementally.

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
