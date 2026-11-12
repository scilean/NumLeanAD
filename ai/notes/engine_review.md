# Engine review of 2026-11-10: findings, remedies, progress

Items 1 to 6 are on `master` since 2026-11-12: the commits of items 1 to 5 on top of `a4744e9`
(`ad/autodiff-subsets`, merged with them), then the balanced context of item 6.

## Findings (measured on `a4744e9`; kernel heartbeats are deterministic)

Reverse synthesis is linear in the bindings for narrow programs. The superlinear part was the
kernel check of the proof, plus one design-level cost:

1. **Cost per `let` grows with the number of live variables** (design level, item 6). The live
   context is a right-nested `Prod` re-typed per level. All-live program, n = 8/16/32: synthesis
   0.8/2.7/19 s, kernel 0.76/4.2/36 M hb; n = 64 over the default budget.
2. **Junction leak in `comp` mode** (≈134·n² hb on a composition chain): `F'` was bound to the
   rule's output with `(fun x => …) y` kept, the congruence context and `D` were beta-reduced; the
   kernel unfolds `Prod.snd (F'ₖ₋₁ x) …` (an abbreviation: no argument comparison first) down the
   chain at every node.
3. **Telescope type rebuilt per dead let** (≈69·n² on a let chain): `local_ctx::mk_binding` calls
   `lower_loose_bvars` on the whole type once per let the type does not depend on; the last
   equation's statement mentions the data everywhere.
4. **Opaque continuation nest** `(fun F dF => rest) v rfl` (≈34·n²): `instantiate_rev` over the rest
   of the proof per level.
5. **GradBench elaboration** (`Lstm`, `Gmm`, about 200 s each): typeclass inference 45–47 %, Sym
   typeclass inference 12–14 %, interpretation 18–20 %, kernel 9–10 %. `NormedSpace`,
   `InnerProductSpace`, `AddZeroClass`, `AddCommMonoid` at tensor products re-solved per generated
   statement; each derivation synthesized and kernel-checked twice (`_proof_N` of the `assuming`
   program and the `_uncurried` theorem).

## Remedies

| # | remedy | state |
|---|---|---|
| 1 | one instantiation discipline on the proof side | done, tests pass |
| 2 | no dead lets in the proof telescopes' types; flat opaque aliases | done, tests pass, regression test `KernelScalingTest.lean` |
| 3 | `autodiff`: instances synthesized once per primitive, shortcut instance | done (`Star` shortcut, one context per primitive); the tensor shortcuts withdrawn |
| 4 | `autodiff`: one synthesis and one kernel check per program/theorem pair | done (`DataSynth/Memo.lean`) |
| 5 | `precompileModules` for the engine | tried: builds, no measurable gain, not adopted |
| 6 | context representation: balanced tuples against one fixed frame per telescope, compared | the balanced live tuple is in the engine (`Rev.Layout`), tests pass; the frame rejected on the measured components |

### 1, done (`Fwd.lean`, `mkInstCore`, `nodePieces`)

`mkInstCore` returns two output bodies: the emitter's (lambda arguments that are no slot
beta-reduced, as before) and the proof side's (they stay applied, as the kernel's instance of the
rule's conclusion has them). `G`, the raw output over `qv` and `D` use the proof side's. The pinned
programs are unchanged.

### 2, done (`Close.lean`, `Fwd.lean`, `Rev.lean`)

* `closeTelescope … (split := true)`: for a body that is a let-bound proof of type `T`, the lets `T`
  depends on come first and all others go in an inner block `@id T (let …; body)`. Used for `A`,
  `B` (both engines) and the cotangent telescope `C`. The closed form `F' x = f' x` that the review
  proposed was rejected: the kernel would compare the tape over free variables with the inlined
  one, and its positive cache is skipped when hashes differ, so shared subterms are re-traversed.
* `opaque sealed (a : α) : { x // x = a }` (`Fwd.lean`); a continuation is
  `let F := (sealed v).1; let dF : F = v := (sealed v).2`. `Binder.opaqueLvl` is replaced by
  `Binder.sealed` (only read by `unfoldDecls`).

### Measured after 1 and 2 (heartbeats; base → now; wall-clock not taken, the machine was loaded)

| family | n | kernel khb | synthesis khb |
|---|---|---|---|
| composition chain | 64 / 128 / 256 / 512 | 652 / 2377 / 9013 / 35382 → 119 / 229 / 482 / 1128 | 332 / 592 / 1146 / 2402 → 369 / 664 / 1287 / 2684 |
| let chain | 64 / 128 / 256 / 512 | 1544 / 4022 / 11988 / 40011 → 1066 / 2068 / 4100 / 8307 | 2857 / 5583 / 11216 / 22798 → 3048 / 5952 / 11947 / 24244 |

The let chain's kernel cost is linear (16.2 khb per level); the composition chain fits
1.25·n² + 1.56k·n. Synthesis allocates 6–12 % more (a second instantiated body per node, the
liveness pass of the split). Junction `G (F'ₖ₋₁ x) =?= F'ₖ x`: 85 hb at every depth (was 2411 at
depth 10, 27236 at 120).

### Residual after 1 and 2

A body under a binder (`sum chain`, reverse): the root equation has a term of about `14·n²`
heartbeats in the size `n` of the body (5.1 thousand per node linear); under the linear part below
bodies of a few hundred nodes. Not located (the comparison of the rule's pullback with the tape
under the fold's lambda is the candidate).

### 3 and 4, done (2026-11-11)

Measured first (idle machine): with `rclikeOfOps R` in scope one instance problem at a tensor type
costs 20 to 330 ms, and the same problem again is free only with the same local instances.
`autodiff` opened a `letI := rclikeOfOps R` per statement and an `assuming` block with binders of
its own per program, so nothing was shared, and the program's derivation (in the block's context)
could not serve the theorem (in the statement's).

* `Rules/NumLean/Basic.lean`: `starOfRCOps`, `Star K` from the operations at high priority
  (`ai/notes/numlean_gaps.md`, G34): `AddZeroClass (R^[b])` 2642 → 92 thousand heartbeats.
* `Meta/Autodiff.lean`: one context per primitive (`elabAutodiffOne`): the theorems' binders and one
  let-bound local instance `inst := rclikeOfOps R`, inlined in whatever is elaborated under it
  (`inlineScalarInsts`); every program through `Assuming.elabInContext` in that context (the lawful
  tier in component form) instead of an `assuming` block; the hypothesis of a recursion step one
  variable for the program and the theorem.
* `Meta/Tactic/DataSynth/Memo.lean`: inside `withMemo` (one per primitive) a derivation is kept by
  its goal with the proof as an auxiliary theorem; `revFDeriv_simproc` in the program and
  `data_synth` in the uncurried theorem meet the same goal (`trace.data_synth.memo`: "synthesized"
  once, then "taken from the table", for `HasRevFDeriv`, `HasRevFDerivUpdate`, `HasFwdFDeriv`, the
  base and the step of a recursion).

Elaboration of the primals, `lake lean` per file, wall seconds, base `a4744e9` against the tree with
1 to 4 (one run each, the machine otherwise idle at the start: load 2.4 and 4.7 falling to 1.7):

| file | base | with 1 to 4 |
|---|---|---|
| `Ht` | 101.0 | 30.6 |
| `Gmm` | 66.9 | 55.2 |
| `Lstm` | 48.8 | 47.3 |
| `Ba` | 34.7 | 31.2 |
| `Particle` | 34.4 | 21.3 |
| `Ode` | 13.1 | 13.1 |
| `KMeans` | 13.1 | 10.6 |
| `Saddle` | 12.7 | 10.1 |
| total | 324.7 | 219.4 |

These seconds were taken under load and are an indication only. A second attempt on 2026-11-12
(three trees interleaved, two rounds) was spoiled by another project's run: the same file in the
same tree differed by up to a factor 2 between the rounds, and those numbers are discarded. The
count that does not depend on the load is the heartbeats of the whole file (a driver that
elaborates it command by command on one thread, `Elab.async false`, and sums
`IO.getNumHeartbeats`; two runs of one file agree to 0.02%). Thousand heartbeats, base `a4744e9`,
with 1 to 4 (`c36088a`), and with the balanced context of 6 below:

| file | base | with 1 to 4 | balanced context |
|---|---|---|---|
| `Ht` | 1203294 | 404352 | 404332 |
| `Lstm` | 759164 | 551565 | 545182 |
| `Gmm` | 747708 | 598345 | 593431 |
| `Ba` | 472391 | 315476 | 305351 |
| `Particle` | 279917 | 209137 | 198383 |
| `Ode` | 116104 | 96964 | 98433 |
| `KMeans` | 60617 | 53099 | 53084 |
| `Saddle` | 50044 | 38123 | 38134 |
| total | 3689239 | 2267061 | 2236330 |

1 to 4 take 38.5% of the heartbeats away; the balanced context changes the primals by −5.1%
(`Particle`) to +1.5% (`Ode`), −1.4% in total: their contexts are narrow, and the largest single
changes are one `autodiff` of `Gmm` at −26% and one at +6%.

Side effects seen by the tests: a program binder that sat above an instance `assuming` used to
replace is no longer rebuilt as a `let` and shows the engine's `have` (four pins of
`AutodiffTest.lean`); `(unsafe := true)` reports one `sorry` per derivation, not per declaration;
the auxiliary theorems are private to their module (`HypothesesUseTest.lean` reads through the
prefix).

What is left of `Lstm` (45 s, `--profile`, synchronous): typeclass inference 19.2 s, interpretation
7.5 s, kernel 3.6 s, tactics 2.9 s, Sym typeclass inference 2.4 s, import 1.9 s. The instance
time is 333 `NormedSpace` and 360 `InnerProductSpace` problems of about 30 ms, most of them asked
by the unifier while it resolves `AdjointSpace R X`: the generic instance from an inner product
space leaves an instance metavariable under a projection, which `isDefEq` fills by a search of its
own, not cached (the type has metavariables). Tried and withdrawn: direct high-priority instances
`NormedSpace`/`InnerProductSpace`/`AdjointSpace R (Tensor R I)` at `rclikeOfOps R`. They take
`NormedSpace R (R^[b])` from 414 to 9 thousand heartbeats and `AdjointSpace` of a product of four
tensors from 1643 to 226, but the rules then fail with "the body does not match" (`dot`, `*ᵥ`):
the engine compares instance arguments structurally and the two forms meet somewhere. The next
thing to do for elaboration time, worth about 20 of `Lstm`'s 45 s.

### 5, measured (2026-11-11)

`precompileModules := true` on the library `NumLeanAD` builds and loads (no linking problem; NumLean's
native kernels are found). Paired runs in a quiet window (load 2 to 3, `lake lean` per file, wall
seconds, without → with, two rounds): `Ht` 38.0, 36.1 → 33.3, 34.9; `Lstm` 41.7, 47.2 → 45.2, 41.9.
The difference is inside the spread of the runs, and the library takes about five minutes of native
compilation where it took one to two. Not adopted; the lakefile is unchanged. (Three earlier
interleaved rounds were taken under another project's load and are discarded: the same file
ranged from 33 to 115 s.) The interpreter's share (7.5 of `Lstm`'s 45 s) is the upper bound of what
it could give.

### 6, measured on its components, not prototyped in the engine (2026-11-11)

The all-live program is unchanged by 1 to 5 (n = 32: synthesis 68.4 million heartbeats, kernel
34.9 million, 685 nodes, 3.5 million proof objects; base 68.0 and 36.3 million). What it pays for
is the access to a variable of a wide context: a projection chain as deep as the tuple.

The same program over a context of width `w` in two layouts, through the engine as it is (the sum
of the `w` components, `Bench.wideProjections` and its balanced twin; thousand heartbeats):

| `w` | right-nested: synthesis / kernel / nodes | balanced: synthesis / kernel / nodes |
|---|---|---|
| 8 | 1107 / 511 / 65 | 830 / 350 / 54 |
| 16 | 4348 / 2393 / 197 | 1837 / 799 / 126 |
| 32 | 45163 / 18785 / 653 | 4150 / 1964 / 286 |
| 64 | (222 s) | 9632 / 4971 / 638 |

An access at depth `d` costs about `17·d` thousand heartbeats of synthesis and `9·d` of kernel in
the balanced layout (from the rows above less a 2-live let chain of the same length); the
right-nested layout grows tenfold per doubling. Instance synthesis of the context type at `ℝ` is
about 10 thousand heartbeats per component right-nested (linear), 35 flat for a balanced tree of
equal leaves (its subtrees coincide; with distinct leaves it is linear, cached per subtree).

What follows for the two variants (estimates from these components, not measurements of a
prototype):

* **Balanced tuple of the live variables**, re-typed per level. Access `O(log w)`; a level whose
  live set gains or loses a variable has a new type, with `O(log w)` new subtrees if the layout is
  stable under appending (a left-complete tree) and `O(w)` when a variable dies in the middle.
  Narrow programs (`w ≤ 3`) are what they are today. All-live at 32: about 0.5 million heartbeats
  per level, 17 million in all against 103 today; at 64 about 42 million against some 800.
* **One fixed frame per telescope** (all `n` variables in one balanced type, built once). No type
  or instance per level, access `O(log n)`. All-live at 32: about 10 million. But a narrow chain
  pays `log n` at every access where it pays 1 today: at `n = 512` two or three accesses of depth 9
  per level are about 500 thousand heartbeats on a level that costs 65 now, eight times more.

The frame is better only when most variables are live; the live tuple never loses to today's
layout. Recommendation: the balanced live tuple, append-stable, with the dead slots compacted
lazily. What the prototype needs in the engine: the layout functions (`tupleTy`, `tupleTerm`,
`tupleVal`, `chains` in `Rev.lean`), and `liftCont`'s `decompProof`/`clmProof` along a path of a
tree instead of along a right-nested spine (new `Decomposition` lemmas: a leaf inserted at a
position of a balanced tree), since a level is then never literally `Y × T(L_k)`.

### 6, the balanced live tuple in the engine (2026-11-12)

The context of a let level is a tree over its live entries (`Rev.Layout`). Up to three entries it
is the right-nested tuple it was, newest first, so every program of at most three live variables
has the proof it had. From the fourth on:

* the new entry is pushed from the front of `(y, c)` down into the smaller component, one level at
  a time (`Layout.push`; `Reassoc.pushL`/`pushR`, `mapL`/`mapR`, `comp` in `AD/HasRevFDeriv/
  Lambda.lean`): logarithmically many steps, and the tree stays balanced without rotations;
* an entry that dies leaves along its path (`Layout.split`; `Decomposition.fst`, `snd`,
  `consLive`, `consDead`, `snocLive`, `snocDead`, `prod`); the depth never grows by a death;
* both in one `proj_rule` lift per level as before (`Decomposition.mapLive`; with nothing dead the
  dead part is `PUnit`, `Decomposition.id`), so `liftCont`, the tape and the cotangent telescope
  are untouched;
* a subtree that does not change is the same node in the layouts of both levels: one projection
  chain in `p₁`, `p₂`, `q`, one tuple term in `A` and `B`, and its instances are built from its
  components' through a template found once by instance resolution on type variables
  (`Fwd.blockInstsOf`, `prodTemplates`), not searched for per level.

The all-live program, thousand heartbeats, synthesis / kernel (base: `a4744e9`; before: with 1 to
5):

| `n` | base | before | balanced context |
|---|---|---|---|
| 8 | 1929 / 759 | 1970 / 734 | 1291 / 656 |
| 16 | 8307 / 4209 | 8413 / 4038 | 3326 / 1800 |
| 32 | 68035 / 36310 | 68362 / 34941 | 8923 / 5324 |
| 64 | over the default heartbeats | the same | 23325 / 16913 |
| 128 | | | 63294 / 57261 |

The narrow families are unchanged (let chain at 512: 24348 / 8312 against 24244 / 8307;
composition chain identical). Seen by the tests: the names of the cotangent variables of one
printed program follow the entries' paths (`Gmm.lean`, ten lines), and a level that drops several
entries at once projects them as one part (four emitter visits fewer on two families).
`KernelScalingTest.lean` bounds the all-live cost at 32 against 16 by 3.5 (2.8 now, 8.3 before).

Checked on 2026-11-12, before merging:

* The instances a pair gets from the template are the ones instance resolution finds for it: a
  scratch copy of the tree compared the two terms at every use (`blockInstsOf`, the product case)
  through the engine's tests, the Tensor tests, the primals and their reference tests: 2388
  comparisons, the same term every time.
* The primals do not get slower (the heartbeat table above).
* `starOfRCOps` (of 3) also wins `Star ℝ` and `Star ℂ` in a file that imports the library, since
  NumLean has `RCOps` there. The instance it gives is Mathlib's up to instance unfolding
  (`with_reducible_and_instances rfl` at both), Mathlib's lemmas about `star` apply to terms
  elaborated with it (`star_trivial`, `star_mul`, `star_star`, `Complex.star_def`,
  `conjTranspose`, by term and by `simp`), and a `Star` search at a type without `RCOps` costs
  what it did (15 heartbeats against 17).

Left: the kernel's share grows faster than the synthesis (64 → 128: 3.4 against 2.7), not yet
located. Per level the engine still walks the whole context a few times (`Layout.split`, the
projection chains of `chainsFrom`, the value tree), cheaply, so a wide telescope is `n · w` small
steps and not `n · log w`; these passes can become incremental without changing the proof.

Limits of the design to keep in mind:

* `blockInstsOf` reads the domain block off the relation's signature and takes every argument
  between the domain and the codomain for an instance of the domain. That holds for
  `HasRevFDerivUpdate`, and only `Layout.mkNode` calls it; used for `idPreOf` in general it broke
  vectorized forward mode (the batch type is such an argument).
* The memo of 4 is keyed by the goal alone: right for `autodiff`, where the consumers of a scope
  share the local context and the discharger. A caller with a different context under the same
  goal would be handed a proof over variables it does not have (an error, not a wrong result).
* The proof shapes of 1 and 2 (`@id T …`, `sealed`) answer what the kernel of Lean 4.35 does with
  a dead `let` and a let-bound function. They stay valid under another kernel; whether they are
  still needed, or still enough, is what `KernelScalingTest.lean` says after a toolchain change.
* The names of the cotangent variables in a printed program follow the layout, so a change of
  the layout policy changes pins such as `Gmm.lean`'s.

## Next steps, in order

1. Locate the kernel's remaining growth on wide contexts; make the per-level passes over the
   context incremental. Wall-clock times of the primals on a quiet machine are still to be taken.
2. The instance forms of the tensor shortcuts (why the rules' bodies stop matching), then the
   shortcuts: the largest part left of the primals' elaboration.
3. The residual `14·n²` of a body under a binder.
