# Reverse mode with an explicit tape

Branch `ad/tape-lane`. The engine's reverse rules emit `(y, fun dy => …)`: the pullback is a
closure, and a fold allocates one closure per iteration, the remaining 30–50× on `llsq`'s gradient
(`Benchmarks/GRADBENCH.md`). This lane states reverse mode with the closure split into data and
code, proves the rules, writes the gradients of six evals in that form and measures them against
the closure form (engine untouched).

## The relation (`NumLeanAD/AD/Tape/Basic.lean`)

`HasRevFDerivTape K f τ fP fB := HasRevFDeriv K f (fun x => let' (y, t) := fP x; (y, fB t))` with
`fP : X → Y × τ` (the forward pass returns the value and the tape) and `fB : τ → Y → X` (one
backward pass shared by every call site, applied to the tape); `HasRevFDerivTapeUpdate` likewise
over `HasRevFDerivUpdate` with `fB : τ → Y → X → X`; `toHasRevFDeriv`/`toHasRevFDerivUpdate` are
the identity, `toUpdate`/`toTape` the closure conversions. The tape type `τ` is an output: each
rule states the tape of its construct, a composite's tape is the product of its parts', and the
type is known before anything runs, so storage can be laid out (`TapeStack`). The backward pass
does not take the input `x`: a rule stores exactly what its backward pass reads (an input goes in
as a slot when it is read), a combinator's tape is a plain product, loop constants are hoisted.

## The rules and their tapes

| rule | tape | note |
|---|---|---|
| `id`, `const`, `Prod.fst`, `Prod.snd`, `getElem` | `Unit` | |
| `comp`, `let y := g x; f y x` | `τ_g × τ_f` | the continuation's pullback split into `(dy, dx)` |
| `Prod.mk`, `+`, `-`; `neg` | `τ_f × τ_g`; `τ_f` | |
| `*`, `•`, `dot` | both operands `× (τ_f × τ_g)` | a constant operand kills the other's slot |
| `Fin.foldl`, `forAllInAcc` over `0...n` | `τ₀ × S`, `[TapeStack τ_step n S]` | `set` at `i`; backward reversed on `get` |

Every rule is proved from the closure rule (the witnesses agree after reducing the `let'`s); the
fold rule by induction on a prefix of the fold (`Fin.castLE`), `get_set_same`/`get_set_other`;
`forAllInAcc (0...n)` is `Fin.foldl n` (`rcoNativeEntries_nat_map_val`), `Fin.foldl_rev` gives
the backward loop. `TapeStack τ n S` (`AD/Tape/Stack.lean`): `empty`, `set`, `get`, two laws;
instances `Unit ↦ Unit`, `α × β ↦ Sα × Sβ` (structure of arrays), over NumLean at low priority
`τ ↦ Tensor τ (Fin n)` for a flat `τ` (`R ↦ R^[n]` unboxed, `Tensor R I ↦` the stacked slab;
`set`/`get` copy the block), and by reference `TapeStack.vector : TapeStack τ n (Vector τ n)`
(`AD/Tape/Vector.lean`, a definition selected with `letI`: as a global fallback instance it was
taken inside a product's stack in place of the dense instance, the search returning the first
answer that completes). The instance search does not resolve a product of more than about ten
tapes: `lstm`'s layer tape is laid out as four slabs `Tensor (R^[b]) (Fin k)`.

## The measurement (`Tests/NumLeanADNumLeanTests/Tape*.lean`, `tapebench`)

Hand-written in the rules' shape and checked at `Float64` against the engine's programs and the
reference files (`TapeTest.lean`, `TapeEvalsTest.lean`): identical to the last bit everywhere
(`lstm`'s one-pass form within `1e-12`, in fact identical). Smoke run (another account running
Houdini, load 1.5–1.8; `taskset -c 3`, 50 reps, medians in µs; closure = the engine's program;
the coordinator re-runs quiet):

| eval, input | tape of a step (per step) | closure | tape (copy) | ratio | by reference | ratio |
|---|---|---:|---:|---:|---:|---:|
| llsq n16 m4 … n64 m128 | `(t_i, r_i)`, two scalars | 2.9 … 479 | 0.34 … 15.6 | 8.4 … 31 | | |
| ode n4 s10 / n16 s10 | five `R^[n]` | 3.5 / 6.0 | 4.0 / 6.3 | 0.87 / 0.95 | | |
| kmeans k2 n8 d2 / k3 n16 d4 | `v_i : R^[d]` | 1.17 / 2.96 | 0.98 / 2.53 | 1.19 / 1.17 | 0.95 / 2.45 | 1.23 / 1.21 |
| lse n4 / n128 | `x` by reference, no loop | 0.06 / 0.97 | 0.10 / 1.62 | 0.60 / 0.60 | | |
| gmm d2 / d10 (k5 n10) | `R^[k+1]`, `2 (k+1)` of `R^[d]` | 27 / 287 | 13.1 / 55.9 | 2.05 / 5.12 | 12.2 / 54.4 | 2.21 / 5.27 |
| lstm l2 c4 / l2 c16 / l4 c16 | per layer 15 `R^[b]`, per step 4 `R^[b]`, `R` | 19.6 / 94.6 / 234 | 17.3 / 80.7 / 179 | 1.14 / 1.17 / 1.31 | 14.6 / 68.1 / 157 | 1.35 / 1.39 / 1.49 |
| lstm, two passes as the closure form | same | | 25.0 / 117 / 272 | 0.79 / 0.81 / 0.86 | | |

## Where the tape form loses and why

1. A step that is one primitive call on tensors (`ode`; `lstm` with the closure form's two passes
   through the layers, `jacobianTape2`): the closure form costs one closure per step, and the
   tape form pays a block copy per taped tensor at `set` and another at `get`; with small tensors
   (`n ≤ 16`, `b = 7`) the copies exceed the closure, 5–20% slower. By reference (`Vector`) the
   copies vanish and `lstm` turns into a 1.35–1.49× gain (the one-pass form; the two-pass by
   reference was not timed). `ode` by reference was not written: expect neutral.
2. `lse` (0.60): no loop, the tape is the input; the hand program keeps the `1 •` that the
   emitter's `ops_simp` removes; normalized, the tape form *is* `x.softmax`, the closure form.
3. `kmeans` (1.2×): both forms spend their time in `sqDist`'s pullback, a full `R^[k+1, d]`
   cotangent allocated from `0` and added to the accumulator per point; the closure is a small
   part. The accumulating (`Update`) form in place would be the gain, in either form.

Where it wins and why: `llsq` (8–31×) removes the closure per scalar step; `gmm` (2–5×) because the
closure form of `ofFn` re-evaluates `f' i x`, the component's whole forward pass (`qTimesX` with
its inner loop, `sqnorm`), inside the pullback at every component, and the tape stores it; `lstm`
one pass (1.1–1.5×) because the closure form pulls back through the layer loop twice (its result
is consumed through `a.1` and `a.2`) and recomputes every gate in the backward pass.

Rule of thumb for the emitter. Scalars: tape by copy in `R^[n]` (unboxed; a `Vector` would box).
Tensors: by reference (`Vector`), never a copy into a slab unless the tensor is assembled from
scalars anyway (then assemble it in the slab). A step that is one primitive call with a tensor tape
and no `ofFn` inside: closure or by-reference tape, equal within 10%. An `ofFn` whose body has a
forward pass: always the tape (per-index stack), the closure form recomputes.

## The design for both forms (2026-11-05, Tomáš: support both, no hardcoded policy, no hacks)

The engine supports both forms and holds no policy. Closure form stays what it is. Tape form is a *fold rule with a tape premise*:

- **The rule:** `forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule`, closure relation in the conclusion (one closure per call), the step a closure
  premise plus `TapeSplit (f' i) (fP i) (fB i)`. A program with a tape fold is an ordinary closure program to everything around it, which is why no
  multi-output relation is needed at the nodes, and why bundling the outputs is not needed either: bundling lets outputs share `let`s (SciLean's
  `BoundingBall₂` center and radius), while `fP` and `fB` by design share nothing but the tape.
- **The engine's job, in `packedSlot`:** the step's child is synthesized as usual and then *split* (`splitChild`): the free variables of its forced
  pullback are the tape, `τ` their product, `fP` the primal returning the tuple, `fB` the pullback over its projections, and the split's proof is the child's
  `e'`, which goes through `t`. `TapeStack τ n S` is synthesized, with `S` an `outParam`.
- **Policy lives in the program:** the storage is the `TapeStack` instance, and which folds use the stack is a matter of rule selection (a
  wrapper on the fold, or a local attribute as `Gmm` does for the stored `ofFn` rules). The rule of thumb below is advice for writing
  programs, not engine logic.
- **Rejected:** a rewriting pass over normalized output, which would depend on the emitter's exact shape.
- **Nesting:** an inner tape fold's stack is a value in the outer step's live set, so nesting needs nothing extra; an empty live set is `Unit`,
  stored as `Unit`, which is how Horner's step costs nothing.

### Status of that design (`ad/tape-folds`, not merged)

Implemented: `TapeSplit` premise, `ArgSource.split`, `splitChild`, the emitter substituting dependent arguments, and a `let` under a binder
(`letIn_rule`, `letIn_const_rule`, `Fwd.visit`). `TapeEngine.llsqGradientStack` synthesizes through both loops and is kernel-checked.

**The bar is met on `llsq`.** Quiet, 50 reps, CPU 3, n64 m128, medians, µs:

| form | first attempt (197a4a2) | now |
|---|---:|---:|
| closure `Llsq.gradient` | 474 | 293 |
| engine tape `llsqGradientStack` | 141 | 28.6 |
| hand `gradientTapeAcc` | 30 | 29.6 |
| hand `gradientTape` | 15.7 | 15.9 |

1.8× over the best hand form, target under 2×. Results identical to the closure form to the 6 decimals printed. Measured by timing hand-edited copies of the
engine's program with one difference removed each time:
1. `let` under a binder (the primal's `let t`, `let r` kept, `-zeta`): 141 → 91. The closure form gets the same fix, 474 → 293. It ran Horner's backward loop
   once per factor of `r * r`, and stored the constant `node n i` per inner step; `t` is now a binder parameter, so Horner's tape is `Unit`.
2. The loop state (`forAllInAcc₂`, NumLean's two-variable loop): 91 → 28.6. **This was not on my list of causes, which I had read off the program**: the base
   loop allocates the state pair per step, while `for_all_fast` with two `mut`s gets the components as two loop arguments. Threading `dx₂` through the
   inner state (cause 3) is only about 3%: 91 → 88.

What is left between 28.6 and 15.9 has not been measured. Candidates: the inert `dx₂` in the inner state and the writes of the `Unit` stack (`0 + dy` is gone: `ops_simp` removes it).

**Correction.** The earlier version of this note said the stack form was "accepted by the kernel". It was not: `assuming … rewrite_by` kept the rewritten term
and dropped the proof, so a `def`'s proof never reached the kernel, and the stack form's proof was ill-formed (`fP`, `fB`, `hs` were free variables in a
declaration before their binders). `assuming` now sends the equation to the kernel as an auxiliary theorem. That found two defects, both fixed: this one (the
split's pieces are declarations of an `x`-free scope, `withScope (ownDomain := true)`, and the scope's equations move to `decls` when a rule takes a split) and
one older (gaps note E23: a rule's `Prop` class hypothesis inside its codomain's instance was a `default` in the declared type of `h`).

Families now state the tape: `qv' := (qv.1, tape)` with `F' x = qv'` by `t` under `funext` (`forceFam`), so a rewrite in a tape is visible to whatever reads the
family, and the emitter's lambda pairing and `lamBridge` are gone, with no pin moved.

**Across primitives (`gmm`).** `Tensor.ofFn`'s stack rule (`Tape/OfFn.lean`), and `autodiff (rules := tape)` with file-local rules, so that a loop calling a primitive stores its tape.
The first version copied whole parameter tensors per point: `pointTerm.Tape` was `(am, ql, y)`. An input is no slot now: `TapeSplit f' c fP fB` hands the backward pass `c x`, `splitChild` reads a
projection chain of `x` from it, and a primitive's pullback takes its named arguments. At one named argument the pullback also accumulates in place (`revDerivUpdatePullback`), routed at a projection
chain, which is why `gmm`'s primitives take one tuple. `gmm` d10: 192 → 96 µs (hand 58), and the stored `ofFn` rules are gone (E15).

**Served.** `llsq` and `gmm` run in tape form. `Llsq.gradientClosure` stays for the comparison in `tapebench`.

**The policy is the program's.** Per file `attribute [local data_synth 1200] …`, per site `Tensor.ofFnStacked` and `forAllInAccStacked` (`Tape/Stacked.lean`, ordinary definitions and rules). The engine
holds no switch. It has to stay a choice: `det` l5 in tape form went from 20.5 to 25.5 µs (cause not measured; its tape does hold a whole minor per column), and the hand-written tapes do not beat the closure on
`ode`, `kmeans`, `lse`, `lstm`. A rule of thumb from those numbers, not measured beyond them: a tape pays for long loops of cheap steps, or entries that are expensive to recompute.

Open: several named arguments keep `dx + da` (`gmm`'s `qTimesX`); the gap of `gmm` to hand-written and of `llsq` from 28.5 to 15.5 is not attributed; `TapeStack` copies a tensor slot by value, by
reference not tried through the engine (hand-written `gmm` shows no difference); merging into `ad/numlean-rules` is undecided. E21 lead: the comment in `mkInstCore` says `shareCommon` conflates two lets
differing only in type, which is E21's symptom.

## What the engine needs

State after the E16/E17/tape round on `ad/numlean-rules`:

1. Done, independent of the tape (gaps note E16, E17): a value used more than once is let-bound
   before the reverse telescope (`Rev.shareLets`), so the `let_rule` sums its cotangents and pulls
   back once (`lstm`'s layer loop runs backward once per step, jacobian 1.6× in a smoke run); a
   one-argument primitive at the engine's variable or a projection chain of it accumulates in place
   through its `foo.revDerivUpdate` and `simple` rule (`kmeans`: no zero `R^[k+1, d]` per point;
   `gmm`'s `expEntries`/`rowSums`). Left of E17: several named arguments on chains (`pointTerm am
   ql`, `stepBody P s`) keep the `fn` rule's `dx + da`.
2. Done at the `autodiff` level: `autodiff foo in x (rules := tape)` produces `foo.Tape`,
   `foo.revDerivPrimal`, `foo.revDerivPullback` and `foo.arg_x.HasRevFDerivTape_uncurried`
   (`Autodiff.generateTape`): the tape is the live set of the closure program's pullback (the
   variables its closure captures, named arguments included: an input the backward pass reads is a
   slot), the primal telescope returns `(y, tuple)`, the pullback's body runs over the tuple's
   projections, and the theorem is the closure theorem by `rfl` (the recombined pair reduces to the
   closure program). Every slot is by reference (a tuple of the values, no stack); a fold or a
   nested primitive inside `foo` contributes its closure-form pullback as one slot of the tape.
   Checked: `Tests/NumLeanADNumLeanTests/AutodiffTest.lean` (`quad`, bit-identical to the closure form).
3. Left, the engine's tape mode proper, in the order the design needs them:
   - The rule compiler and `@[data_synth]` take exactly one output (`out f' in f`; `addRelDecl`
     rejects more), so `HasRevFDerivTape K f τ fP fB` is not registered; the extension is a
     relation with several outputs, one of them a `Type`, and `Pre`/`Node`/the templates over them.
   - The fold in tape form is the gain (`llsq` 8–31×, the stack `R^[n]` for scalars by copy,
     `letI := TapeStack.vector` for tensors) and needs the engine, not a post-pass: at a packed slot
     (`Fwd.packedSlot`, `famNodePacked`) the forced child closure (`forceFam`) already has the
     step's live set as the free variables of its tape bindings; the step's `fP i xa = (a, tuple)`
     and `fB i t dz dxa = let' tuple := t; tape` are that repackaging, and the fold's tape rule
     (`Fin.foldl.arg_initf.HasRevFDerivTapeUpdate_rule`) replaces the closure fold rule with the
     premise `HasRevFDerivTapeUpdate … τ (fP i) (fB i)`, whose proof from the child's
     `HasRevFDerivUpdate` goes through the family equations `e'ᵢ : F'ᵢ xa = qvᵢ` and the bridges
     `tᵢ : (qvᵢ).2 dz dx = tapeᵢ` (`Emit.lamBridge`), never by `rfl` against the raw `F'` (the
     emitter's propositional tier makes the two differ). The stack type `S` is emitted from the
     components (`instProd` recursion fails past ten tapes), `Unit` slots and loop constants
     dropped, `0.1`/`0.2` of the virtual pair simplified (`Prod.fst_zero` in the tier).
   - The `ofFn` tape rule (E15, another branch) for the `gmm` gain, and the `TapeStack` of its
     index.
   - `Llsq.gradient` in tape form through the engine, bit-identical to `TapePrograms.gradientTape`,
     served as `llsq/gradientTape` beside the closure form until the owner switches; the timing
     against the hand-written program in `tapebench`.
