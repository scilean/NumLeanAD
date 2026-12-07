# Reverse mode with a tape: decisions and open items

The reverse rules of the engine emit `(y, fun dy => …)`: the pullback is a closure that captures every value it reads.
A fold then allocates one closure per iteration, and an `ofFn` either recomputes each entry in the pullback or stores a
closure per entry (`E15`, `docs/design/engine-limits.md`). The tape form splits the closure into data and code: the
forward pass returns the value and a **tape** (the values the backward pass reads), and the backward pass is one
function, shared by every call site, applied to the tape. A loop can then write its steps' tapes into flat storage.

The files: `NumLeanAD/AD/Tape/` (the relations, the generic rules, the stacks), `NumLeanAD/Rules/NumLean/Tape/` (the
`Tensor` rules, the dense stacks, the per-site wrappers), the `(rules := tape)` option of `autodiff`
(`NumLeanAD/Meta/Autodiff.lean`, described in `docs/design/autodiff.md`). Everything is proved: no `sorry`.
Measurements: `docs/performance/gradbench.md` (GradBench and `tapebench`).

## The relations

* `HasRevFDerivTape K f τ fP fB` with `fP : X → Y × τ` and `fB : τ → Y → X` is, by definition, the closure relation
  `HasRevFDeriv K f (fun x => let' (y, t) := fP x; (y, fB t))`. `HasRevFDerivTapeUpdate` stands over
  `HasRevFDerivUpdate` the same way, with `fB : τ → Y → X → X`. `toHasRevFDeriv` and `toHasRevFDerivUpdate` are the
  identity; `toUpdate` and `toTape` convert between the two forms.
* **The tape type is an output.** Each rule states the tape of its construct and a composite's tape is the product of
  its parts'. The type is known before anything runs, so storage can be laid out.
* **The backward pass does not take the input `x`.** The pullback of a composite needs the inputs of its inner
  functions, which only the tape can carry. A rule stores exactly what its backward pass reads: `x[i]`, `+`, the
  projections tape `Unit`; `*`, `•`, `dot` tape their operands. A product of `Unit`s costs nothing.
* Every rule is the closure rule read through the `let'`: the two witnesses agree once the `let'`s are reduced.

## The rules

| construct | tape | file |
|---|---|---|
| `id`, `const`, `Prod.fst`, `Prod.snd` | `Unit` | `AD/Tape/Basic.lean` |
| `comp`, `let` | `τ_g × τ_f` | `AD/Tape/Basic.lean` |
| `Prod.mk`, `+`, `-`; `neg` | `τ_f × τ_g`; `τ_f` | `AD/Tape/Basic.lean` |
| `*`, `•` | the operands beside `τ_f × τ_g` | `AD/Tape/Basic.lean` |
| `x[i]` | `Unit` | `Rules/NumLean/Tape/Rules.lean` |
| `dot` | the operands beside the operands' tapes | `Rules/NumLean/Tape/Rules.lean` |
| `Fin.foldl`, `forAllInAcc` over `0...n` | `τ₀ × S`, `[TapeStack τ n S]` | `AD/Tape/Stack.lean`, `Rules/NumLean/Tape/Rules.lean` |

The fold rule writes step `i`'s tape at `i` and runs the backward pass as `Fin.foldr`, step `n - 1` first. It is proved
by induction on a prefix of the fold (`Fin.castLE`) with the two laws of the stack. `forAllInAcc` over `0...n` is
`Fin.foldl n` (`forAllInAcc_zero_range_eq_fin_foldl`).

These rules are theorems, not `@[data_synth]` rules: `HasRevFDerivTape` is not a registered relation (see "Open").
What the engine runs are the **stack rules** below.

## Stacks

`TapeStack τ n S` (`AD/Tape/Stack.lean`) is storage `S` for `n` tapes of type `τ`: `empty`, `set`, `get`, and the laws
`get_set_same`, `get_set_other`. `S` is an `outParam`, determined by `τ` and `n`. Instances:

* `Unit ↦ Unit`: a fold of tapeless steps stores nothing.
* `α × β ↦ Sα × Sβ`: a structure of arrays.
* Over NumLean, at low priority (`Rules/NumLean/Tape/Stack.lean`): a type with a flat representation is stacked as
  `Tensor τ (Fin n)`. `R ↦ R^[n]` is an unboxed array; `Tensor R I ↦` the `n` tensors in one buffer. `set` and `get`
  copy the block. The low priority keeps a product stored as a product of stacks, not as one tensor of pairs.
* By reference, `TapeStack.vector : TapeStack τ n (Vector τ n)` (`AD/Tape/Vector.lean`): no copy. It is a definition
  that a program selects with `letI`. A global fallback instance was rejected: with `S` an output, the search through a
  product of tapes returns the first answer that completes, and the fallback won over `instProd` deep inside a product
  (a product of ten tensors came out as six slabs and one `Vector`).

The instance search does not resolve a product of more than about ten tapes: the hand-written `lstm` lays its layer
tape out as four slabs.

## The engine: stack rules with a split

* **The rule.** A stack rule (`Fin.foldl.arg_initf.HasRevFDerivUpdate_stack_rule`,
  `forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule`, `Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule`) has the
  closure relation in its conclusion, with one closure per call instead of one per step. Its step is an ordinary closure
  premise plus `TapeSplit (f' i) c (fP i) (fB i)`.
* **The engine's job.** At a packed slot the engine synthesizes the step's child as usual and then splits it
  (`splitChild`): the free variables of its forced pullback are the tape, `τ` is their product, `fP` returns the tuple,
  `fB` is the pullback over its projections, and the split's proof is the child's equation. `TapeStack τ n S` is
  synthesized. An input, or a projection chain of it, is no slot: `TapeSplit` hands the backward pass `c x`, and the
  engine reads the projection chain from it.
* **No multi-output relation at the nodes.** A program with a tape fold is an ordinary closure program to everything
  around it. Bundling `fP` and `fB` as one output is not needed: bundling lets outputs share `let`s, and `fP` and `fB`
  share nothing but the tape.
* **Nesting** needs nothing extra: an inner tape fold's stack is a value in the outer step's live set. An empty live set
  is `Unit`, stored as `Unit` (Horner's step in `llsq` costs nothing).
* A rewriting pass over the normalized output was rejected: it would depend on the emitter's exact shape.

## The policy is the program's

The engine holds no switch between the closure form and the tape form. The stack rules are not default rules:

* A file opts in for all its folds or `ofFn`s with `attribute [local data_synth 1200] …` (`llsq`, `kmeans`'s
  `sqDist`, `gmm`'s `ofFn` in `Benchmarks/NumLeanADGradBench/`).
* A site opts in with `Tensor.ofFnStacked` or `forAllInAccStacked` (`Rules/NumLean/Tape/Stacked.lean`): ordinary
  definitions, equal to `Tensor.ofFn` and `forAllInAcc`, whose reverse rule is the stack rule. A step whose tape has
  no `TapeStack` (it holds a closure) is an error at such a site; it does not fall back.

It has to stay a choice. The tape pays for long loops of cheap steps (`llsq`) and for entries that are expensive to
recompute (`gmm`'s `ofFn`, whose closure form re-evaluates each component's forward pass in the pullback). It loses
where a step is one primitive call on small tensors: the dense stack copies each taped tensor at `set` and at `get`,
which can cost more than the closure. `det` in tape form was slower (l5: 20.5 µs to 25.5 µs, 2026-11-05, machine not
recorded) and stays in closure form. For a tensor tape, storage by reference (`TapeStack.vector`) avoids the copies.

## `autodiff (rules := tape)`

`autodiff foo in x (rules := tape)` (implies `rev`; the closure form stays the default) generates:

* `foo.Tape`: the product of the live values of `foo.revDeriv`'s pullback (`Unit` when empty);
* `foo.revDerivPrimal`: the primal returning `(value, tape)`;
* `foo.revDerivPullback`: the pullback's body over the tape's projections and the named arguments; an input is no slot;
* `foo.arg_x.HasRevFDeriv_tape_uncurried`: from the closure theorem by `rfl`;
* `foo.arg_x.HasRevFDerivUpdate_tape_rule`: the `fn` rule over the two programs, local to the file at priority 1200, so
  a loop calling `foo` can store its tape with a stack rule. Another file opts in with
  `attribute [local data_synth 1200]`.

With one named argument the accumulating form is also generated in tape form (`foo.UpdateTape`,
`foo.revDerivUpdatePrimal`, `foo.revDerivUpdatePullback`, a local `simple` rule at priority 1210). A fold inside `foo`
is one slot of the tape, in closure form unless the file opts in to the stack rule. The tape form of a recursive
function is not supported (an error).

## Tests and benchmarks

* `Tests/NumLeanADNumLeanTests/StackRuleTest.lean`, `StackedSiteTest.lean`: the stack rules and the per-site wrappers
  through the engine, as `example`s checked by the kernel.
* `TapeEngine.lean`, `TapeEngineTest.lean`: `llsq` in tape form through the engine (Horner's step tape `Unit`), against
  the closure form `Llsq.gradientClosure` at `Float64`.
* `TapePrograms.lean`, `TapeKMeans.lean`, `TapeGmm.lean`, `TapeLstm.lean`: hand-written tape-form gradients of `llsq`,
  `ode`, `kmeans`, `lse`, `gmm`, `lstm` in the shape of the rules, with copying and by-reference stacks. `TapeTest.lean`
  and `TapeEvalsTest.lean` check them against the closure form and the GradBench reference files: identical to the last
  bit where the operations are the same in the same order (`lstm`'s one-pass backward pass sums two cotangents the
  closure form pulls back separately, and is within `1e-12`).
* `Benchmarks/NumLeanADTapeBench.lean` (`lake build tapebench`): the hand-written and engine tape forms against the
  closure form. Results: `docs/performance/gradbench.md`.

## Open

* **A registered tape relation.** The rule compiler and `@[data_synth]` take exactly one output (`out f' in f`), so
  `HasRevFDerivTape K f τ fP fB` (three outputs, one of them a `Type`) is not registered and the rules of the table are
  applied only through the stack rules' split.
* **The gap to the hand-written form.** On `llsq` n64 m128 (2026-11-05, `tapebench`, one core, machine not recorded)
  the engine's tape form took 28.6 µs, the hand-written `gradientTape` 15.9 µs, the closure form 293 µs. The rest is
  not attributed; candidates are the inert `dx₂` in the inner loop state and the writes of the `Unit` stack. On `gmm`
  d10 (2026-11-05, `gradbench-time`, one core, machine not recorded) the engine's tape form took 96 µs, the
  hand-written one 58 µs, also not attributed.
* **Several named arguments** on projection chains (`gmm`'s `qTimesX`) keep the `fn` rule's `dx + da`: the
  accumulator of several projection chains is not routed.
* **Tensor slots by reference through the engine.** The dense stack copies a tensor slot by value; storage by
  reference was tried only in hand-written programs.
