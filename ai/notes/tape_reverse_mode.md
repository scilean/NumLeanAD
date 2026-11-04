# Reverse mode with an explicit tape

Branch `ad/tape-lane`. The engine's reverse rules emit `(y, fun dy => …)`: the pullback is a
closure, and a fold allocates one closure per iteration, the remaining 30–50× on `llsq`'s gradient
(`benchmarks/GRADBENCH.md`). This lane states reverse mode with the closure split into data and
code, proves the rules, writes two gradients in that form and measures them; the engine is
untouched.

## The relation (`NumLeanAD/AD/Tape/Basic.lean`)

`HasRevFDerivTape K f τ fP fB := HasRevFDeriv K f (fun x => let' (y, t) := fP x; (y, fB t))` with
`fP : X → Y × τ` (the forward pass returns the value and the tape) and `fB : τ → Y → X` (one
backward pass shared by every call site, applied to the tape); `HasRevFDerivTapeUpdate` likewise
over `HasRevFDerivUpdate` with `fB : τ → Y → X → X`; `toHasRevFDeriv`/`toHasRevFDerivUpdate` are
the identity, `toUpdate`/`toTape` the closure conversions. The tape type `τ` is an output: each
rule states the tape of its construct, a composite's tape is the product of its parts', and the
type is known before anything runs, so storage can be laid out (`TapeStack`).

The backward pass does not take the input `x` (the brief's `fB : X → τ → Y → X` was changed):
`comp`, `let` and a fold would have to store every intermediate *input* for their inner backward
passes, the fold every accumulator, whereas with `fB : τ → …` a rule stores exactly what its
backward pass reads and a combinator's tape is a plain product; it is also the planned
`foo.revDerivPullback : foo.Tape → W → X × Y` (`autodiff_command.md`).

## The rules and their tapes

| rule | tape | note |
|---|---|---|
| `id`, `const`, `Prod.fst`, `Prod.snd` | `Unit` | |
| `comp` | `τ_g × τ_f` | backward `f` then `g` |
| `let y := g x; f y x` | `τ_g × τ_f` | the continuation's pullback split into `(dy, dx)` |
| `Prod.mk`, `+`, `-` | `τ_f × τ_g` | |
| `neg` | `τ_f` | |
| `*` (scalars) | `(K × K) × (τ_f × τ_g)` | both operands; a constant one kills the other's slot |
| `•` | `(K × Y) × (τ_f × τ_g)` | both operands |
| `getElem` (`x[i]`) | `Unit` | one-hot, or one `set` of the cotangent |
| `dot` | `(T × T) × (τ_f × τ_g)` | the operands |
| `Fin.foldl` | `τ₀ × S`, `[TapeStack τ_step n S]` | `set` at `i`; backward `Fin.foldr` on `get` |
| `forAllInAcc` over `0...n` | `τ₀ × S` | the loop at the reversed index `(finOfMem k h).rev` |

Every rule is proved from the closure rule (the witnesses agree after reducing the `let'`s). The
fold rule is by induction on the length of a prefix of the fold (`Fin.castLE`, the stack type
fixed): the step composed with the prefix through the witnesses' fields, `get_set_same` for the
last tape, `get_set_other` for the earlier ones. `forAllInAcc (0...n)` is `Fin.foldl n`
(`rcoNativeEntries_nat_map_val`) and `Fin.foldl_rev` gives the rule's `Fin.foldr`.

## `TapeStack` (`AD/Tape/Stack.lean`, `NumLean/Tape/Stack.lean`)

`class TapeStack (τ : Type u) (n : ℕ) (S : outParam (Type u))` with `empty`, `set : S → Fin n → τ
→ S`, `get : S → Fin n → τ` and the laws `get_set_same`, `get_set_other`. Instances: `Unit ↦
Unit` (a loop of tapeless steps tapes nothing), `α × β ↦ Sα × Sβ` (structure of arrays), and over
NumLean, at low priority, `τ ↦ Tensor τ (Fin n)` for any `τ` with a flat representation: `R ↦
R^[n]` (unboxed scalars) and `Tensor R I ↦ Tensor (Tensor R I) (Fin n)` (the stacked slab,
`Tensor R (Fin n × I)`'s layout, which `Tensor.curry` reinterprets); `set`/`get` are NumLean's
block `set`/`readBlock` and the laws are `getElem_set_eq`/`getElem_set_ne`. The slice kernels
`InjectiveView.set`/`View.extract` have no entry lemmas (gaps note G25); `get` copies the block.

## The measurement (`NumLeanADNumLeanTests/TapePrograms.lean`, `tapebench`)

Hand-written in the rules' shape: `gradientTape` (`llsq`; the outer step tapes `(t_i, r_i)` in
`R^[n] × R^[n]`, Horner's step `acc * t + x[j]` tapes `Unit`, `t` the loop constant and the dead
`acc` dropped), `gradientTapeAcc` (the mechanical tape of `*`: `acc` stored per Horner step in an
`R^[m]` stack and read back), and `odeGradientTape` (`rk4StepP`/`rk4StepB`, the step's tape its
five tensor operands, `s` steps in five stacked `Tensor (R^[n]) (Fin s)`). Checked at `Float64`
against `Llsq.gradient`/`Ode.gradient` and the reference files (`TapeTest.lean`): identical to the
last bit on every input. Smoke run (another agent compiling, load 2.9; `taskset -c 3`, 50 reps,
medians in µs; closure = the engine's program):

| input | closure | tape | ratio | tapeAcc | ratio | C++ (`GRADBENCH.md`) |
|---|---:|---:|---:|---:|---:|---:|
| llsq n16 m4 | 2.7 | 0.3 | 8.3 | 0.9 | 2.8 | 0.1 |
| llsq n16 m128 | 117.6 | 3.9 | 29.8 | 7.6 | 15.5 | |
| llsq n64 m4 | 11.8 | 1.1 | 10.1 | 3.8 | 3.1 | |
| llsq n64 m32 | 100.1 | 3.7 | 26.9 | 8.7 | 11.4 | |
| llsq n64 m128 | 482.2 | 15.3 | 31.4 | 30.2 | 15.9 | 9.2 |
| ode n4 s10 | 3.5 | 4.0 | 0.88 | | | closed form |
| ode n16 s10 | 5.8 | 6.5 | 0.89 | | | closed form |

Reading. On `llsq` the tape form removes the per-iteration allocations: the `n·m` Horner steps
tape nothing and run as two scalar loops, 31× faster at n64 m128 and within 1.7× of the C++
reference (the rest is NumLean's per-element cost, `microbench`). Taping one scalar per step (the
unpruned `*` tape) halves the gain but is still 16×: storage is cheap, allocation is not. On `ode`
the closure form already costs one `rk4Step.revDeriv` call per step (ten closures in all), so there
is nothing to win; the tape form is 12% slower: five tensors copied per step into the stacked
storage, and the hand `odeFunB` against the engine's fused pullback.

## What the engine would need

1. An emitter output mode producing `(fP, fB, τ)`: the live set it already computes
   (`liveSets`, `Emit.lean`) is the tape, `fP` returns the value and the tuple of live values,
   `fB` takes it; loop constants hoisted, dead slots dropped (`tape` against `tapeAcc` above).
2. A rule compiler accepting a `Type` output (`out τ fP fB in f`), `TapeStack` synthesized for `S`.
3. `autodiff` emitting `foo.Tape`, `foo.revDerivPrimal`, `foo.revDerivPullback`, the rules
   calling them (`autodiff_command.md`).

## Recommendation

Do it, for the folds: the closure-per-iteration tape is what separates `llsq` from C++, and the
tape form is proved with the same rules. Keep the closure form where a step is one primitive call
(`ode`): the two forms cost the same there. The emitter must prune dead slots and hoist loop
constants: 2× on `llsq`.
