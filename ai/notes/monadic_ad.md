# Monadic differentiation (exploration, 2026-11-06)

Tomas: SciLean defines a "differentiable monad" with its own derivative and rules for `pure` and
`bind`; a rule for `run` (`StateT.run`) connects it to pure differentiation. Forward, then reverse,
then reverse with a tape; `StateT` and `ReaderT`; `IO` with differentiable references (a tangent
reference per registered `IO.Ref`; `set` in the primal resets the tangent).

## Done: forward mode (`NumLeanAD/AD/Monad/Fwd.lean`, all proved)

`FwdFDerivMonad K m m'`: the monad `m` has a forward mode, derivatives in `m'`, the relation
`HasFwdFDerivM f f'` for `f : X → m Y`, `f' : X → X → m' (Y × Y)`, and three laws:
- `pure_rule`: a pure differentiable function;
- `comp_rule`: precomposition with a pure differentiable function;
- `bind_rule`: `fun x => g x >>= fun y => f (x, y)`, the continuation reading the variable and the
  bound value (the monadic `let`), derivative `g' x dx >>= fun ydy => f' (x, ydy.1) (dx, ydy.2)`.

Instances, the laws proved:
- `Id`: `HasFwdFDerivM` is `HasFwdFDeriv`.
- `StateT S m` over any `FwdFDerivMonad K m m'` with `LawfulMonad m'`: `m' := StateT (S × S) m'`,
  the state's tangent carried as state. `HasFwdFDerivM` of `f` is by definition the inner monad's
  relation of `fun (x, s) => (f x).run s` (with the reshuffle `StateT.fwdRun`). So `StateT` nests.
  Rules: `get` (the state and its tangent), `set (f x)` (the state's tangent the tangent of `f x`:
  `0` for a constant, the reset), `run` (`(f x).run (s x)`: a computation of the inner monad, the
  state's tangent started at the tangent of `s x`).
- `ReaderT ρ m`: `m' := ReaderT (ρ × ρ) m'`, `read`.

This follows old SciLean's `FwdFDerivMonad` (`SciLean/Analysis/Calculus/Monad/FwdFDerivMonad.lean`),
as a relation (the engine's style) rather than an equation on a `fwdFDerivM` function, and with
`comp_rule` a law: SciLean's `pair` law is replaced by the `bind_rule` whose continuation takes the
pair, which is what a `do` block's `let` needs.

## Not done: the engine on `do` blocks

The rules are not yet `@[data_synth]` rules. The bind rule's continuation premise is joint in
`(x, y)`: the body is `bind (g x) (fun y => F x y)` and the premise is about
`fun p => F p.1 p.2`. The rule compiler knows slots under binders (`∀ i`, a family indexed by `i`)
and packed slots (the folds' `(x, acc)`), not a lambda whose binder joins the variable. The packed
slot is the closest: `fun y => F x y` is a fold step at the packed `(x, y)`; the bind rule would be a
packed-slot rule (`Rule.slotPacked`), as `forAllInAcc` is. Then `HasFwdFDerivM` must be a registered
relation: a class field is not; a `def HasFwdFDerivM' := FwdFDerivMonad.HasFwdFDerivM` with
`@[data_synth out f' in f]` and the monad block of the prefix (`m`, `m'`, their instances) before
`X`.

## Done: reverse mode (`NumLeanAD/AD/Monad/Rev.lean`, all proved)

`RevFDerivMonad K m m'`: `HasRevFDerivM f f'` for `f : X → m Y`, `f' : X → m' (Y × (Y → m' X))`:
the forward pass runs in `m'` and returns the value and a pullback that is again a computation of
`m'`. Laws `pure_rule`, `comp_rule`, `bind_rule` (the continuation's pullback first, then `g`'s on
the bound value's cotangent, the variable's two cotangents added).

- `Id`: `HasRevFDeriv`.
- `StateT S m`: `m' = StateT S m'`, the forward pass's state the state, the pullback's state the
  state's cotangent (threaded backward). `HasRevFDerivM` is the inner relation of
  `fun (x, s) => (f x).run s` (`StateT.revRun`). Rules: `get` (the pullback adds the value's
  cotangent into the state's), `set (f x)` (the pullback reads the state's cotangent as the
  cotangent of `f x` and resets it to `0`: the mirror of forward mode's reset), `run`.
- `ReaderT ρ m`: the environment's cotangent must accumulate somewhere, and `Y → m' X` has no room
  for it in a reader, so `m' = StateT ρ m'`: an environment is a state nobody sets. `HasRevFDerivM`
  of `f` is the `StateT` relation of its lift `ReaderT.toStateT` (a monad morphism, `toStateT_pure`,
  `toStateT_bind`), so the laws are `StateT`'s. Rules: `read` (the pullback accumulates into the
  environment's cotangent), `run` (started with the accumulator `0`).

## Done: reverse mode with a tape (`NumLeanAD/AD/Monad/Tape.lean`, all proved)

`HasRevFDerivTapeM K f τ fP fB` (`fP : X → m' (Y × τ)`, `fB : τ → Y → m' X`) is by definition the
closure relation of the recombined pair, as `HasRevFDerivTape` is for pure functions; over any
`RevFDerivMonad`. Rules: `pure` (the pure tape), `comp` (`τf × τg`), `bind` (`τg × τf`, the backward
pass the continuation's first), `StateT.get` (tape `Unit`), `StateT.set` (the value's tape).

## Done: references (`NumLeanAD/AD/Monad/Ref.lean`, all proved)

The interface `MonadRefOf ρ α m` (`getRef`, `setRef`). The model: the store `Fin n → α` in
`StateT`, a write `Function.update` (its derivative and adjoint proved: `updateCLM`,
`updateCLM_hasAdjoint`). Forward: `getRef_rule` (the value and its tangent), `setRef_rule` (the
tangent of the written value: `0` for a constant, the reset); the derivative program runs over
references of `(value, tangent)` pairs. Reverse: `getRef_rev_rule` (the pullback adds into the
cotangent of `r`), `setRef_rev_rule` (the pullback reads the cotangent of `r` and resets it to `0`);
the pullbacks are programs over the same interface, run on the cotangent store. In `IO`: `Refs`
(the values) and `DiffRefs` (values and tangents) implement the interface;
`Tests/NumLeanADTests/Monad/RefTest.lean` proves a program's derivatives in the model and runs the
same derivative programs in `IO` on `Float`.

The guarantee is the model's: `IO.Ref` behaving as a store (get after set, independence of distinct
references) is the assumption, not provable inside Lean. A program written against the interface
cannot touch a registered reference except through `getRef`/`setRef`.

Engine: `holeify` (`Rule.lean`) now matches non-dependent function types in a rule's pattern. The
`Function.update` rule still does not compile: its value type occurs only under the binder of
`Fin n → α`, which `Sym`'s matcher does not assign (a type mask); the rules here are applied by hand.

## Not done

- The engine on `do` blocks: `HasFwdFDerivM`/`HasRevFDerivM` as registered relations, the bind rule
  as a packed-slot rule (below), so that `data_synth` differentiates a `do` block.
- `modifyRef` as a rule (it is `getRef` then `setRef`; a fused rule would avoid the read in the
  pullback), allocation of new references inside a program (`newRef`: the model's store grows).

## Reverse mode (the design notes before the implementation)

`RevFDerivMonad K m m'`: `HasRevFDerivM f f'`, `f' : X → m' (Y × (Y → m' X))`? For `StateT` the
pullback must pull back the state's cotangent too: `f' x : StateT S m' (Y × (Y × S → S × X))` in
spirit — the inner derivative of `fun (x, s) => (f x).run s` in reverse mode, `(x, s) ↦ ((y, s'),
fun (dy, ds') => (dx, ds))`. The reverse relation of `StateT` is then definitionally the inner
reverse relation of the run function, as for forward mode; `bind` is the reverse chain rule with
the state threaded forward and its cotangent backward. Old SciLean's
`HasRevFDerivMonad`/`RevFDerivMonad` files are the model. With a tape: the forward pass records the
states (the tape of `StateT` is the sequence of intermediate states), the backward pass runs the
continuations' pullbacks in reverse.

## `IO` with differentiable references

`IO` is not a differentiable monad, but programs over references are. The formal route is
parametricity: write the program over an interface, prove in a model, run in `IO`.

1. An interface `MonadRef ρ m` (`newRef`, `get`, `set`, `modify` on references `ρ α`) with the laws
   of a heap (get after set, set after set, independence of distinct references).
2. A model: `StateT Heap Id` for a heap of the registered references (a product of their values, or
   a finite map), where the program is a function of the heap: differentiable by the `StateT`
   instance above.
3. The tangent program: each registered reference `r` has a tangent reference `dr` (a `DiffRef α`
   = a pair of `IO.Ref α`); `get r` becomes reading both, `set r v` becomes writing `v` and its
   tangent (`0` for a constant: the reset Tomas described), `modify r f` writes `f v` and
   `df v dv`. In the model this is exactly `StateT.get_rule`/`set_rule` on the heap with its tangent
   heap `(Heap × Heap)`.
4. The bridge: a theorem that the `IO` implementation of the interface agrees with the model on the
   registered references (the heap laws), so a program proved differentiable in the model has, in
   `IO`, the tangent program's semantics. Unregistered references and other `IO` actions are
   constants (their values carry no tangent); an `IO` action that reads a registered reference's
   value into an unregistered place breaks the derivative and should be rejected by the interface
   (only the interface's operations touch registered references).

What this needs: the `MonadRef` interface and its laws, the heap model, `DiffRef`, and the rules
`get`/`set`/`modify` stated over the interface. The forward rules are the `StateT` ones above
through the model.
