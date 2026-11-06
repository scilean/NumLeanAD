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

## Reverse mode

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
