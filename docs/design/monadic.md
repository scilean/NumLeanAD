# Monadic differentiation: decisions and open items

A monadic function `f : X → m Y` is differentiated by giving the monad `m` its own derivative relation, with rules for
`pure` and `bind`, and a rule for `run` that connects it to the derivative of a pure function. The files are
`NumLeanAD/AD/Monad/`: `Fwd.lean` (forward mode), `Rev.lean` (reverse mode), `Tape.lean` (reverse mode with a tape),
`Ref.lean` (programs over references, run in `IO`). Everything is proved: no `sorry`. The rules are theorems applied by
hand; `data_synth` does not differentiate a `do` block (see "Open").

## The classes

* `FwdFDerivMonad K m m'`: the monad `m` has a forward mode whose derivatives live in `m'`. The relation
  `HasFwdFDerivM f f'` relates `f : X → m Y` to `f' : X → X → m' (Y × Y)`.
* `RevFDerivMonad K m m'`: reverse mode. `HasRevFDerivM f f'` relates `f` to `f' : X → m' (Y × (Y → m' X))`: the
  forward pass runs in `m'` and returns the value with a pullback that is again a computation of `m'`.
* Each class has three laws, the rules of a `do` block:
  * `pure_rule`: a pure differentiable function;
  * `comp_rule`: precomposition with a pure differentiable function;
  * `bind_rule`: `fun x => g x >>= fun y => f (x, y)`, a continuation that reads both the variable and the bound value
    (the monadic `let`). In reverse mode the continuation's pullback runs first, then `g`'s on the bound value's
    cotangent, and the variable's two cotangents add.

The design follows old SciLean's `FwdFDerivMonad` (`SciLean/Analysis/Calculus/Monad/FwdFDerivMonad.lean`) with two
changes. It is a relation, in the engine's style, not an equation on a function `fwdFDerivM`. SciLean's `pair` law
was rejected in favour of the `bind_rule` whose continuation takes the pair: that is what a `do` block's `let` needs.

## Instances

| monad | forward `m'` | reverse `m'` | rules |
|---|---|---|---|
| `Id` | `Id` (`HasFwdFDeriv`) | `Id` (`HasRevFDeriv`) | |
| `StateT S m` | `StateT (S × S) m'` | `StateT S m'` | `get`, `set`, `run` |
| `ReaderT ρ m` | `ReaderT (ρ × ρ) m'` | `StateT ρ m'` | `read`, `run` (reverse) |

* **`StateT` is defined through `run`.** `HasFwdFDerivM` of `f` is, by definition, the inner monad's relation of
  `fun (x, s) => (f x).run s` (with the reshuffle `StateT.fwdRun`; in reverse mode `StateT.revRun`). So the instances
  nest: `StateT` over any monad with a forward (reverse) mode whose `m'` is a `LawfulMonad`.
* **Forward `StateT`.** The state's tangent is carried as state. `StateT.set_rule` sets the state's tangent to the
  tangent of `f x`; for a constant that is `0`, a reset. `StateT.run_rule` starts the state's tangent at the tangent of
  the initial state.
* **Reverse `StateT`.** The forward pass's state is the state, the pullback's state is the state's cotangent, threaded
  backward. `StateT.get_rev_rule`'s pullback adds the value's cotangent into the state's; `StateT.set_rev_rule`'s
  pullback reads the state's cotangent as the cotangent of `f x` and resets it to `0`, the mirror of the forward reset.
* **Reverse `ReaderT` lives in `StateT`.** The environment's cotangent must accumulate somewhere, and a pullback
  `Y → m' X` in a reader has no room for it. `ReaderT ρ m` therefore has `m' = StateT ρ m'`: an environment is a state
  nobody sets. `HasRevFDerivM` of `f` is the `StateT` relation of its lift `ReaderT.toStateT`, a monad morphism
  (`ReaderT.toStateT_pure`, `ReaderT.toStateT_bind`), so the laws are `StateT`'s. `ReaderT.read_rev_rule`'s pullback
  accumulates into the environment's cotangent; `ReaderT.run_rev_rule` starts the accumulator at `0`.

## The tape form

`HasRevFDerivTapeM K f τ fP fB` (`fP : X → m' (Y × τ)`, `fB : τ → Y → m' X`) is, by definition, `HasRevFDerivM` of
the recombined pair, as `HasRevFDerivTape` is for pure functions (`docs/design/tape.md`). It holds over any
`RevFDerivMonad`. Rules, in the namespace `HasRevFDerivTapeM`: `pure_rule` (the pure function's tape), `comp_rule`
(tape `τf × τg`), `bind_rule` (tape `τg × τf`, the continuation's backward pass first); and `StateT.get_tape_rule`
(tape `Unit`), `StateT.set_tape_rule` (the value's tape).

## References

`IO` is not a differentiable monad, but a program over references is. The route is parametricity: write the program
against an interface, prove its derivative in a model, run the same program in `IO`.

* **The interface** `MonadRefOf ρ α m`: `getRef r` and `setRef r v`. A program written against it touches a
  reference only through these two operations.
* **The model**: the store of `n` references as a function `Fin n → α` in `StateT`; a write is `Function.update`.
  Its derivative and adjoint are proved (`updateCLM`, `updateCLM_hasAdjoint`). The derivative's model is the value
  store with the tangent store, a reference reading both.
* **Forward rules**: `getRef_rule` (the value and its tangent), `setRef_rule` (the tangent of the written value; `0`
  for a constant, the reset). The derivative program runs over references of `(value, tangent)` pairs.
* **Reverse rules**: `getRef_rev_rule` (the pullback adds into the cotangent of `r`), `setRef_rev_rule` (the pullback
  reads the cotangent of `r` and resets it to `0`). The pullbacks are programs over the same interface, run on the
  cotangent store.
* **In `IO`**: `Refs α n` (the values) and `DiffRefs α n` (values and tangents) implement the interface over
  `ReaderT _ IO`.

The guarantee is the model's. That `IO.Ref` behaves as a store (get after set, independence of distinct references)
is an assumption, not provable inside Lean.

`Tests/NumLeanADTests/Monad/RefTest.lean` proves a program's forward and reverse derivatives in the model at `ℝ` and
runs the same derivative programs in `IO` on `Float`.

## Open

* **The engine on `do` blocks.** `HasFwdFDerivM` and `HasRevFDerivM` are class fields, not registered relations, so
  none of these rules is a `@[data_synth]` rule. Registering them needs a relation of its own (a
  `def HasFwdFDerivM' := FwdFDerivMonad.HasFwdFDerivM` with `@[data_synth out f' in f]`) whose prefix puts the monad
  block (`m`, `m'` and their instances) before `X`. The bind rule's continuation premise is joint in `(x, y)`: the body
  is `bind (g x) (fun y => F x y)` and the premise is about `fun p => F p.1 p.2`. The rule compiler knows slots under
  binders and packed slots (a fold's `(x, acc)`), not a lambda whose binder joins the variable; the bind rule would be a
  packed-slot rule, as `forAllInAcc`'s is.
* **`Function.update` as a rule.** `Function.update.arg_fa.HasFwdFDeriv_rule` is not a `@[data_synth]` rule: its value
  type occurs in the pattern only under the binder of `Fin n → α`, where the matcher does not assign variables, and the
  rule is rejected with a type mask.
* **`modifyRef`** as its own rule (it is `getRef` then `setRef`; a fused rule would avoid the read in the pullback).
* **Allocation of references** inside a program (`newRef`): the model's store grows.
