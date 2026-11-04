# Domain-restricted AD: the design (not implemented)

The problem (gaps note E14, E18): the division, `log` and `sqrt` rules carry `∀ x, g x ≠ 0` over
the whole domain of the function, a value branch `if 0 < c x then … else …` has no rule, and both
are facts of the data (ba's depth, Rodrigues' `‖rot‖`, ht's `‖aa‖ < 10⁻⁴`). The hypotheses form
(`autodiff … (assuming := (h : ∀ v : R^[3], v[2] ≠ 0))`, `Ba.lean`, `Ht.lean`) states them as
universal hypotheses of the primitives' theorems, selects the branch with `h` in the `conv`, and
asserts them on the data at run time (`domainCheck` in `prepare`). The theorems are honest
conditionals, but their hypotheses are false as universal statements, so they prove nothing about
any particular input; the design below makes the statement pointwise and lets the engine compute
the domain, so that the run-time check is generated rather than written by hand.

## The relation

`HasRevFDerivAt K f f' x` is today's `HasRevFDeriv K f f'` at one point: `(f' x).1 = f x`,
`HasFDerivAt f (df x) x`, `(f' x).2` the adjoint of `df x`. `HasRevFDerivOn K D f f' := ∀ x ∈ D,
HasRevFDerivAt K f f' x` for `D : Set X`; `HasRevFDeriv K f f' ↔ HasRevFDerivOn K Set.univ f f'`.
Likewise `HasRevFDerivUpdateOn`, `HasFwdFDerivOn`, and the tape relations. No openness of `D` is
needed: the division rule's conclusion at `x` with `g x ≠ 0` is a statement at `x` alone, true by
the continuity of `g`. Alternatively `D` is a predicate `X → Prop`; the set form reads better in
the rules, the predicate form is what the engine emits (below).

## Rules carrying their domain

- `fun x => f x / g x`: premises `HasRevFDerivOn K D₁ f f'`, `HasRevFDerivOn K D₂ g g'`; output
  domain `D₁ ∩ D₂ ∩ {x | g x ≠ 0}`; no side condition. `sqrt`, `log` likewise with `{x | f x ≠ 0}`
  (`sqrt` honestly `{x | 0 < f x}`). The rules whose condition holds everywhere stay as they are
  (`DivConst.lean`; `scalar_ne_zero` through the discharger for `1 + exp (−x)`), so their domain
  is `univ` and the check program carries nothing for them.
- `comp`: `D_g ∩ g ⁻¹' D_f`. `let y := g x; f y x`: `D_g ∩ {x | (g x, x) ∈ D_f}`. `pi`/`ofFn`:
  `⋂ i, D i`. `Prod.mk`, `+`, `*`, …: the intersection of the premises' domains. `simple` rules
  (`getElem`, `dot`, `matMul`, …): `univ`. Folds: the domain of step `i` is a set of the state
  after step `i − 1`, so the loop's domain is itself a fold, `{x | ∀ i, s i ∈ D_step i}` with `s`
  the forward trajectory: a predicate program, not a closed set expression.
- `ite` on a value condition `c x`: premises on `D₁`, `D₂`; output `fun x => if c x then f x else
  g x` with derivative `if c x then f' x else g' x` on `(D₁ ∩ interior {x | c x}) ∪ (D₂ ∩ interior
  {x | ¬ c x})`: the derivative of a branch is the derivative of the `ite` only where the branch
  is locally constant. For `c x = (a x < b x)` with continuous `a b` the interiors are the strict
  sets, so the rule library gives the `<`-conditions their strict complement (`b x < a x`) as the
  else-domain and drops the boundary (ht's `‖aa‖ = 10⁻⁴` exactly). The hypotheses form of ht
  asserts `¬ ‖aa‖ < 10⁻⁴`, the branch taken, boundary included: a point where the theorem is
  vacuous; the domain form would assert `10⁻⁴ < ‖aa‖`.
- Every rule of today is the `D = univ` case; a lemma `HasRevFDerivOn.of_univ` lifts the rules
  that have no condition, so only division, `log`, `sqrt`, `ite`/`dite` on values, and the
  structural rules (`comp`, `let`, `pi`, folds) are restated.

## What `autodiff` exposes

`autodiff foo in x y` generates, besides `foo.revDeriv`, the predicate `foo.domain : (foo's
binders) → Bool` (the engine's domain as an operations-tier program: `d < 0 ∨ 0 < d` for `d ≠ 0`,
since a generic scalar has no decidable `≠`, G8), the theorem `foo.arg_xy.HasRevFDerivOn_uncurried :
HasRevFDerivOn R {p | foo.domain … p} (fun p => foo … p.1 p.2 …) (fun p => foo.revDeriv …)`, and the
`fn` rule with premise `HasRevFDerivOn K D f f'` and output domain `D ∩ {v | foo.domain (f v)}`.
An eval's `jacobian` then has `objective.domain` for free, which `prepare` evaluates on the data:
`Ba.domainCheck` (Rodrigues per observation, depth per observation) and `Ht.domainCheck` are what
it would emit. The hypotheses form is the special case where the user asserts `D = univ` under a
hypothesis, with the check written by hand and the branch selected by `simp [h]` instead of by
the `ite` rule.

## What changes in the engine

The node's relation gets a third output, the domain, synthesized bottom-up like `f'`: leaves and
`simple` rules give `univ`, each rule instance builds its output domain from the premises' (the
rule statement says how, as it says how `f'` is built), `comp` and the restriction to a component
of a projection chain compose it with the inner function, `let` pairs it with the value, the
folds wrap it in the loop. The emitter (`Emit.lean`) treats the domain as another shared term and
normalizes `univ ∩ D = D`, `D ∩ D = D`; the proof side is membership plumbing (`mem_inter`,
`mem_preimage`) over today's proofs. The discharger loses the division/`log`/`sqrt` conditions
(they move into `D`), keeps the instance and numeral tiers. Side conditions on `let`-bound values
(E18) disappear with them: the condition is at the value, nothing to unfold. The `ite` rule on a
value condition is new (`Rules/Ite.lean` has the constant-condition one).

## Cost, and outside the domain

One more term per node, proportional to the number of restricted primitives on the path (ba: two
per observation, ht: two in all); the proofs grow by the membership steps, roughly the size of the
rule's output; the `Bool` program costs at most a primal pass (ba's check is a Rodrigues per
observation, as now). At a point outside the domain the theorem says nothing and the tool fails,
as it does now (`prepare` throws): never the derivative of the branch taken, silently.
