# `autodiff foo in x y`: a user function as an AD primitive

Owner's decisions: a command first, an attribute later; no recursion; the programs carry `foo`'s
binders and nothing more; `fn` rules only; the closure form of the reverse derivative; arities one
and two.

## Syntax

`autodiff foo in x y (conv := cs)? (disch := tac)? (assuming := [insts]*)? (rules := rev fwd)?
(reducible := true)?`

`foo` is a non-recursive `def` with a binder `[RealModelOps R Rs]`; `x y` are explicit binders of
`foo` whose types are modules over `R` (`R`, `Tensor R I`, products of those), taken in binder
order; every other binder is fixed. `(conv := cs)` replaces the programs' `rewrite_by` sequence
(default `simp -zeta only [foo]; simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp]`;
`-zeta` keeps the `let`s of `foo`'s body for the engine's `let_rule`), `(disch := tac)` adds `tac`
to the engine's default discharger of the side conditions (`Discharge.lean`: the theorems' binders
by assumption, then `Sym.simp` with `@[data_synth_disch]`, then `tac`) in the programs (every
`simp` step of the sequence without a discharger of its own gets `(disch := tac)`, which the
simprocs hand to the engine) and in the theorems (`data_synth (disch := tac)`), `(assuming := …)`
adds binders to the theorems only, `(rules := …)` selects `rev`
(`revDeriv`, the two reverse rules) and `fwd` (`fwdDeriv`, the forward rule); both by default.
`(reducible := true)` keeps the programs reducible: by default each program is made irreducible
(`setIrreducibleAttribute`) right after its rules are registered, so that its own theorems see its
body and the theorems of the primitives that call it compare its calls by their arguments (E13).

## What is generated (`NumLeanAD/NumLean/Autodiff.lean`)

For `foo … (x : X) (y : Y) … : W`, with `F := fun x y => foo … x y …`:

1. `foo.revDeriv (foo's binders) : W × (W → X × Y)` :=
   `assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
   revFDeriv R (fun p : X × Y => F p.1 p.2) (x, y) rewrite_by cs`, and
   `foo.fwdDeriv : X × Y → W × W` from `fwdFDeriv`: programs over the operations classes,
   compiled, run at `Float64`. For one argument there is no product.
2. `foo.arg_xy.HasRevFDeriv_uncurried : HasRevFDeriv R (fun p => F p.1 p.2)
   (fun p => foo.revDeriv … p.1 p.2 …)` (and `HasFwdFDeriv_uncurried`) over `foo`'s remaining
   binders plus `[ToReal R] [LawfulROps R] [LawfulTensorRingOps Rs R]` plus the `assuming` extras,
   with `letI := rclikeOfOps R`. Proof: `cs` on the goal step by step under `try` (it unfolds `foo`
   as it did in the program), then `hasRevFDeriv_from_hasRevFDeriv (by data_synth (disch := tac))
   (by funext p; simp -zeta only [foo.revDeriv, ops_simp]; try rfl)`: the engine, and the program
   against the engine's output (`ops_simp` the propositional rewrites, `rfl` the instance
   normalization of `assuming`).
3. `@[data_synth] foo.arg_xy.HasRevFDeriv_rule`, `HasRevFDerivUpdate_rule`, `HasFwdFDeriv_rule`:
   `fn` rules, `∀ {V : Type} [NormedAddCommGroup V] [NormedSpace R V] [AdjointSpace R V]
   (f : V → X) (g : V → Y) {f' g'} (hf : HasRevFDeriv R f f') (hg : HasRevFDerivUpdate R g g'),
   HasRevFDeriv R (fun v => foo … (f v) (g v) …) (fun v => let' (a, df) := f' v;
   let' (b, dg) := g' v; let' (w, dF) := foo.revDeriv … a b …; (w, fun dw =>
   let' (da, db) := dF dw; let dv := df da; let dv := dg db dv; dv))`: the `Prod.mk.arg_a0a1`
   convention (the last premise an `Update`, no sum of vectors); the `Update` form takes `dv` and
   accumulates both; the forward rule returns `foo.fwdDeriv … a b … (da, db)`. Proved by the arity
   lemmas of `Autodiff/Lemmas.lean` (`fn_rule_of_uncurried₂ hF hf hg` is `comp_rule` after the
   `Prod.mk` rule, output restated by `rfl`; `₁` is `comp_rule`). After `@[data_synth]` the
   command checks that the rule is stored under the head `foo` (kind `fn`), else it fails.

The lawful tier is in its component form in the theorems because the rule compiler reads a bare
`[LawfulROps R]` inside `rclikeOfOps R …` but not a bundled `[LawfulRealModelOps R]`, which occurs
only under a projection (the pattern then has a free variable; gaps note E5). The use site's
`[LawfulRealModelOps R]` instantiates the components by projection. `RealModelOps R Rs` itself is a
bare argument of `foo`, so the bundle is no obstacle here.

## The assumption invariant

The programs depend on `[RealModelOps R Rs]` and `foo`'s other binders only (`assuming` fails
otherwise, naming the survivor); every lawful instance, every `(assuming := …)` binder and every
side condition lives in the theorems. A failure names its step: the program (synthesis or
normalization survivor), a side condition left as `sorry` (its statement), the uncurried theorem
(the program and the engine's output differ), the rule's compilation.

## Checked

`NumLeanADNumLeanTests/AutodiffTest.lean` (`scale a x = a • x`, `normSq x = x.dot x`: programs and
rules pinned, `(scale (w.dot w) w).dot w` differentiates through the rules with nothing unfolded,
the extracted gradient at `Float64` against `4 ⟪w, w⟫ w` and finite differences, the rejections,
the options) and `NumLeanADGradBench/Ode.lean` (`autodiff odeFun in x y`, `autodiff rk4Step in x y`;
`gradient` is one `rk4Step.revDeriv` call per fold step, pinned, checked against the references).

## Planned, and limits met

`@[autodiff in x y]` on the `def` itself, once the customization points settle. The tape form:
`foo.Tape`, `foo.revDerivPrimal : … → W × foo.Tape`, `foo.revDerivPullback : foo.Tape → W → X × Y`,
with the rules calling them (the names are free). A third named argument when the engine takes
three function slots (E2): the arity lemmas take `(f v, (g v, h v))` with two `Prod.mk` steps.
Limits met and fixed (gaps note): E9 (a side condition under the engine's binders reached no
discharger: `h * k / 2`), E10 (a `let` telescope whose body is an `ofFn`), E11 (the proof argument
of `getElem` after `simp`); the programs' `revFDeriv_simproc` runs the same default discharger as
the theorems' `data_synth` (`Discharge.lean`), with `simp`'s own discharger as its last stage, so
`(disch := tac)` must reach the programs' `simp` steps too: a divisor that depends on the variable
(`ratio`'s `exp x + 1`, `sigmoid`'s `1 + exp (-x)`) fails the division rule in the program
otherwise, and the program is not synthesized.
E13: the theorems' `rfl`/`exact` unfolded the nested primitives' programs, doubling their time per
level of nesting; the command now makes each program irreducible once its rules are registered
(`(reducible := true)` opts out), which is what the GradBench evals did by hand. The same cause
keeps the ode primal in its tensor form (four entrywise RK4 stages exceed the heartbeat budget of
the uncurried theorem's `rfl`, which unfolds the program's own `let` telescope). Two named
arguments only: the evals group more differentiated arguments in pairs (`gmm`'s
`(alpha + sumQs, mu)`, `(qdiag, l)`).
