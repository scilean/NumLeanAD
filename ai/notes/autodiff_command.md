# `autodiff foo in x y`: a user function as an AD primitive

Owner's decisions: a command first, an attribute later; no recursion; the programs carry `foo`'s
binders and nothing more; `fn` rules only; the closure form of the reverse derivative; arities one
to four.

## Syntax

`autodiff foo in x y (conv := cs)? (disch := tac)? (assuming := [insts]*)? (rules := rev fwd tape)?
(reducible := true)?`

`foo` is a non-recursive `def` with a binder `[RealModelOps R Rs]`; `x y` are one to four explicit
binders of `foo` whose types are modules over `R` (`R`, `Tensor R I`, products of those), taken in
binder order; every other binder is fixed. More than four is an error (the arity lemmas stop at
`fn_rule_of_uncurried₄`): further arguments are grouped in a pair by hand. `(conv := cs)` replaces the programs' `rewrite_by` sequence
(default `simp -zeta only [foo]; simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp]`;
`-zeta` keeps the `let`s of `foo`'s body for the engine's `let_rule`), `(disch := tac)` adds `tac`
to the engine's default discharger of the side conditions (`Discharge.lean`: the theorems' binders
by assumption, then `Sym.simp` with `@[data_synth_disch]`, then `tac`) in the programs (every
`simp` step of the sequence without a discharger of its own gets `(disch := tac)`, which the
simprocs hand to the engine) and in the theorems (`data_synth (disch := tac)`), `(assuming := …)`
adds binders to the theorems and to the `assuming` block of the programs (where the engine's
discharger finds them by assumption and the `conv` can rewrite with them; the programs must not
depend on them, which `assuming` checks), `(rules := …)` selects `rev`
(`revDeriv`, the two reverse rules) and `fwd` (`fwdDeriv`, the forward rule), both by default, and
`tape` (the tape form below, with `rev`).
`(reducible := true)` keeps the programs reducible: by default each program is made irreducible
(`setIrreducibleAttribute`) right after its rules are registered, so that its own theorems see its
body and the theorems of the primitives that call it compare its calls by their arguments (E13).

## What is generated (`NumLeanAD/Meta/Autodiff.lean`)

For `foo … (x : X) (y : Y) … : W`, with `F := fun x y => foo … x y …`:

1. `foo.revDeriv (foo's binders) : W × (W → X × Y)` :=
   `assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
   revFDeriv R (fun p : X × Y => F p.1 p.2) (x, y) rewrite_by cs`, and
   `foo.fwdDeriv : X × Y → W × W` from `fwdFDeriv`: programs over the operations classes,
   compiled, run at `Float64`. For one argument there is no product; for three and four the domain
   is the right-nested pair `X × (Y × Z)`, `X × (Y × (Z × U))`, the point `(x, (y, z))`, the
   uncurried body `F p.1 p.2.1 p.2.2`.
2. `foo.arg_xy.HasRevFDeriv_uncurried : HasRevFDeriv R (fun p => F p.1 p.2)
   (fun p => foo.revDeriv … p.1 p.2 …)` (and `HasFwdFDeriv_uncurried`) over `foo`'s remaining
   binders plus `[ToReal R] [LawfulROps R] [LawfulTensorRingOps Rs R] [LawfulTensorKernelOps Rs R]` plus the `assuming` extras,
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
   accumulates both; the forward rule returns `foo.fwdDeriv … a b … (da, db)`. Three and four
   arguments add the premises `(h : V → Z) (k : V → U)`, `hh hk` (all `Update` but the first), the
   values `c d`, and peel the cotangent pair by pair (`let' (da, dbc) := dF dw; let' (db, dc) :=
   dbc`; the tangents form the nested tuple `(da, db, dc)`); the names are `arg_xyz`. Proved by the
   arity lemmas of `Autodiff/Lemmas.lean` (`fn_rule_of_uncurried₂ hF hf hg` is `comp_rule` after
   the `Prod.mk` rule, output restated by `rfl`; `₁` is `comp_rule`; `₃`, `₄` take two and three
   `Prod.mk` steps). After `@[data_synth]` the command checks that the rule is stored under the
   head `foo` (kind `fn`), else it fails.

4. For one named argument (E17): `foo.revDerivUpdate (foo's binders) : W × (W → X → X)` :=
   `assuming … in revFDerivUpdate R F x rewrite_by cs'` (`cs'` is `cs` with `revFDeriv_simproc`
   replaced by `revFDerivUpdate_simproc`, also inside a user's `(conv := …)`), its pullback adding
   into the cotangent of `x` in place (the engine's own accumulating relation: a `getElem` writes one
   entry, a loop updates its accumulator), the theorem `foo.arg_x.HasRevFDerivUpdate_uncurried` and
   the `simple` rule `@[data_synth 1100] foo.arg_x.HasRevFDerivUpdate_simple_rule :
   HasRevFDerivUpdate R (fun x => foo … x …) (fun x => let' (w, dF) := foo.revDerivUpdate … x …;
   (w, fun dw dx => dF dw dx))`. The engine applies a `simple` rule of its accumulating relation when
   the argument is its variable (then the root conversion seeds `0`) or a projection chain of it
   (`restrict_fst`/`restrict_snd`, the rule at the component), and skips it elsewhere, where the `fn`
   rule of 3 applies through `comp`. Several named arguments have the `fn` rules only.

5. With `(subsets := true)` (E37), all of the above again for every proper subset of the named arguments,
   the programs under `foo.arg_b.*`. The engine picks the program of the arguments that depend on its
   variable at a call; a nested primitive needs the option itself.

The lawful tier is in its component form in the theorems because the rule compiler reads a bare
`[LawfulROps R]` inside `rclikeOfOps R …` but not a bundled `[LawfulRealModelOps R]`, which occurs
only under a projection (the pattern then has a free variable; gaps note E5). The use site's
`[LawfulRealModelOps R]` instantiates the components by projection. `RealModelOps R Rs` itself is a
bare argument of `foo`, so the bundle is no obstacle here.

## The assumption invariant

The programs depend on `[RealModelOps R Rs]` and `foo`'s other binders only (`assuming` fails
otherwise, naming the survivor); every lawful instance, every `(assuming := …)` binder and every
side condition lives in the theorems. The `(assuming := …)` binders are in scope while the programs
are synthesized (a hypothesis `(h : ∀ v : R^[3], v[2] ≠ 0)` discharges a division's side condition
there as it does in the theorems; `(disch := … exact Scalar.ne_zero_of_pos (h _) …)` derives the
conditions a positivity hypothesis implies, `Rules/Domain.lean`), and `simp -zeta only [foo, h,
ite_true]` in the `conv` selects a value branch under `h`: the hypotheses form of a derivative
restricted to a domain (gaps note E14, `ai/notes/domain_restricted_ad.md`;
`Benchmarks/NumLeanADGradBench/Ba.lean`, `Ht.lean`). A failure names its step: the program (synthesis or
normalization survivor), a side condition left as `sorry` (its statement), the uncurried theorem
(the program and the engine's output differ), the rule's compilation.

## Checked

`Tests/NumLeanADNumLeanTests/AutodiffTest.lean` (`scale a x = a • x`, `normSq x = x.dot x` (with its
accumulating program and `simple` rule, applied at `w` in `normSq (scale (normSq w) w)`),
`axpy3 a x y = a • x + y`, `lin4 a b x y = a • x + b • y`: programs and rules pinned,
`(scale (w.dot w) w).dot w` and the three- and four-argument analogues differentiate through the
rules with nothing unfolded, the extracted gradients at `Float64` against the exact gradients and
finite differences, the rejections (five arguments among them), the options),
`Benchmarks/NumLeanADGradBench/Ode.lean` (`autodiff odeFun in x y`, `autodiff rk4Step in x y`; `gradient` is
one `rk4Step.revDeriv` call per fold step, pinned, checked against the references) and
`Benchmarks/NumLeanADGradBench/Gmm.lean` (`autodiff logWishartPrior in sumQs qdiag l`, three arguments, the
reference check green).

## Planned, and limits met

`@[autodiff in x y]` on the `def` itself, once the customization points settle. The tape form
(`(rules := tape)`, implies `rev`): `foo.Tape`, the product of the live values of `foo.revDeriv`'s
pullback (what its closure captures, the named arguments among them when read) over the binders the
type needs, `@[reducible]`; `foo.revDerivPrimal (foo's binders) : W × foo.Tape …`, the primal
telescope returning the tuple; `foo.revDerivPullback (the other binders) (t : foo.Tape …) (dw : W) :
X × Y`, the pullback's body over the projections of `t`, shared by every call site; and
`foo.arg_xy.HasRevFDerivTape_uncurried : HasRevFDerivTape R Fu foo.Tape (fun p => foo.revDerivPrimal
… p.1 p.2 …) (foo.revDerivPullback …)`, proved from the closure theorem by `rfl` before the closure
program is sealed (`Context.generateTape`, `ai/notes/tape_reverse_mode.md`). It is a theorem, not a
rule: the engine's relations have one output, and the closure rules stay the ones the engine
applies; a fold or a nested primitive inside `foo` contributes its closure-form pullback as one slot.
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
the uncurried theorem's `rfl`, which unfolds the program's own `let` telescope). Four named
arguments at most (the arity lemmas, `maxArity`): `gmm`'s `sumPoints` still takes the pairs
`(alpha + sumQs, mu)`, `(qdiag, l)`, the shape it passes down to `pointTerm`, `compTerm` and
`qTimesX`.
