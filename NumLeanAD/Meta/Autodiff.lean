module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.Rules.NumLean.Positivity
public import NumLeanAD.Data.Nat.RecOn
public import NumLeanAD.AD.Tape.Basic
public import NumLeanAD.AD.HasVecFwdFDeriv
public import NumLeanAD.Meta.Tactic.DataSynth.Simproc
public import NumLeanAD.Meta.Tactic.Assuming
public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
public meta import NumLeanAD.Meta.Tactic.DataSynth.Elab
public meta import NumLeanAD.Meta.Tactic.DataSynth.HoistProj
public meta import NumLeanAD.Rules.NumLean.SimpAttr
meta import Batteries.Linter.UnreachableTactic
meta import Mathlib.Tactic.Linter.UnusedTactic

/-!
# `autodiff foo in x y`: a user function as an AD primitive

```
@[autodiff a x]
def scale {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (a : R) (x : R^[n]) : R^[n] := a • x
```

or the command `autodiff scale in a x` after the definition,

generates, for `foo … (x : X) (y : Y) … : W` with the named arguments `x y` (one to four explicit
binders of `foo` whose types are modules over the scalar: `R`, tensors over `R`, products of those;
every other binder is fixed; three and four arguments take the right-nested pairs `X × (Y × Z)`,
`X × (Y × (Z × U))` wherever `X × Y` is written below):

1. **the programs**, with exactly `foo`'s binders: `foo.revDeriv : W × (W → X × Y)`, the value and
   the pullback of `fun p : X × Y => foo … p.1 p.2 …` at `(x, y)`, and `foo.fwdDeriv :
   X × Y → W × W`, its forward derivative at `(x, y)`; both are `assuming [ToReal R]
   [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in revFDeriv R … rewrite_by simp -zeta
   only [foo]; simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp]`
   (`Tactic/Assuming.lean`), so they are programs over the operations classes only and run at
   `Float64`. The assumptions are not a block's own: everything of one primitive (programs,
   statements, proofs) is elaborated in one context, the theorems' binders and one let-bound local
   instance `inst := rclikeOfOps R`, inlined in whatever is elaborated under it
   (`Assuming.elabInContext`, `inlineScalarInsts`). An instance of the domain is then synthesized
   once for all of them (the cache is by local instances; under a `letI` per statement every
   statement solved it again, 20 to 300 ms each), and the goal the simproc hands the engine for
   the program is the goal of `data_synth` in the theorem, which takes the derivation from the
   table (`DataSynth.withMemo`): one synthesis and one kernel check for the pair;
2. **the uncurried theorems** `foo.arg_xy.HasRevFDeriv_uncurried : HasRevFDeriv R (fun p => foo …
   p.1 p.2 …) (fun p => foo.revDeriv … p.1 p.2 …)` (likewise `HasFwdFDeriv_uncurried`), at the
   lawful tier: `foo`'s remaining binders, `[ToReal R] [LawfulRealModelOps R]`, `letI :=
   rclikeOfOps R`; proved by `data_synth` (the engine) and the equality of the program with the
   engine's output;
3. **the rules** `@[data_synth] foo.arg_xy.HasRevFDeriv_rule`, `HasRevFDerivUpdate_rule`,
   `HasFwdFDeriv_rule`, in the compositional (`fn`) form with one premise per named argument,
   `HasRevFDeriv R (fun v => foo … (f v) (g v) …) (fun v => let' (a, df) := f' v; let' (b, dg) :=
   g' v; let' (w, dfoo) := foo.revDeriv … a b …; (w, fun dw => let' (da, db) := dfoo dw; dg db
   (df da)))` (the `Update` form accumulates into `dv`), derived from the uncurried theorem by the
   arity lemmas of `Autodiff/Lemmas.lean`. A program that calls `foo` then differentiates through
   the rule, with `foo.revDeriv` in its output and no inlined body.
4. **the accumulating form** for one named argument (E17; with `(rules := tape)` also in tape form,
   `foo.UpdateTape`, `foo.revDerivUpdatePrimal`, `foo.revDerivUpdatePullback` and a local `simple` rule): the program `foo.revDerivUpdate :
   W × (W → X → X)` from `revFDerivUpdate` (its pullback accumulates into the cotangent of `x` in
   place: a `getElem` writes one entry, a loop updates its accumulator), the theorem
   `foo.arg_x.HasRevFDerivUpdate_uncurried` and the `simple` rule
   `foo.arg_x.HasRevFDerivUpdate_simple_rule : HasRevFDerivUpdate R (fun x => foo … x …)
   (fun x => foo.revDerivUpdate … x …)`, registered at priority 1100: the engine applies a `simple`
   rule of its accumulating relation when the argument is its variable or a projection chain of it
   (`restrict.Prod.fst`/`restrict.Prod.snd`, at the component), so `sqDist points C i j` inside a loop over the
   points updates the centroids' cotangent in place instead of building a zero `R^[k+1, d]`, writing
   into it and adding it; elsewhere the `fn` rule of 3 applies. Several named arguments keep the
   `fn` rules (the accumulator of several projection chains is not routed yet).

5. **the tape form** with `(rules := tape)` (`ai/notes/tape_reverse_mode.md`; implies `rev`, the
   closure form stays the default): `foo.Tape`, the product of the live values of `foo.revDeriv`'s
   pullback (what its closure captures beside its inputs), `foo.revDerivPrimal : W × foo.Tape` (the primal telescope
   returning the tuple) and `foo.revDerivPullback : … → foo.Tape → W → X` (the pullback's body over the
   tuple's projections and the named arguments, an input being no slot of the tape, one function shared by
   every call site), with `foo.arg_x.HasRevFDeriv_tape_uncurried` from the closure theorem by `rfl`
   (`Context.generateTape`), and `foo.arg_x.HasRevFDerivUpdate_tape_rule` at priority 1200, the
   `fn` rule over the two programs, local to the file, whose closure captures data only, so that a
   loop calling `foo` can store it (the fold's stack rule, `TapeStack`). A fold inside `foo` is one slot of the tape: in
   closure form unless the file opts in to the stack rule.

The invariant: the programs carry `foo`'s binders and nothing more; every extra assumption goes to
the theorems. Customization: `(conv := cs)` replaces the `rewrite_by` sequence of the programs
(e.g. to unfold helpers of `foo`; it is also applied, step by step under `try`, to the goal of the
uncurried theorems), `(disch := tac)` adds `tac` to the engine's default discharger of the side
conditions, in the programs (every `simp` step of the `rewrite_by` sequence without a discharger
of its own gets `(disch := tac)`, which the simprocs run as the last stage of theirs) and in the
uncurried theorems (`data_synth (disch := tac)`; the default proves the `2 ≠ 0` of a division by a
numeral and finds the theorems' binders), `(assuming := [insts])` adds binders
to the theorems and to the `assuming` block of the programs (the side conditions the engine
discharges by instance synthesis, or facts its discharger finds by assumption: a side condition
that holds only on the data, `∀ v : R^[3], v[2] ≠ 0`, stated as a hypothesis the caller asserts
on its data; the programs must not depend on them, which `assuming` checks), `(rules := rev fwd)` selects the
relations (`rev`: the reverse programs and rules; `fwd`: the forward ones; both by default),
`scalar_ne_zero` is always among the dischargers, `(reducible := true)` keeps the programs reducible, `(unsafe := true)` closes a side condition that
no discharger proves with `sorry` (`data_synth.sorrySides`; Lean reports the `sorry`). By default each program is made irreducible
once its own theorems are proved (its uncurried theorem's `rfl` sees the body; the rules compare
its calls by their arguments): the proofs of the rules of a primitive that calls `foo` otherwise
unfold `foo.revDeriv`, whose body holds the programs of the primitives it calls, and their time
doubled with every level of nesting (E13, `ai/notes/numlean_gaps.md`).
A `foo` defined by structural recursion on a natural number (the two equations `0` and `n + 1`)
gets `foo.revDeriv.base`, `foo.revDeriv.step` and `foo.revDeriv` over `natRecOn`, proved by
induction (`Context.addRecursive`). Rejected: other recursion, a named argument that is not an
explicit binder or not a module over the scalar, a binder or the result type that depends on a
named argument. On failure the error
names the step: the program (synthesis or a normalization survivor, `assuming`'s message), a side
condition left as `sorry` (named), the uncurried theorem (the program and the engine's output
differ), or the rule's compilation (kind `other`: the engine would never select it).
-/

public meta section

namespace NumLeanAD.Autodiff

open Lean Meta Elab Command Term

initialize registerTraceClass `NumLeanAD.autodiff

/-- `(conv := cs)`: how `autodiff` turns `revFDeriv R foo` into a program.

The derivative programs (`foo.revDeriv`, `foo.fwdDeriv`, …) are obtained by rewriting the
abstract derivative, e.g. `revFDeriv R (fun x => foo x)`, with a `conv` sequence. The default is

```
simp -zeta only [foo, for_all_simp, ad_inline]   -- unfold `foo` and its `@[ad_inline]` helpers
simp -zeta only [revFDeriv_simproc, fwdFDeriv_simproc, ops_simp]   -- differentiate, tidy up
```

Give your own sequence when the default does not unfold enough, for instance to unfold a helper
that is not `@[ad_inline]`, to rewrite with a hypothesis from `(assuming := …)`, or to unfold the
program of another primitive that `foo` calls (`simp only [foo, bar.revDeriv]` where `bar` was
declared with `(reducible := true)`). The same steps are tried, each under `try`, on the goal of
the theorem that proves the program correct. -/
syntax autodiffConv := atomic(" (" &"conv" " := ") Lean.Parser.Tactic.Conv.convSeq ")"

/-- `(disch := tac)`: a tactic for the side conditions of the derivative rules.

Some rules hold only under a hypothesis: the rule of `a / b` needs `∀ x, b x ≠ 0`, the rule of
`sqrt` and `log` need their argument nonzero. The engine first tries the hypotheses in context,
numeral facts (`2 ≠ 0`) and `scalar_ne_zero` (positivity through `toReal`); `tac` is tried after
them. Typical use together with `(assuming := …)`, which supplies the hypothesis:

```
@[autodiff rot
  (assuming := (h : ∀ rot : R^[3], 0 < rot.dot rot))
  (disch := intros; exact Scalar.sqrt_ne_zero_of_pos (h _))]
def invNorm (rot : R^[3]) : R := 1 / ROps.sqrt (rot.dot rot)
```

A side condition that no discharger proves makes the rule fail, and `autodiff` reports which
condition was left. -/
syntax autodiffDisch := atomic(" (" &"disch" " := ") Lean.Parser.Tactic.tacticSeq ")"

-- the tactic runs inside the engine's discharger, whose info trees are not kept: the tactic
-- linters skip it, as they skip `simp`'s `(disch := tac)` (`Lean.Parser.Tactic.discharger`)
initialize
  Batteries.Linter.UnreachableTactic.addIgnoreTacticKind ``autodiffDisch
  Mathlib.Linter.UnusedTactic.addIgnoreTacticKind ``autodiffDisch

/-- `(assuming := (h : P) …)`: hypotheses under which the derivative is correct.

The binders (hypotheses or instances, written as in a `def`) are added to the correctness theorems
and to the generated rules, never to the programs: `foo.revDeriv` must not depend on them, which
is checked. Use it for facts the side conditions need and that hold on the data you differentiate
at, e.g. `(assuming := (h : ∀ r : R, 0 < r))` so that `(disch := …)` can prove `r ≠ 0`. A caller
whose own rule uses `foo` then has to provide the same hypothesis. -/
syntax autodiffAssuming := atomic(" (" &"assuming" " := ") (ppSpace bracketedBinder)* ")"

/-- `(rules := rev fwd tape)`: which derivatives to generate.

* `rev`: reverse mode, `foo.revDeriv` (value and pullback) with its rules;
* `fwd`: forward mode, `foo.fwdDeriv` (value and tangent) with its rules;
* `tape`: also the tape form of reverse mode (`foo.Tape`, `foo.revDerivPrimal`,
  `foo.revDerivPullback`), where the pullback reads its inputs from an explicit tape instead of a
  closure, so that a loop calling `foo` can store the tapes; implies `rev`.

The default is `rev fwd`. Ask for one mode only when the other is not needed or does not go
through (a primitive used only inside a gradient is `(rules := rev)`). -/
syntax autodiffRules := atomic(" (" &"rules" " := ") ident+ ")"

/-- `(reducible := true)`: keep the generated programs unfoldable.

By default `foo.revDeriv` and `foo.fwdDeriv` are made irreducible once they are proved correct:
a program that calls `foo` then refers to `foo.revDeriv` by name, and its proofs do not unfold the
whole call tree (which made nested primitives exponentially slow). With `(reducible := true)` they
stay ordinary definitions, so that another primitive can unfold them with its `(conv := …)`, e.g. a
force computed as the gradient of a potential, `simp only [force, potential.revDeriv]`. -/
syntax autodiffReducible := atomic(" (" &"reducible" " := ") ident ")"

/-- `(unsafe := true)`: accept side conditions that nothing proves, with `sorry`.

For exploration only: a side condition (such as `∀ x, x ≠ 0` of a division) that no discharger
proves is closed with `sorry` instead of failing, so the programs are still generated. The
theorems then use `sorry` and Lean warns about it. -/
syntax autodiffUnsafe := atomic(" (" "unsafe" " := ") ident ")"

/-- `(subsets := true)`: also generate the derivatives in every proper subset of the named arguments.

`autodiff foo in a b` always gives a correct derivative at `foo c x` with `c` constant, but through
the rule in both arguments, so the pullback builds the cotangent of `c` too. With this option
`foo` is also differentiated in `a` alone and in `b` alone, each synthesized with the other argument
fixed, and the engine picks the program of the arguments that depend on its variable at each call:
nothing is computed for a constant argument, in a nested call or a loop of `foo`'s body too. The
programs are named `foo.arg_b.revDeriv`, … A choice per primitive, since it is `2ⁿ − 2` more
syntheses and compilations for `n` named arguments. Not for recursive functions. -/
syntax autodiffSubsets := atomic(" (" &"subsets" " := ") ident ")"

/-- An option of `autodiff` and `@[autodiff]`; options may be given in any order. -/
syntax autodiffOpt := autodiffConv <|> autodiffDisch <|> autodiffAssuming <|> autodiffRules <|>
  autodiffReducible <|> autodiffUnsafe <|> autodiffSubsets

/-- `autodiff foo in x y`: make the function `foo` a differentiable primitive in the arguments `x y`.

The same as the attribute `@[autodiff x y]` on `foo`'s definition, for a function defined
elsewhere. See `@[autodiff]` for what is generated and for the options. -/
syntax (name := autodiffCmd) "autodiff " ident " in " ident+ (autodiffOpt)* : command

/-- The request, parsed. -/
structure Request where
  /-- The function. -/
  foo : Name
  /-- The named arguments. -/
  named : Array Name
  /-- `(conv := cs)`. -/
  conv? : Option (TSyntax ``Lean.Parser.Tactic.Conv.convSeq)
  /-- `(disch := tac)`. -/
  disch? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)
  /-- `(assuming := bs)`. -/
  extra : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- `rev` among `(rules := …)`. -/
  rev : Bool
  /-- `fwd` among `(rules := …)`. -/
  fwd : Bool
  /-- `tape` among `(rules := …)`: the tape form of the reverse derivative (implies `rev`). -/
  tape : Bool
  /-- `vfwd` among `(rules := …)`: vectorized forward mode, `foo.vecFwdDeriv` (the value and a
  batch of tangents indexed by a type `M`) with its rule. -/
  vfwd : Bool := false
  /-- `svfwd`: vectorized forward mode over a sparse batch (`SparseDir n`, `SparseRep n Y`),
  `foo.sparseVecFwdDeriv`, its program read off the relation (`data_synth%`). -/
  svfwd : Bool := false
  /-- `(reducible := true)`: the programs are not made irreducible. -/
  reducible : Bool
  /-- `(subsets := true)`: also the derivatives in the proper subsets of `named`. -/
  subsets : Bool := false
  /-- This run is for a proper subset of the named arguments: its programs are `foo.arg_b.*`. -/
  isSubset : Bool := false

/-- `n` without its private prefix, for the messages (the generated names are not constants yet
when a step fails). -/
def shortName (n : Name) : Name := (privateToUserName? n).getD n

/-- `k`, with a failure reported as the failure of the step `what`. -/
def step (what : MessageData) (k : TermElabM α) : TermElabM α := do
  try k catch
    | .error ref msg => throw (.error ref m!"autodiff: {what} failed:{indentD msg}")
    | e => throw e

/-- The type of the first `sorry` in `e`, if any. -/
def findSorry? (e : Expr) : Option Expr :=
  (e.find? fun s => s.isAppOfArity ``sorryAx 2).map (·.getArg! 0)

/-- Is `T` a module over the scalar `R` for the purposes of `autodiff`: `R`, a tensor or a small
tensor over `R`, or a product of those? -/
partial def isModuleType (R T : Expr) : MetaM Bool := do
  if T == R then return true
  let T ← whnfR T
  if T.isAppOfArity ``Prod 2 then
    return (← isModuleType R (T.getArg! 0)) && (← isModuleType R (T.getArg! 1))
  if T.isAppOf ``NumLean.Tensor then
    return T.getAppArgs[0]? == some R
  -- a small tensor over `R` (`Rules/NumLean/SmallTensor`)
  if T.isAppOf ``NumLean.SmallTensor then
    return T.getAppArgs[0]? == some R
  return false

/-- `e` with the let-bound scalar instances of the context (`inst := rclikeOfOps R`,
`elabAutodiffOne`) replaced by their values, as a `letI := rclikeOfOps R` around `e` leaves it: the
engine matches a rule's instance arguments structurally, and the class found through a local
variable is another term. -/
def inlineScalarInsts (e : Expr) : MetaM Expr := do
  unless e.hasFVar do return e
  let mut e := e
  for d in ← getLCtx do
    if let some v := d.value? then
      if v.isAppOf ``NumLeanAD.rclikeOfOps then e := e.replaceFVar d.toExpr v
  return e

/-- Elaborates `t` as a type in the current context, every metavariable resolved. -/
def elabClosedType (t : Term) : TermElabM Expr := do
  let e ← withoutErrToSorry (elabType t)
  synthesizeSyntheticMVarsNoPostponing
  let e ← inlineScalarInsts (← instantiateMVars e)
  if e.hasMVar then throwError "the statement has unresolved metavariables{indentExpr e}"
  return e

/-- Elaborates `t` against `type`, every metavariable resolved, and fails on a `sorry` unless
`(unsafe := true)` asked for it (`data_synth.sorrySides`), when Lean reports it. -/
def elabClosedTerm (t : Term) (type? : Option Expr) : TermElabM Expr := do
  let e ← withoutErrToSorry (elabTermEnsuringType t type?)
  synthesizeSyntheticMVarsNoPostponing
  let e ← inlineScalarInsts (← instantiateMVars e)
  if e.hasMVar then throwError "the term has unresolved metavariables{indentExpr e}"
  if !(← getOptions).getBool `data_synth.sorrySides then if let some side := findSorry? e then
    throwError "a side condition was left undischarged (`sorry`):{indentExpr side}\n\
      add the assumption that proves it with `(assuming := [...])`"
  return e

/-- Adds the theorem `name : ∀ xs, stmt` with the proof `proof`, both elaborated here. -/
def addTheorem (name : Name) (xs : Array Expr) (stmt proof : Term) (doc : String) :
    TermElabM Unit := do
  let type ← step m!"the statement of {shortName name}" (elabClosedType stmt)
  let value ← step m!"the proof of {shortName name}" (elabClosedTerm proof type)
  -- the binders' types may carry assigned metavariables (`exprToSyntax`): instantiate again
  let type ← instantiateMVars (← mkForallFVars xs type)
  let value ← instantiateMVars (← mkLambdaFVars xs value)
  if type.hasMVar || value.hasMVar then
    throwError "autodiff: {shortName name} has metavariables{indentExpr type}\n:=\
      {indentExpr value}"
  for e in [type, value] do
    if let some x := e.find? (·.isFVar) then
      throwError "autodiff: {shortName name} mentions the local variable {x} : {← inferType x}, \
        which is not among its binders"
  let levelParams := (collectLevelParams {} type).params.toList
  trace[NumLeanAD.autodiff] "{name} :{indentExpr type}\n:={indentExpr value}"
  addDecl (.thmDecl { name, levelParams, type, value })
  addDocStringCore name doc

/-- Adds and compiles the definition `name := fun xs => value`. With `inline` (every program, not
`foo.Tape`) it is `@[inline]` for the compiler: a caller is compiled with the program's body in
place, so a value it does not use is not computed and the pullback closure it applies at once is
not allocated (`ai/notes/performance.md`, E32). Irreducibility for the elaborator is apart
(`sealProgram`). -/
def addDefinition (name : Name) (xs : Array Expr) (value : Expr) (doc : String)
    (expose := false) (inline := true) : TermElabM Unit := do
  let value ← instantiateMVars (← mkLambdaFVars xs value)
  -- the projections of a tuple first, so that an update of a component does not copy it (F3)
  let value ← if inline then NumLeanAD.HoistProj.hoistProjections value else pure value
  let type ← instantiateMVars (← inferType value)
  if type.hasMVar || value.hasMVar then
    throwError "autodiff: {shortName name} has metavariables{indentExpr type}\n:=\
      {indentExpr value}"
  let levelParams := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let defn ← mkDefinitionValInferringUnsafe name levelParams type value (.regular 0)
  let defn := { defn with hints := .regular (getMaxHeight (← getEnv) value + 1) }
  -- (a type's body must be visible to the modules that compile with it: `foo.Tape`)
  if expose then withExporting (addDecl (.defnDecl defn)) else addDecl (.defnDecl defn)
  enableRealizationsForConst name
  if inline then
    match Compiler.setInlineAttribute (← getEnv) name .inline with
    | .ok env => setEnv env
    | .error e => throwError "autodiff: @[inline] on {shortName name}: {e}"
  step m!"the compilation of {shortName name}" (compileDecl (.defnDecl defn))
  addDocStringCore name doc

/-- Makes the program `name` irreducible once its theorems are proved, unless
`(reducible := true)`: the rules of a primitive that calls it then compare its calls by their
arguments instead of unfolding it (E13). -/
def sealProgram (req : Request) (name : Name) : TermElabM Unit := do
  unless req.reducible do setIrreducibleAttribute name

/-- Registers `thm` as a `@[data_synth]` rule of `rel` at the priority `prio` and checks that it
compiled to a selectable kind (`fn`, `simple`) under the head `head`. -/
def addRule (thm rel head : Name) (prio : Nat := 1000) (kind : AttributeKind := .global) :
    TermElabM Unit := do
  DataSynth.addRule thm prio kind
  let rules ← DataSynth.getRules rel head
  unless rules.any (·.thmName == thm) do
    throwError "autodiff: the rule {.ofConstName thm} compiled to kind `other` (not selectable \
      by the engine): a variable of the statement is not determined by a match of the body\n\
      {(← getConstInfo thm).type}"

/-- The identifiers of the generated statements (hygiene-free, so that `#print` shows them); the
arrays are indexed by the named argument's position (`f g h k` for up to four). -/
structure Idents where
  v := mkIdent `v
  dv := mkIdent `dv
  p := mkIdent `p
  V := mkIdent `V
  w := mkIdent `w
  dw := mkIdent `dw
  dF := mkIdent `dF
  /-- The argument functions `f g h k`. -/
  fs : Array Ident := #[`f, `g, `h, `k].map mkIdent
  /-- Their derivatives `f' g' h' k'`. -/
  fs' : Array Ident := #[`f', `g', `h', `k'].map mkIdent
  /-- The premises `hf hg hh hk`. -/
  hfs : Array Ident := #[`hf, `hg, `hh, `hk].map mkIdent
  /-- The argument values `a b c d`. -/
  as : Array Ident := #[`a, `b, `c, `d].map mkIdent
  /-- Their cotangents and tangents `da db dc dd`. -/
  das : Array Ident := #[`da, `db, `dc, `dd].map mkIdent
  /-- Their pullbacks `df dg dh dk`. -/
  dfs : Array Ident := #[`df, `dg, `dh, `dk].map mkIdent

/-- The largest arity (`Autodiff/Lemmas.lean` has the lemmas `fn_rule_of_uncurried₁` to `₄`). -/
def maxArity : Nat := 4

/-- The subscripts of the arity lemmas. -/
def subscripts : Array String := #["₁", "₂", "₃", "₄"]

/-- The right-nested product `X₁ × (X₂ × (… × Xₙ))` of `ts` (`X₁` alone for one). -/
def nestedProd (ts : Array Term) : TermElabM Term := do
  let some last := ts.back? | throwError "autodiff: no named argument"
  ts.pop.foldrM (fun X acc => `($X × $acc)) last

/-- The right-nested tuple `(t₁, (t₂, (…, tₙ)))` of `ts` (`t₁` alone for one). -/
def nestedTuple (ts : Array Term) : TermElabM Term := do
  let some last := ts.back? | throwError "autodiff: no named argument"
  ts.pop.foldrM (fun x acc => `(($x, $acc))) last

/-- The components `p.1, p.2.1, …, p.2.….2` of `p : X₁ × (X₂ × (… × Xₙ))` (`p` alone for one). -/
def nestedProjs (p : Term) (n : Nat) : TermElabM (Array Term) := do
  let mut projs := #[]
  let mut rest := p
  for i in [0:n] do
    if i + 1 == n then projs := projs.push rest
    else
      projs := projs.push (← `($rest.1))
      rest ← `($rest.2)
  return projs

/-- What the generation needs of `foo`, inside the telescope of its binders. -/
structure Context where
  req : Request
  /-- `foo`'s binders, in order. -/
  xs : Array Expr
  /-- The named arguments, in binder order. -/
  named : Array Expr
  /-- The remaining binders of `foo`, in order. -/
  others : Array Expr
  /-- The scalar. -/
  R : Term
  /-- The types of the named arguments. -/
  types : Array Term
  /-- `fun x y => foo … x y …` over the named arguments. -/
  F : Term
  /-- `fun p : X × (Y × Z) => foo … p.1 p.2.1 p.2.2 …` (`fun p : X => …` for one argument). -/
  Fu : Term
  /-- `(x, (y, z))`, the point. -/
  pt : Term
  /-- `arg_xy`. -/
  argSuffix : Name
  /-- `foo`'s universe levels. -/
  lvls : List Level
  /-- `foo`'s result type. -/
  W : Expr
  /-- The variable of the structural recursion of `foo`, if it is recursive. -/
  recVar? : Option Expr := none
  /-- The assumptions of the theorems that a program must be free of: the lawful tier and the
  `(assuming := …)` binders, local variables of the one context everything is elaborated in. -/
  assumed : Array Expr := #[]
  /-- The let-bound local instance `inst := rclikeOfOps R` of that context, with its value. -/
  lets : Array (Expr × Expr) := #[]
  ids : Idents := {}

/-- The name of the program `s`: `foo.s`, or `foo.arg_b.s` for a proper subset of the arguments
(`(subsets := true)`), which `Fwd.tryLens` finds by the arguments active at a call. -/
def Context.prog (c : Context) (s : Name) : Name :=
  (if c.req.isSubset then c.req.foo ++ c.argSuffix else c.req.foo) ++ s

/-- The uncurried domain `X₁ × (X₂ × (… × Xₙ))`. -/
def Context.domain (c : Context) : TermElabM Term := do
  unless 1 ≤ c.types.size && c.types.size ≤ maxArity do
    throwError "autodiff: {c.types.size} named arguments; one to {maxArity} are supported"
  nestedProd c.types

/-- `F' p.1 p.2.1 …` for the lambda `F'` over the named arguments: `fun p => F' p.1 p.2.1 …`. -/
def Context.uncurry (c : Context) (F' : Term) : TermElabM Term := do
  let p := c.ids.p
  let D ← c.domain
  let projs ← nestedProjs p c.types.size
  `(fun ($p : $D) => $F' $projs*)

/-- The number of named arguments. -/
def Context.arity (c : Context) : Nat := c.types.size

/-- `d` followed by the letters of the arguments `j … n-1`: the cotangent of the arguments from
`j` on, still packed (`dbc`, `dcd`; the last argument's own `da…` when `j = n - 1`). -/
def Context.packed (c : Context) (j : Nat) : Ident :=
  let n := c.arity
  if j + 1 == n then c.ids.das[j]!
  else mkIdent (Name.mkSimple ("d" ++ String.ofList (("abcd".toList.drop j).take (n - j))))

/-- `fun x y => d … x y …` for the constant `d` over the binders of `foo`. -/
def Context.overNamed (c : Context) (d : Name) : TermElabM Term := do
  exprToSyntax (← mkLambdaFVars c.named (mkAppN (mkConst d c.lvls) c.xs))

/-- `cs` with `(disch := tac)` on every `simp` step (at any depth) that has no discharger of its
own: the simprocs of the step run `tac` as the last stage of the engine's discharger
(`Simproc.lean`), after the theorems' binders and the numeral set, on the side condition as the rule
states it. -/
def withDisch (cs : TSyntax ``Lean.Parser.Tactic.Conv.convSeq)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) :
    TermElabM (TSyntax ``Lean.Parser.Tactic.Conv.convSeq) := do
  let d ← `(Lean.Parser.Tactic.discharger| (disch := $tac))
  -- `simp optConfig (discharger)? (only)? [lemmas]?`: the discharger is the second argument
  return ⟨cs.raw.rewriteBottomUp fun s =>
    if s.isOfKind ``Lean.Parser.Tactic.Conv.simp && s[2].getNumArgs == 0 then
      s.setArg 2 (mkNullNode #[d])
    else s⟩

/-- `simp -zeta only [foo, for_all_simp, ad_inline]; simp -zeta only [revFDeriv_simproc,
fwdFDeriv_simproc, ops_simp]`, or the user's sequence (`-zeta`: the `let`s of `foo`'s body are the sharing the engine's `let_rule`
keeps), its `simp` steps with the user's `(disch := tac)` if given (`withDisch`); with `update`,
for the accumulating program, `revFDerivUpdate_simproc` in place of `revFDeriv_simproc` (in the
user's sequence too, by the identifier's last component). -/
def Context.conv (c : Context) (update := false) :
    TermElabM (TSyntax ``Lean.Parser.Tactic.Conv.convSeq) := do
  let revSimproc := if update then ``NumLeanAD.revFDerivUpdate_simproc
    else ``NumLeanAD.revFDeriv_simproc
  let cs ← match c.req.conv? with
    | some cs =>
      -- the accumulating program: the user's `revFDeriv_simproc` steps rewrite `revFDerivUpdate`
      if update then
        pure ⟨cs.raw.rewriteBottomUp fun s =>
          if s.isIdent && s.getId.getString! == "revFDeriv_simproc" then mkIdent revSimproc else s⟩
      else pure cs
    | none =>
      let foo := mkIdent c.req.foo
      let rev := mkIdent revSimproc
      let fwd := mkIdent ``NumLeanAD.fwdFDeriv_simproc
      let vfwd := mkIdent ``NumLeanAD.vecFwdFDeriv_simproc
      let ops := mkIdent `ops_simp
      let loops := mkIdent `for_all_simp
      let inl := mkIdent `ad_inline
      `(Lean.Parser.Tactic.Conv.convSeq|
        simp -zeta only [$foo:ident, $loops:ident, $inl:ident]
        simp -zeta only [$rev:ident, $fwd:ident, $vfwd:ident, $ops:ident])
  match c.req.disch? with
  | some tac => withDisch cs tac
  | none => pure cs

/-- The program `name := assuming … in D R Fu pt rewrite_by cs`, for `D` a derivative
(`revFDeriv`, `fwdFDeriv`). The `(assuming := …)` binders are assumptions of the block too: the
engine's discharger finds a side condition among them and the `conv` sequence can rewrite with
them (a value branch under `h`), while `assuming` checks that the program itself is free of them.

The assumptions are the ones of the theorems, in the context they are elaborated in
(`Assuming.elabInContext`, the lawful tier in its component form), not binders of the block's own:
the goal the simproc hands the engine is then, term for term, the goal of `data_synth` in the proof
of the uncurried theorem, which takes the derivation from the table (`DataSynth.withMemo`), and the
instances of the domain are synthesized once for the program and every statement. -/
def Context.addProgram (c : Context) (name : Name) (D : Name) (doc : String) (update := false)
    (binders : Array Expr := c.xs) : TermElabM Expr := do
  let R := c.R
  let cs ← c.conv update
  let Dstx := mkIdent D
  let extra := c.req.extra
  let value ← step m!"the program {shortName name} (the synthesis, or a normalization survivor)" do
    if c.lets.isEmpty then
      elabClosedTerm (← `(assuming [NumLean.ToReal $R] [NumLean.LawfulRealModelOps $R] $extra*
          (_ : RCLike $R := NumLeanAD.rclikeOfOps $R) in
          $Dstx $R $(c.Fu) $(c.pt)
        rewrite_by $cs)) none
    else
      let e ← Assuming.elabInContext c.assumed c.lets (← `($Dstx $R $(c.Fu) $(c.pt))) (some cs)
      if e.hasMVar then throwError "the term has unresolved metavariables{indentExpr e}"
      pure e
  addDefinition name binders value doc
  return value

/-- The `data_synth` call of the uncurried theorems: with `(disch := tac)` added to the engine's
default discharger of the side conditions (`∀ x, g x ≠ 0` of a division), if the user gave one
(the same tactic the programs' simprocs ran, `Context.conv`). -/
def Context.dataSynth (c : Context) : TermElabM (TSyntax `tactic) := do
  if let some tac := c.req.disch? then `(tactic| data_synth (disch := $tac))
  else `(tactic| data_synth)

/-- The program's `conv` sequence with every step under `try`: applied to the goal of the
uncurried theorem, it unfolds `foo` (and whatever else the sequence unfolds) as it did in the
program, and its derivative steps, which find no `revFDeriv` there, do nothing. -/
def Context.convOnGoal (c : Context) : TermElabM (TSyntax ``Lean.Parser.Tactic.Conv.convSeq) := do
  let cs ← c.conv
  let elems := match cs.raw with
    | .node _ ``Lean.Parser.Tactic.Conv.convSeq1Indented #[seq] => seq.getSepArgs
    | .node _ ``Lean.Parser.Tactic.Conv.convSeqBracketed #[_, seq, _] => seq.getSepArgs
    | _ => #[cs.raw]
  let tried ← elems.mapM fun e => `(conv| try $(⟨e⟩))
  return ⟨mkNode ``Lean.Parser.Tactic.Conv.convSeq
    #[mkNode ``Lean.Parser.Tactic.Conv.convSeq1Indented #[Syntax.mkSep tried (mkAtom "; ")]]⟩

/-- The proof of an uncurried theorem: the program's `conv` on the goal (unfolding `foo`), the
engine, then the program against the engine's output (`simp` with the program unfolded and
`ops_simp`; the instance normalization of `assuming` is closed by `rfl` at default
transparency). -/
def Context.uncurriedProof (c : Context) (fromThm program : Name) : TermElabM Term := do
  let conv := mkIdent fromThm
  let prog := mkIdent program
  let ops := mkIdent `ops_simp
  let cs ← c.convOnGoal
  let ds ← c.dataSynth
  `(by
    conv => $cs
    refine $conv (by $ds:tactic) ?_
    funext $(c.ids.p):ident
    first
    | (simp -zeta only [$prog:ident, $ops:ident]
       try rfl)
    | rfl)

/-- `fun v => F (f v) (g v) …` over the first `n` argument functions. -/
def Context.fnBody (c : Context) : TermElabM Term := do
  let i := c.ids
  let apps ← (i.fs.extract 0 c.arity).mapM fun f => `($f $(i.v))
  `(fun $(i.v) => $(c.F) $apps*)

/-- The pullback of a reverse rule: the cotangent `dF dw` peeled pair by pair into `da db …`, then
each argument's pullback accumulated into `dv` (`df da` starts it in the plain rule, `df da dv` in
the `Update` one, as in `Prod.mk.arg_a0a1`). -/
def Context.revPullback (c : Context) (update : Bool) (dF? : Option Term := none) :
    TermElabM Term := do
  let i := c.ids
  let dF : Term := dF?.getD i.dF
  let n := c.arity
  let mut body : Term := i.dv
  for j in (List.range n).reverse do
    let df := i.dfs[j]!
    let da := i.das[j]!
    body ← if j == 0 && !update then `(let $(i.dv) := $df $da; $body)
      else `(let $(i.dv) := $df $da $(i.dv); $body)
  if n == 1 then
    body ← `(let $(i.das[0]!) := $dF $(i.dw); $body)
  else
    for j in (List.range (n - 1)).reverse do
      let src ← if j == 0 then `($dF $(i.dw)) else pure (c.packed j : Term)
      body ← `(let' ($(i.das[j]!), $(c.packed (j + 1))) := $src; $body)
  return body

/-- The output of a reverse rule: the argument derivatives, the call of the program `RD` at the
values, the pullback. -/
def Context.revOutput (c : Context) (RD : Term) (update : Bool) : TermElabM Term := do
  let i := c.ids
  let n := c.arity
  let pb ← c.revPullback update
  let as := i.as.extract 0 n
  let mut body ← if update then `(($(i.w), fun $(i.dw) $(i.dv) => $pb))
    else `(($(i.w), fun $(i.dw) => $pb))
  body ← `(let' ($(i.w), $(i.dF)) := $RD $as*; $body)
  for j in (List.range n).reverse do
    body ← `(let' ($(i.as[j]!), $(i.dfs[j]!)) := $(i.fs'[j]!) $(i.v); $body)
  `(fun $(i.v) => $body)

/-- The output of the tape rule (`generateTape`): as `revOutput` of `HasRevFDerivUpdate`, with the
forward pass `RP` returning the tape and the pullback `RB t`, so the rule's closure captures data
only, which a `TapeStack` can hold. -/
def Context.revOutputTape (c : Context) (RP RB : Term) : TermElabM Term := do
  let i := c.ids
  let n := c.arity
  let t := mkIdent `t
  let as := i.as.extract 0 n
  let pb ← c.revPullback true (← `($RB $as* $t))
  let mut body ← `(($(i.w), fun $(i.dw) $(i.dv) => $pb))
  body ← `(let' ($(i.w), $t) := $RP $as*; $body)
  for j in (List.range n).reverse do
    body ← `(let' ($(i.as[j]!), $(i.dfs[j]!)) := $(i.fs'[j]!) $(i.v); $body)
  `(fun $(i.v) => $body)

/-- The output of the forward rule: the argument derivatives, the call of the program `FD` at the
values and the nested tuple of the tangents. -/
def Context.fwdOutput (c : Context) (FD : Term) : TermElabM Term := do
  let i := c.ids
  let n := c.arity
  let as := i.as.extract 0 n
  let dtuple ← nestedTuple ((i.das.extract 0 n).map fun d => (d : Term))
  let mut body ← `($FD $as* $dtuple)
  for j in (List.range n).reverse do
    body ← `(let' ($(i.as[j]!), $(i.das[j]!)) := $(i.fs'[j]!) $(i.v) $(i.dv); $body)
  `(fun $(i.v) $(i.dv) => $body)

/-- The statement of a rule of the relation `rel` (`HasRevFDeriv`, `HasRevFDerivUpdate`,
`HasFwdFDeriv`) with the output `output`: `∀ {V} [instances] (f : V → X) … {f' …}
(hf : rel' R f f') …, rel R (fun v => F (f v) …) output`, where the premises are `HasRevFDeriv` for
the first argument of a `HasRevFDeriv` rule and the rule's own relation otherwise. -/
def Context.ruleStmt (c : Context) (rel : Name) (output : Term) : TermElabM Term := do
  let R := c.R
  let i := c.ids
  let n := c.arity
  let relStx := mkIdent rel
  let fwd := rel == ``NumLeanAD.HasFwdFDeriv
  let update := rel == ``NumLeanAD.HasRevFDerivUpdate
  let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  bs := bs.push (← `(bracketedBinder| {$(i.V) : Type}))
  bs := bs.push (← `(bracketedBinder| [NormedAddCommGroup $(i.V)]))
  bs := bs.push (← `(bracketedBinder| [NormedSpace $R $(i.V)]))
  unless fwd do bs := bs.push (← `(bracketedBinder| [_root_.AdjointSpace $R $(i.V)]))
  for j in [0:n] do
    bs := bs.push (← `(bracketedBinder| ($(i.fs[j]!) : $(i.V) → $(c.types[j]!))))
  let fs' := i.fs'.extract 0 n
  bs := bs.push (← `(bracketedBinder| {$fs'*}))
  for j in [0:n] do
    let premRel := if fwd then mkIdent ``NumLeanAD.HasFwdFDeriv
      else if update || j > 0 then mkIdent ``NumLeanAD.HasRevFDerivUpdate
      else mkIdent ``NumLeanAD.HasRevFDeriv
    bs := bs.push (← `(bracketedBinder| ($(i.hfs[j]!) : $premRel $R $(i.fs[j]!) $(i.fs'[j]!))))
  let fnBody ← c.fnBody
  `(∀ $bs*, $relStx $R $fnBody $output)

/-- The arity lemma of the relation `rel` at the request's arity:
`NumLeanAD.Autodiff.<rel>.fn_rule_of_uncurried₂`. -/
def Context.arityLemma (c : Context) (rel : Name) : Name :=
  ((`NumLeanAD.Autodiff).str rel.getString!).str s!"fn_rule_of_uncurried{subscripts[c.arity - 1]!}"

/-- The rule's proof: the arity lemma `lem` applied to the uncurried theorem `unc` (at the
theorem's binders `ys`) and the premises; `ninst` instances are introduced after `V`. -/
def Context.ruleProof (c : Context) (lem unc : Name) (ys : Array Expr) (ninst : Nat) :
    TermElabM Term := do
  let i := c.ids
  let n := c.arity
  let lem := mkIdent lem
  let hF ← exprToSyntax (mkAppN (mkConst unc c.lvls) ys)
  let holes ← (Array.replicate ninst ()).mapM fun _ => `(_)
  let toTerms (xs : Array Ident) : Array Term := (xs.extract 0 n).map fun x => (x : Term)
  let fs := toTerms i.fs
  let fs' := toTerms i.fs'
  let hfs := toTerms i.hfs
  `(by
    intro $(i.V):ident $holes* $fs* $fs'* $hfs*
    exact $lem (F := $(c.F)) $hF $hfs*)

/-- The binders of `xs` that `e` depends on, with those the types of these depend on, in order. -/
def usedBinders (xs : Array Expr) (e : Expr) : MetaM (Array Expr) := do
  let mut used : Array Expr := #[]
  let mut deps := (collectFVars {} e).fvarSet
  for i in [0:xs.size] do
    let x := xs[xs.size - 1 - i]!
    if deps.contains x.fvarId! then
      used := used.push x
      deps := (collectFVars { fvarSet := deps } (← inferType x)).fvarSet
  return used.reverse

/-- `k` under the `let` telescope of `e` (the lets as local declarations, `vs`), on the body. -/
partial def withLets (e : Expr) (vs : Array Expr) (k : Array Expr → Expr → TermElabM α) :
    TermElabM α := do
  match e.consumeMData with
  | .letE n t v b _ =>
    -- (a `have` too: `mkLetFVars` would close a nondependent declaration into a lambda)
    withLetDecl n t v fun fv => withLets (b.instantiate1 fv) (vs.push fv) k
  | e => k vs e

/-- `k` under local `let`s of the values `vals` named `names`. -/
partial def withLetValues (names : Array Name) (vals : Array Expr) (i : Nat) (vs : Array Expr)
    (k : Array Expr → TermElabM α) : TermElabM α := do
  if h : i < vals.size then
    withLetDecl names[i]! (← inferType vals[i]) vals[i] fun fv =>
      withLetValues names vals (i + 1) (vs.push fv) k
  else k vs

/-- The tape form of the reverse derivative (`(rules := tape)`, `ai/notes/tape_reverse_mode.md`),
read off the closure program `revName := fun xs => lets; (y, fun dw => body)` (`value`, over
`foo`'s binders): the *live set* is the variables of `body` among the lets, except a named argument
or a projection chain of one, which the caller has (what the pullback closure captures beside its
inputs), `foo.Tape` is their right-nested product (`Unit` when empty) over the binders it depends
on, `foo.revDerivPrimal (foo's binders) : W × foo.Tape …` runs the lets and returns the value with
the tuple of the live values, `foo.revDerivPullback (foo's binders) (t : foo.Tape …) (dw : W) : X`
binds the live values to the projections of `t` and runs `body`,
`foo.arg_x.HasRevFDeriv_tape_uncurried` follows from the closure theorem `uncName` by `rfl` (the
recombined pair reduces to the closure program by zeta and the projections of the tuple), before
`revName` is sealed, and `foo.arg_x.HasRevFDerivUpdate_tape_rule` is the `fn` rule over the two
programs. A fold inside `foo` keeps its closure-form pullback as one slot unless the file opts in to
the stack rule. -/
def Context.generateTape (c : Context) (ys : Array Expr) (revName uncName : Name) (value : Expr)
    (update := false) : TermElabM Unit := do
  let foo := c.req.foo
  let R := c.R
  let names := c.req.named.toList
  -- the accumulating form has its own programs: its pullback is another term, with another live set
  let tag (s : String) : Name := c.prog (if update then (`revDerivUpdate).appendAfter s
    else (`revDeriv).appendAfter s)
  withLets value #[] fun lets body => do
    let body := body.consumeMData
    unless body.isAppOfArity ``Prod.mk 4 do
      throwError "autodiff: the program {.ofConstName revName} does not end in a pair (its value \
        and its pullback), so the tape form cannot be read off it:{indentExpr body}"
    let (W, y, pb) := (body.getArg! 0, body.getArg! 2, body.getArg! 3)
    let pb ← if pb.isLambda then pure pb else do
      let PB ← inferType pb
      pure (.lam `dw PB.bindingDomain! (mkApp pb (.bvar 0)) .default)
    -- an input is read from the named arguments, which the backward pass takes: a let that is a
    -- named argument or a projection chain of one is no slot of the tape
    let mut chains : Array (Expr × Expr) := #[]
    for v in lets do
      let some val ← v.fvarId!.getValue? | continue
      let rec chainOf (e : Expr) : Option Expr :=
        if c.named.contains e then some e
        else if let some (_, w) := chains.find? (·.1 == e) then some w
        else match e with
          | .app (.app (.app (.const n ls) α) β) a =>
            if n == ``Prod.fst || n == ``Prod.snd then
              (chainOf a).map (mkApp3 (.const n ls) α β)
            else none
          | .proj n i a => (chainOf a).map (.proj n i)
          | .mdata _ a => chainOf a
          | _ => none
      if let some w := chainOf val.consumeMData then chains := chains.push (v, w)
    let pb := pb.replaceFVars (chains.map (·.1)) (chains.map (·.2))
    -- the live set: the lets the pullback reads, in telescope order
    let fvs := (collectFVars {} pb).fvarSet
    let live := lets.filter fun v => fvs.contains v.fvarId!
    let liveTys ← live.mapM fun v => inferType v
    let (τ, tuple) ← if live.isEmpty then pure (Lean.mkConst ``Unit, Lean.mkConst ``Unit.unit) else do
      let mut τ := liveTys.back!
      let mut t := live.back!
      for i in [1:live.size] do
        let j := live.size - 1 - i
        τ ← mkAppM ``Prod #[liveTys[j]!, τ]
        t ← mkAppM ``Prod.mk #[live[j]!, t]
      pure (τ, t)
    -- `foo.Tape`, reducible, over the binders the tape type depends on
    let tapeName := c.prog (if update then `UpdateTape else `Tape)
    let tapeXs ← usedBinders c.xs τ
    addDefinition tapeName tapeXs τ (inline := false)
      s!"The tape of `{foo}` in `{names}` (`autodiff`): the values its backward pass \
        `{foo}.revDerivPullback` reads, the product of the live values of `{foo}.revDeriv`'s \
        pullback." (expose := true)
    setReducibleAttribute tapeName
    let Tape := mkAppN (mkConst tapeName c.lvls) tapeXs
    -- the forward pass
    let primalName := tag "Primal"
    let pair ← mkAppOptM ``Prod.mk #[W, Tape, y, tuple]
    addDefinition primalName c.xs (← mkLetFVars lets pair)
      s!"The forward pass of `{foo}` in `{names}` in tape form (`autodiff`): the value and the \
        tape `{foo}.Tape`."
    -- the backward pass: the live values as lets over the projections of the tape
    let pullbackName := tag "Pullback"
    let liveNames ← live.mapM fun v => do
      let n ← v.fvarId!.getUserName
      pure (if n.hasMacroScopes then n.eraseMacroScopes else n)
    let fB ← withLocalDeclD `t Tape fun t => lambdaTelescope pb fun ds pbBody => do
      let mut projs : Array Expr := #[]
      let mut cur := t
      for i in [0:live.size] do
        if i + 1 == live.size then projs := projs.push cur
        else
          projs := projs.push (← mkAppM ``Prod.fst #[cur])
          cur ← mkAppM ``Prod.snd #[cur]
      withLetValues liveNames projs 0 #[] fun ws => do
        mkLambdaFVars (#[t] ++ ds) (← mkLetFVars ws (pbBody.replaceFVars live ws))
    addDefinition pullbackName c.xs fB
      s!"The backward pass of `{foo}` in `{names}` in tape form (`autodiff`): the pullback from \
        the tape `{foo}.Tape` and the named arguments, shared by every call site."
    -- the closure theorem over the two programs, by `rfl`
    let tapeUnc := foo ++ c.argSuffix ++ (if update then `HasRevFDerivUpdate_tape_uncurried
      else `HasRevFDeriv_tape_uncurried)
    let RP ← c.overNamed primalName
    let RB ← c.overNamed pullbackName
    let fP ← c.uncurry RP
    let fB ← c.uncurry RB
    let hUnc ← exprToSyntax (mkAppN (mkConst uncName c.lvls) ys)
    let i := c.ids
    let t := mkIdent `t
    let relU := mkIdent (if update then ``NumLeanAD.HasRevFDerivUpdate else ``NumLeanAD.HasRevFDeriv)
    let from' := mkIdent (if update then ``NumLeanAD.hasRevFDerivUpdate_from_hasRevFDerivUpdate
      else ``NumLeanAD.hasRevFDeriv_from_hasRevFDeriv)
    addTheorem tapeUnc ys
      (← `($relU:ident $R $(c.Fu)
             (fun $(i.p):ident => let' ($(i.w), $t) := $fP $(i.p); ($(i.w), $fB $(i.p) $t))))
      (← `(by
        exact $from':ident $hUnc (by funext $(i.p):ident; rfl)))
      s!"`{primalName}` and `{pullbackName}` are the reverse derivative of `{foo}` uncurried over \
        `{names}` (`autodiff`): the closure form recombined."
    if update then
      -- the `simple` rule at the named argument itself: the engine routes it at a projection chain
      let ruleName := foo ++ c.argSuffix ++ `HasRevFDerivUpdate_tape_simple_rule
      let hF ← exprToSyntax (mkAppN (mkConst tapeUnc c.lvls) ys)
      let Pstx ← exprToSyntax (mkAppN (mkConst primalName c.lvls) c.xs)
      let Bstx ← exprToSyntax (mkAppN (mkConst pullbackName c.lvls) c.xs)
      let outE ← elabClosedTerm (← `(let' ($(i.w), $t) := $Pstx
          ($(i.w), fun $(i.dw) $(i.dv) => $Bstx $t $(i.dw) $(i.dv)))) none
      let outStx ← exprToSyntax (← mkLambdaFVars c.named outE)
      addTheorem ruleName ys
        (← `(NumLeanAD.HasRevFDerivUpdate $R $(c.F) $outStx))
        (← `(by
          exact NumLeanAD.hasRevFDerivUpdate_from_hasRevFDerivUpdate $hF
            (by funext $(i.p):ident; rfl)))
        s!"The `HasRevFDerivUpdate` rule of `{foo}` at its argument `{names}` in tape form \
          (`autodiff`): at the variable or a projection chain of it, the pullback reads the tape and \
          accumulates in place."
      addRule ruleName ``NumLeanAD.HasRevFDerivUpdate foo 1210 .local
      return
    -- the rule the engine applies: the closure relation, over the two programs
    let ruleName := foo ++ c.argSuffix ++ `HasRevFDerivUpdate_tape_rule
    addTheorem ruleName ys
      (← c.ruleStmt ``NumLeanAD.HasRevFDerivUpdate (← c.revOutputTape RP RB))
      (← c.ruleProof (c.arityLemma ``NumLeanAD.HasRevFDerivUpdate) tapeUnc ys 3)
      s!"The `HasRevFDerivUpdate` rule of `{foo}` in `{names}` in tape form (`autodiff`): the pullback \
        reads the tape `{foo}.Tape` through `{pullbackName}`."
    -- local: which callers store the tape is the program's choice; another file opts in with
    -- `attribute [local data_synth 1200]`, as for the stack rules
    addRule ruleName ``NumLeanAD.HasRevFDerivUpdate foo 1200 .local

/-! ### A structural recursion

`foo : (m : Nat) → X m → W m`, one named argument, the others independent of `m`: the derivative
goes through the recursion. `foo.revDeriv.base` is the program at `0`; `foo.revDeriv.step` the program
at `m + 1` with the derivative `fn'` of the level below as a parameter, synthesized with `hn : rel R
(foo m) fn'` as a local rule, so `fn'` is called like any primitive; `foo.revDeriv` is `natRecOn` over
them; its uncurried theorem is by induction on `m`. No concrete size reaches the elaborator or the
kernel, so the cost does not grow with the sizes the program runs at. -/

/-- `a + k₁ + k₂` as `a + (k₁ + k₂)` for numerals on `Nat`: the shape a rule states (`R^[m + 2, m + 2]`)
at a level of a recursion (`R^[m + 1 + 1, m + 1 + 1]`). The two are defeq; the engine's matcher does
not unify them (E26). -/
partial def peelNatAdd (t : Expr) (k n : Nat) : Expr × Nat × Nat :=
  if t.isAppOfArity ``HAdd.hAdd 6 && t.getArg! 0 == Lean.mkConst ``Nat then
    match (t.getArg! 5).nat? with
    | some j => peelNatAdd (t.getArg! 4) (k + j) (n + 1)
    | none => (t, k, n)
  else (t, k, n)

@[inherit_doc peelNatAdd] def normalizeNatAdd (e : Expr) : Expr :=
  e.replace fun t =>
    match peelNatAdd t 0 0 with
    | (a, k, n) => if 2 ≤ n then some (mkNatAdd a (mkNatLit k)) else none

/-- `k` over the context at the level `v` of the recursion, the named argument a fresh variable. -/
def Context.atLevel (c : Context) (v : Expr) (k : Context → Expr → TermElabM α) : TermElabM α := do
  let some m := c.recVar? | throwError "autodiff: not a recursion"
  let x := c.named[0]!
  let X := normalizeNatAdd ((← inferType x).replaceFVar m v)
  withLocalDeclD (← x.fvarId!.getUserName) X fun p => do
    let xs := c.xs.map fun y => if y == m then v else if y == x then p else y
    let F ← exprToSyntax (← mkLambdaFVars #[p] (mkAppN (Lean.mkConst c.req.foo c.lvls) xs))
    -- one named argument: the uncurried function is `F`, no beta-redex for the local rule's head
    k { c with
      xs, named := #[p], types := #[← exprToSyntax X], F, Fu := F, pt := ← exprToSyntax p
      recVar? := none } p

/-- The derivative's type at the level `n`: `X n → D`, with `D` the program's result. -/
def Context.fnType (c : Context) (n : Expr) (forward : Bool) : TermElabM Expr := do
  let some m := c.recVar? | throwError "autodiff: not a recursion"
  let X := normalizeNatAdd ((← inferType c.named[0]!).replaceFVar m n)
  let W := normalizeNatAdd (c.W.replaceFVar m n)
  let prod (a b : Expr) := mkAppM ``Prod #[a, b]
  if forward then
    return .forallE `x X (.forallE `dx X (← prod W W) .default) .default
  else
    return .forallE `x X (← prod W (.forallE `dy W X .default)) .default

/-- The programs and the uncurried theorem of a recursive `foo` in the relation `rel`. -/
def Context.addRecursive (c : Context) (ys : Array Expr) (name uncName rel D fromThm : Name)
    (forward : Bool) (doc : String) : TermElabM Unit := do
  let R := c.R
  let some m := c.recVar? | throwError "autodiff: not a recursion"
  unless c.arity == 1 do
    throwError "autodiff: a recursive function is differentiated in one named argument; group the \
      arguments in a pair"
  let (baseName, stepName) := (name ++ `base, name ++ `step)
  let (baseThm, stepThm) := (uncName ++ `base, uncName ++ `step)
  let others := c.others.filter (· != m)
  let ysFixed := ys.filter (· != m)
  for y in others do
    if (← inferType y).containsFVar m.fvarId! then
      throwError "autodiff: the binder `{y}` depends on the recursion's variable"
  let relId := mkIdent rel
  let stmt (F : Term) (g : Expr) : TermElabM Term := do
    let g ← exprToSyntax g
    `($relId:ident $R $F $g)
  -- the base
  c.atLevel (mkNatLit 0) fun c₀ p => do
    discard <| c₀.addProgram baseName D s!"{doc} The level `0` of the recursion."
      (binders := others ++ #[p])
    let g ← mkLambdaFVars #[p] (mkAppN (Lean.mkConst baseName c.lvls) (others ++ #[p]))
    addTheorem baseThm ysFixed (← stmt c₀.Fu g) (← c₀.uncurriedProof fromThm baseName)
      s!"The level `0` of the recursion of `{name}`."
  -- the step
  withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
  withLocalDeclD `fn' (← c.fnType n forward) fun fn' => do
    -- (a binder's type is elaborated as it stands: the scalar's instance by value, as in a
    -- statement, not the context's variable)
    let hnStx ← c.atLevel n fun c₁ _ => do
      `(letI := NumLeanAD.rclikeOfOps $R; $(← stmt c₁.Fu fn'))
    let hnBinder ← `(bracketedBinder| ($(mkIdent `hn) : $hnStx))
    c.atLevel (mkNatAdd n (mkNatLit 1)) fun cₛ p => do
      -- the hypothesis of the level below is an assumption of the program (the engine's local
      -- rule for the recursive call) and the binder of the theorem: one variable for both
      elabBinders #[hnBinder.raw] fun hs => do
        let cₛ' := { cₛ with
          assumed := cₛ.assumed ++ hs
          req := { cₛ.req with extra := cₛ.req.extra.push hnBinder } }
        discard <| cₛ'.addProgram stepName D
          s!"{doc} One level of the recursion, over the level below."
          (binders := others ++ #[n, fn', p])
        let g ← mkLambdaFVars #[p] (mkAppN (Lean.mkConst stepName c.lvls) (others ++ #[n, fn', p]))
        addTheorem stepThm (ysFixed ++ #[n, fn'] ++ hs) (← stmt cₛ.Fu g)
          (← cₛ.uncurriedProof fromThm stepName)
          s!"One level of the recursion of `{name}`, from the level below."
  -- the program over `natRecOn`
  let T ← withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
    mkLambdaFVars #[n] (← c.fnType n forward)
  let b := mkAppN (Lean.mkConst baseName c.lvls) others
  let st := mkAppN (Lean.mkConst stepName c.lvls) others
  let value ← mkAppOptM ``NumLeanAD.Autodiff.natRecOn #[T, b, st, m, c.named[0]!]
  addDefinition name c.xs value s!"{doc} By recursion on the size."
  -- the theorem, by induction
  let G ← c.uncurry (← c.overNamed name)
  let hb ← exprToSyntax (mkAppN (Lean.mkConst baseThm c.lvls) ysFixed)
  let hs ← exprToSyntax (mkAppN (Lean.mkConst stepThm c.lvls) ysFixed)
  let mStx ← exprToSyntax m
  -- without the named argument in the context, whose type depends on `m`: `induction` would
  -- generalize over it
  withErasedFVars #[c.named[0]!.fvarId!] <| addTheorem uncName ys
    (← `($relId:ident $R $(c.Fu) $G))
    (← `(by
      induction $mStx:term with
      | zero => exact $hb
      | succ n ih => exact $hs n _ ih))
    s!"`{name}` is the derivative of `{c.req.foo}`, by induction on the recursion's variable."

/-- The accumulating form of a one-argument primitive (E17): the program `foo.revDerivUpdate`, the
uncurried theorem and the `simple` rule of `HasRevFDerivUpdate` at priority 1100 (before the `fn`
rule), which the engine applies at its variable or at a projection chain of it, routing the
pullback into the accumulator's component. -/
def Context.generateRevUpdate (c : Context) (ys : Array Expr) : TermElabM Unit := do
  let foo := c.req.foo
  let R := c.R
  let names := c.req.named.toList
  let updProg := c.prog `revDerivUpdate
  let updValue ← c.addProgram updProg ``NumLeanAD.revFDerivUpdate
    s!"The accumulating reverse derivative of `{foo}` in `{names}` (`autodiff`): the value and the \
      pullback adding into the cotangent of the named argument in place, a program over the \
      operations classes." (update := true)
  let RDU ← c.overNamed updProg
  let RDUu ← c.uncurry RDU
  let uncName := foo ++ c.argSuffix ++ `HasRevFDerivUpdate_uncurried
  addTheorem uncName ys
    (← `(NumLeanAD.HasRevFDerivUpdate $R $(c.Fu) $RDUu))
    (← c.uncurriedProof ``NumLeanAD.hasRevFDerivUpdate_from_hasRevFDerivUpdate updProg)
    s!"`{updProg}` is the accumulating reverse derivative of `{foo}` uncurried over `{names}` \
      (`autodiff`)."
  -- the `simple` rule: the uncurried theorem over the named argument itself, its output in the
  -- pair shape the engine reads (`let' (w, dF) := foo.revDerivUpdate … x …; (w, fun dw dx => dF dw
  -- dx)`, the program's value by structure eta)
  let ruleName := foo ++ c.argSuffix ++ `HasRevFDerivUpdate_simple_rule
  let hF ← exprToSyntax (mkAppN (mkConst uncName c.lvls) ys)
  let i := c.ids
  let progStx ← exprToSyntax (mkAppN (mkConst updProg c.lvls) c.xs)
  let body ← elabClosedTerm (← `(let' ($(i.w), $(i.dF)) := $progStx
      ($(i.w), fun $(i.dw) $(i.dv) => $(i.dF) $(i.dw) $(i.dv)))) none
  let outStx ← exprToSyntax (← mkLambdaFVars c.named body)
  addTheorem ruleName ys
    (← `(NumLeanAD.HasRevFDerivUpdate $R $(c.F) $outStx))
    (← `(by
      exact NumLeanAD.hasRevFDerivUpdate_from_hasRevFDerivUpdate $hF (by funext $(i.p):ident; rfl)))
    s!"The `HasRevFDerivUpdate` rule of `{foo}` at its argument `{names}` (`autodiff`): applied \
      when the argument is the engine's variable or a projection chain of it, the pullback calls \
      `{updProg}` and accumulates in place."
  addRule ruleName ``NumLeanAD.HasRevFDerivUpdate foo 1100
  if c.req.tape then c.generateTape ys updProg uncName updValue (update := true)
  sealProgram c.req updProg

/-- The accumulating form of a primitive with several named arguments (E17): the program
`foo.revDerivUpdate` (the pullback adds into the cotangents of the named arguments, as a tuple),
its uncurried theorem, `foo.uncurried` (`foo` over the tuple of its named arguments, the other
binders first) and the `simple` rule of `HasRevFDerivUpdate` at `foo.uncurried`'s tuple, priority
1100. The engine applies it to `foo … a b …` when the named arguments are disjoint projection
chains of its variable (`Fwd.lensPieces`, `HasRevFDerivUpdate.restrictLens`), so that the
pullback updates their components of the cotangent in place. -/
def Context.generateRevUpdateTuple (c : Context) (ys : Array Expr) : TermElabM Unit := do
  let foo := c.req.foo
  let R := c.R
  let names := c.req.named.toList
  let updProg := c.prog `revDerivUpdate
  let updValue ← c.addProgram updProg ``NumLeanAD.revFDerivUpdate
    s!"The accumulating reverse derivative of `{foo}` in `{names}` (`autodiff`): the value and the \
      pullback adding into the cotangents of the named arguments (a tuple) in place, a program \
      over the operations classes." (update := true)
  let RDUu ← c.uncurry (← c.overNamed updProg)
  let uncName := foo ++ c.argSuffix ++ `HasRevFDerivUpdate_uncurried
  addTheorem uncName ys
    (← `(NumLeanAD.HasRevFDerivUpdate $R $(c.Fu) $RDUu))
    (← c.uncurriedProof ``NumLeanAD.hasRevFDerivUpdate_from_hasRevFDerivUpdate updProg)
    s!"`{updProg}` is the accumulating reverse derivative of `{foo}` uncurried over `{names}` \
      (`autodiff`)."
  -- `foo.uncurried`: `foo` over the tuple of its named arguments
  let tupleName := c.prog `uncurried
  let Fu ← Core.betaReduce (← elabClosedTerm c.Fu none)
  addDefinition tupleName c.others Fu
    s!"`{foo}` over the tuple of its named arguments `{names}` (`autodiff`): the function of the \
      accumulating `simple` rule that the engine applies when the arguments are disjoint \
      projection chains of its variable." (expose := true) (inline := false)
  -- the `simple` rule over the tuple
  let ruleName := foo ++ c.argSuffix ++ `HasRevFDerivUpdate_tuple_rule
  let hF ← exprToSyntax (mkAppN (mkConst uncName c.lvls) ys)
  let i := c.ids
  let tupleF ← exprToSyntax (mkAppN (mkConst tupleName c.lvls) c.others)
  let D ← c.domain
  let p := i.p
  -- the output over the tuple `p`: `foo.revDerivUpdate` at its projections, no beta-redex
  let DE ← elabClosedTerm D none
  let outStx ← withLocalDeclD `p DE fun pv => do
    let mut projs : Array Expr := #[]
    let mut rest := pv
    for k in [0:c.named.size] do
      if k + 1 == c.named.size then projs := projs.push rest
      else
        projs := projs.push (← mkAppM ``Prod.fst #[rest])
        rest ← mkAppM ``Prod.snd #[rest]
    let args := c.xs.map fun x => match c.named.idxOf? x with
      | some k => projs[k]!
      | none => x
    let progStx ← exprToSyntax (mkAppN (mkConst updProg c.lvls) args)
    let body ← elabClosedTerm (← `(let' ($(i.w), $(i.dF)) := $progStx
        ($(i.w), fun $(i.dw) $(i.dv) => $(i.dF) $(i.dw) $(i.dv)))) none
    exprToSyntax (← mkLambdaFVars #[pv] body)
  addTheorem ruleName ys
    (← `(NumLeanAD.HasRevFDerivUpdate $R (fun ($p : $D) => $tupleF $p) $outStx))
    (← `(by
      exact NumLeanAD.hasRevFDerivUpdate_from_hasRevFDerivUpdate $hF (by funext $p:ident; rfl)))
    s!"The `HasRevFDerivUpdate` rule of `{foo}` over the tuple of its arguments `{names}` \
      (`autodiff`): applied when the arguments are disjoint projection chains of the engine's \
      variable, the pullback calls `{updProg}` and accumulates into their components in place."
  addRule ruleName ``NumLeanAD.HasRevFDerivUpdate tupleName 1100
  -- (the tape form of the accumulating program is generated for one named argument only)
  let _ := updValue
  sealProgram c.req updProg

/-- The reverse programs and rules. -/
def Context.generateRev (c : Context) (ys : Array Expr) : TermElabM Unit := do
  let foo := c.req.foo
  let R := c.R
  let names := c.req.named.toList
  let revName := c.prog `revDeriv
  let doc := s!"The reverse derivative of `{foo}` in `{names}` (`autodiff`): the value and the \
    pullback of `{foo}` at the named arguments, a program over the operations classes."
  -- the program and the uncurried theorem
  let uncName := foo ++ c.argSuffix ++ `HasRevFDeriv_uncurried
  let revValue? ← if c.recVar?.isSome then
    c.addRecursive ys revName uncName ``NumLeanAD.HasRevFDeriv ``NumLeanAD.revFDeriv
      ``NumLeanAD.hasRevFDeriv_from_hasRevFDeriv false doc
    pure none
  else
    let v ← c.addProgram revName ``NumLeanAD.revFDeriv doc
    let RDu ← c.uncurry (← c.overNamed revName)
    addTheorem uncName ys
      (← `(NumLeanAD.HasRevFDeriv $R $(c.Fu) $RDu))
      (← c.uncurriedProof ``NumLeanAD.hasRevFDeriv_from_hasRevFDeriv revName)
      s!"`{revName}` is the reverse derivative of `{foo}` uncurried over `{names}` (`autodiff`)."
    pure (some v)
  let RD ← c.overNamed revName
  -- the rules
  let ruleName := foo ++ c.argSuffix ++ `HasRevFDeriv_rule
  let updName := foo ++ c.argSuffix ++ `HasRevFDerivUpdate_rule
  let ruleStmt ← c.ruleStmt ``NumLeanAD.HasRevFDeriv (← c.revOutput RD false)
  addTheorem ruleName ys ruleStmt
    (← c.ruleProof (c.arityLemma ``NumLeanAD.HasRevFDeriv) uncName ys 3)
    s!"The `HasRevFDeriv` rule of `{foo}` in `{names}` (`autodiff`): the pullback calls \
      `{revName}`."
  addRule ruleName ``NumLeanAD.HasRevFDeriv foo
  let updStmt ← c.ruleStmt ``NumLeanAD.HasRevFDerivUpdate (← c.revOutput RD true)
  addTheorem updName ys updStmt
    (← c.ruleProof (c.arityLemma ``NumLeanAD.HasRevFDerivUpdate) uncName ys 3)
    s!"The `HasRevFDerivUpdate` rule of `{foo}` in `{names}` (`autodiff`): the pullback calls \
      `{revName}` and accumulates."
  addRule updName ``NumLeanAD.HasRevFDerivUpdate foo
  if c.req.tape then
    let some revValue := revValue?
      | throwError "autodiff: the tape form of a recursive function is not supported"
    c.generateTape ys revName uncName revValue
  sealProgram c.req revName
  if c.recVar?.isNone then
    if c.arity == 1 then c.generateRevUpdate ys else c.generateRevUpdateTuple ys

/-- Vectorized forward mode (`(rules := vfwd)`, `ai/notes/vectorized_ad.md`): under a batch index
`M` (`IndexType M nM`), the program `foo.vecFwdDeriv` (`vecFwdFDeriv R M` of `foo` at the named
arguments: the value and a batch of tangents, the batch types found by `VecTangent`), its uncurried
theorem and the `fn` rule `HasVecFwdFDeriv R M (fun v => foo (f v) …)` with one premise per named
argument. -/
def Context.generateVecFwd (c : Context) (ys : Array Expr) (sparse := false) : TermElabM Unit := do
  let foo := c.req.foo
  let R := c.R
  let names := c.req.named.toList
  let name := c.prog (if sparse then `sparseVecFwdDeriv else `vecFwdDeriv)
  -- the batch index: `M` (`IndexType M nM`, a dense batch), or `SparseDir nS` (a sparse one)
  let withIndex {α} (k : Array Expr → Expr → TermElabM α) : TermElabM α :=
    if sparse then
      withLocalDeclD `nS (mkConst ``Nat) fun nS => do
        k #[nS] (mkApp (mkConst `NumLeanAD.SparseDir) nS)
    else
      withLocalDeclD `M (mkSort Level.one) fun M => withLocalDeclD `nM (mkConst ``Nat) fun nM => do
        let instTy ← mkAppM ``NumLean.IndexType #[M, nM]
        withLocalDecl `instM .instImplicit instTy fun instM => k #[M, nM, instM] M
  withIndex fun Mb M => do
  let Mstx ← exprToSyntax M
  -- the program
  let cs ← c.conv
  let extra := c.req.extra
  -- sparse: the conv on the function first (`data_synth%` elaborates at once, on what it is given:
  -- the primitive unfolded), then on the program
  let t ← if sparse then
      `((data_synth% (NumLeanAD.HasVecFwdFDeriv $R $Mstx ($(c.Fu) rewrite_by $cs))) $(c.pt))
    else
      `(NumLeanAD.vecFwdFDeriv $R $Mstx $(c.Fu) $(c.pt))
  let value ← step m!"the program {shortName name} (the synthesis, or a normalization survivor)" do
    if c.lets.isEmpty then
      elabClosedTerm (← `(assuming [NumLean.ToReal $R] [NumLean.LawfulRealModelOps $R] $extra*
        (_ : RCLike $R := NumLeanAD.rclikeOfOps $R) in $t rewrite_by $cs)) none
    else
      let e ← Assuming.elabInContext c.assumed c.lets t (some cs)
      if e.hasMVar then throwError "the term has unresolved metavariables{indentExpr e}"
      pure e
  addDefinition name (c.xs ++ Mb)  value
    s!"The vectorized forward derivative of `{foo}` in `{names}` (`autodiff`): the value and the \
      directional derivatives along a batch of tangents indexed by `M`, a program over the \
      operations classes."
  let VD ← exprToSyntax (← mkLambdaFVars c.named (mkAppN (mkConst name c.lvls) (c.xs ++ Mb)))
  -- the uncurried theorem
  let uncName := foo ++ c.argSuffix ++
    (if sparse then `HasVecFwdFDeriv_sparse_uncurried else `HasVecFwdFDeriv_uncurried)
  let VDu ← c.uncurry VD
  addTheorem uncName (ys ++ Mb)
    (← `(NumLeanAD.HasVecFwdFDeriv $R $Mstx $(c.Fu) $VDu))
    (← c.uncurriedProof ``NumLeanAD.hasVecFwdFDeriv_from_hasVecFwdFDeriv name)
    s!"`{name}` is the vectorized forward derivative of `{foo}` uncurried over `{names}` \
      (`autodiff`)."
  -- the rule: `∀ {V} [..] {VI} [..] [VecTangent R M V VI] (f : V → X) … {f' …} (hf : …) …`
  let i := c.ids
  let n := c.arity
  let VI := mkIdent `VI
  let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  bs := bs.push (← `(bracketedBinder| {$(i.V) : Type}))
  bs := bs.push (← `(bracketedBinder| [NormedAddCommGroup $(i.V)]))
  bs := bs.push (← `(bracketedBinder| [NormedSpace $R $(i.V)]))
  bs := bs.push (← `(bracketedBinder| {$VI : Type}))
  bs := bs.push (← `(bracketedBinder| [NumLeanAD.BatchOps $VI]))
  bs := bs.push (← `(bracketedBinder| [SMul $R $VI]))
  bs := bs.push (← `(bracketedBinder| [NumLeanAD.VecTangent $R $Mstx $(i.V) $VI]))
  for j in [0:n] do
    bs := bs.push (← `(bracketedBinder| ($(i.fs[j]!) : $(i.V) → $(c.types[j]!))))
  let fs' := i.fs'.extract 0 n
  bs := bs.push (← `(bracketedBinder| {$fs'*}))
  for j in [0:n] do
    bs := bs.push (← `(bracketedBinder|
      ($(i.hfs[j]!) : NumLeanAD.HasVecFwdFDeriv $R $Mstx $(i.fs[j]!) $(i.fs'[j]!))))
  let fnBody ← c.fnBody
  let output ← c.fwdOutput VD
  let ruleName := foo ++ c.argSuffix ++
    (if sparse then `HasVecFwdFDeriv_sparse_rule else `HasVecFwdFDeriv_rule)
  addTheorem ruleName (ys ++ Mb)
    (← `(∀ $bs*, NumLeanAD.HasVecFwdFDeriv $R $Mstx $fnBody $output))
    (← c.ruleProof (c.arityLemma ``NumLeanAD.HasVecFwdFDeriv) uncName (ys ++ Mb) 6)
    s!"The `HasVecFwdFDeriv` rule of `{foo}` in `{names}` (`autodiff`): the batch of tangents \
      through `{name}`."
  addRule ruleName ``NumLeanAD.HasVecFwdFDeriv foo
  sealProgram c.req name

/-- The forward program and rule. -/
def Context.generateFwd (c : Context) (ys : Array Expr) : TermElabM Unit := do
  let foo := c.req.foo
  let R := c.R
  let names := c.req.named.toList
  let fwdName := c.prog `fwdDeriv
  let doc := s!"The forward derivative of `{foo}` in `{names}` (`autodiff`): the value and the \
    directional derivative of `{foo}` at the named arguments, a program over the operations classes."
  let uncName := foo ++ c.argSuffix ++ `HasFwdFDeriv_uncurried
  if c.recVar?.isSome then
    c.addRecursive ys fwdName uncName ``NumLeanAD.HasFwdFDeriv ``NumLeanAD.fwdFDeriv
      ``NumLeanAD.hasFwdFDeriv_from_hasFwdFDeriv true doc
  else
    discard <| c.addProgram fwdName ``NumLeanAD.fwdFDeriv doc
    let FDu ← c.uncurry (← c.overNamed fwdName)
    addTheorem uncName ys
      (← `(NumLeanAD.HasFwdFDeriv $R $(c.Fu) $FDu))
      (← c.uncurriedProof ``NumLeanAD.hasFwdFDeriv_from_hasFwdFDeriv fwdName)
      s!"`{fwdName}` is the forward derivative of `{foo}` uncurried over `{names}` (`autodiff`)."
  let FD ← c.overNamed fwdName
  let ruleName := foo ++ c.argSuffix ++ `HasFwdFDeriv_rule
  let ruleStmt ← c.ruleStmt ``NumLeanAD.HasFwdFDeriv (← c.fwdOutput FD)
  addTheorem ruleName ys ruleStmt
    (← c.ruleProof (c.arityLemma ``NumLeanAD.HasFwdFDeriv) uncName ys 2)
    s!"The `HasFwdFDeriv` rule of `{foo}` in `{names}` (`autodiff`): the derivative calls \
      `{fwdName}`."
  addRule ruleName ``NumLeanAD.HasFwdFDeriv foo
  sealProgram c.req fwdName

/-- The binder of `foo` its two equations match as `0` and `n + 1`: the variable of its structural
recursion. -/
def recursionVariable (foo : Name) (xs : Array Expr) : TermElabM Expr := do
  let eqns := (← getEqnsFor? foo).getD #[]
  let fail {α} : TermElabM α := throwError "autodiff: {.ofConstName foo} is recursive, but not by \
    the two equations `0` and `n + 1` of one natural number; other loops are `for_all_fast`, \
    which have their rules"
  unless eqns.size == 2 do fail
  -- per argument of an equation's left side: a numeral `0`, a numeral, of type `Nat`
  let lhsArgs (e : Name) : TermElabM (Array (Bool × Bool × Bool)) := do
    forallTelescope (← inferType (Lean.mkConst e ((← getConstInfo e).levelParams.map mkLevelParam)))
      fun _ b => (b.appFn!.appArg!).getAppArgs.mapM fun a => do
        return (a.nat? == some 0 || a.isConstOf ``Nat.zero, a.nat?.isSome,
          ← isDefEq (← inferType a) (Lean.mkConst ``Nat))
  let a₀ ← lhsArgs eqns[0]!
  let a₁ ← lhsArgs eqns[1]!
  for i in [:min xs.size (min a₀.size a₁.size)] do
    if a₀[i]!.1 && !a₁[i]!.2.1 && a₁[i]!.2.2 then return xs[i]!
  fail

/-- Checks the request against `foo` and generates everything. -/
def elabAutodiffOne (req : Request) : TermElabM Unit := do
  let foo := req.foo
  let info ← getConstInfo foo
  let some info := (match info with | .defnInfo d => some d | _ => none)
    | throwError "autodiff: {.ofConstName foo} is not a definition"
  let isRec ← isRecursiveDefinition foo
  if req.named.isEmpty then throwError "autodiff: no named argument"
  let lvls := info.levelParams.map Level.param
  forallTelescope info.type fun xs W => do
    let userNames ← xs.mapM (·.fvarId!.getUserName)
    -- the named arguments, in binder order
    for n in req.named do
      let some k := userNames.idxOf? n
        | throwError "autodiff: {.ofConstName foo} has no argument `{n}`"
      unless (← xs[k]!.fvarId!.getBinderInfo).isExplicit do
        throwError "autodiff: the argument `{n}` of {.ofConstName foo} is not an explicit binder"
    if req.named.toList.eraseDups.length != req.named.size then
      throwError "autodiff: a named argument is repeated"
    let isNamed (x : Expr) : TermElabM Bool := return req.named.contains (← x.fvarId!.getUserName)
    let named ← xs.filterM isNamed
    let others ← xs.filterM fun x => return !(← isNamed x)
    unless named.size ≤ maxArity do
      throwError "autodiff: {named.size} named arguments; one to {maxArity} are supported (the \
        arity lemmas of `Autodiff/Lemmas.lean`); group further arguments in a pair"
    -- the scalar
    let some inst ← xs.findM? fun x => return (← inferType x).isAppOfArity ``NumLean.RealModelOps 2
      | throwError "autodiff: {.ofConstName foo} has no `[RealModelOps R Rs]` binder"
    let R := (← inferType inst).getArg! 0
    for x in named do
      unless ← isModuleType R (← inferType x) do
        throwError "autodiff: the named argument `{x} : {← inferType x}` is not a module over the \
          scalar `{R}` (`R`, a tensor over `R`, or a product of those)"
    for y in others do
      if (← inferType y).hasAnyFVar (fun f => named.any (·.fvarId! == f)) then
        throwError "autodiff: the binder `{y}` depends on a named argument"
    if W.hasAnyFVar (fun f => named.any (·.fvarId! == f)) then
      throwError "autodiff: the result type depends on a named argument"
    -- the context
    let namedNames ← named.mapM (·.fvarId!.getUserName)
    let argSuffix := Name.mkSimple (namedNames.foldl (fun s n => s ++ n.toString) "arg_")
    let F ← exprToSyntax (← mkLambdaFVars named (mkAppN (mkConst foo lvls) xs))
    let types ← named.mapM fun x => do exprToSyntax (← inferType x)
    let pt ← nestedTuple (← named.mapM exprToSyntax)
    let Rstx ← exprToSyntax R
    let req' : Request := { req with named := namedNames }
    let c : Context := {
      req := req'
      xs := xs
      named := named
      others := others
      R := Rstx
      types := types
      F := F
      Fu := default
      pt := pt
      argSuffix := argSuffix
      lvls := lvls
      W := W }
    let c := { c with Fu := ← c.uncurry F }
    let recVar? ← if isRec then some <$> recursionVariable foo xs else pure none
    let c := { c with recVar? }
    -- the theorems' binders: the remaining binders of `foo`, the lawful tier, the extras
    -- the lawful tier in its component form, which the rule compiler reads (`Rules/Dot.lean`,
    -- E5): a bundled `[LawfulRealModelOps R]` occurs in the rule only under a projection
    let Rs ← exprToSyntax ((← inferType inst).getArg! 1)
    let lawful ← `(bracketedBinder| [NumLean.ToReal $Rstx])
    let lawful' ← `(bracketedBinder| [NumLean.LawfulROps $Rstx])
    let lawful'' ← `(bracketedBinder| [NumLean.LawfulTensorRingOps $Rs $Rstx])
    let lawfulKernel ← `(bracketedBinder| [NumLean.LawfulTensorKernelOps $Rs $Rstx])
    -- TEMPORARY (2026-12-04, Tomáš: hopefully a temporary hack): the explicit `TensorKernelOps`
    -- binders exist because Lean cannot enforce full specialization of kernel-generic code from `main`
    -- (NumLean roadmap node `full-specialization`). Remove this case analysis with it.
    -- `RealModelOps` does not carry the kernel operations: the lawful kernel tier is bound only when
    -- `foo`'s context has `TensorKernelOps Rs R` (a function that maps no kernel, e.g. `x * x`, has
    -- none, and a binder its body does not determine would make the rule unselectable)
    let kernelTy ← elabType (← `(NumLean.TensorKernelOps $Rs $Rstx))
    let kernelBinders := if (← synthInstance? kernelTy).isSome then #[lawfulKernel] else #[]
    elabBinders ((#[lawful, lawful', lawful''] ++ kernelBinders ++ req.extra).map (·.raw)) fun zs => do
      -- one context for every program, statement and proof of the primitive: the scalar's
      -- `RCLike` a let-bound local instance, inlined in what is elaborated under it
      -- (`inlineScalarInsts`), so that an instance problem is solved once (the cache is by local
      -- instances) and the engine's derivations are shared (`DataSynth.withMemo`)
      let instVal ← elabClosedTerm (← `(NumLeanAD.rclikeOfOps $Rstx)) none
      withLetDecl `inst (← inferType instVal) instVal fun instX =>
        withNewLocalInstances #[instX] 0 <| DataSynth.withMemo do
          let c := { c with assumed := zs, lets := #[(instX, instVal)] }
          let ys := others ++ zs
          if req.rev then c.generateRev ys
          if req.fwd then c.generateFwd ys
          if req.vfwd then c.generateVecFwd ys
          if req.svfwd then c.generateVecFwd ys (sparse := true)

/-- The proper non-empty subsets of `xs`, smallest first, each in the order of `xs`. -/
def properSubsets (xs : Array Name) : Array (Array Name) := Id.run do
  let mut subs : Array (Array Name) := #[]
  for mask in [1:(2 ^ xs.size) - 1] do
    subs := subs.push (xs.zipIdx.filterMap fun (x, j) => if (mask >>> j) % 2 == 1 then some x else none)
  return subs.qsort (·.size < ·.size)

/-- The derivatives of `req`, and with `(subsets := true)` those in its proper subsets. `maxHeartbeats`
is per command and the attribute is one command, so each subset gets its own budget, as a separate
`autodiff` would. -/
def elabAutodiff (req : Request) : TermElabM Unit := do
  elabAutodiffOne req
  if req.subsets then
    if ← isRecursiveDefinition req.foo then
      throwError "autodiff: `(subsets := true)` is not supported for a recursive function"
    for named in properSubsets req.named do
      withCurrHeartbeats <| elabAutodiffOne { req with named, subsets := false, isSubset := true }

/-- The boolean of `(key := true)`. -/
def parseBool (key : String) (b : Ident) : CoreM Bool :=
  match b.getId with
  | `true => pure true
  | `false => pure false
  | _ => throwErrorAt b "autodiff: `({key} := true)` or `({key} := false)`"

/-- The options as parsed, the command's and the attribute's. -/
def parseRequest (foo : Name) (args : Array Ident) (opts : Array Syntax) : CoreM (Request × Bool) := do
  let mut req : Request :=
    { foo, named := args.map (·.getId), conv? := none, disch? := none, extra := #[], rev := true,
      fwd := true, tape := false, reducible := false }
  let mut sorrySides := false
  for o in opts do
    match o[0] with
    | `(autodiffConv| (conv := $cs)) => req := { req with conv? := some cs }
    | `(autodiffDisch| (disch := $tac)) => req := { req with disch? := some tac }
    | `(autodiffAssuming| (assuming := $bs*)) => req := { req with extra := bs }
    | `(autodiffRules| (rules := $rs*)) =>
      for r in rs do
        unless r.getId == `rev || r.getId == `fwd || r.getId == `tape || r.getId == `vfwd
            || r.getId == `svfwd do
          throwErrorAt r
            "autodiff: unknown relation `{r.getId}` (`rev`, `fwd`, `tape`, `vfwd` or `svfwd`)"
      let tape := rs.any (·.getId == `tape)
      let vfwd := rs.any (·.getId == `vfwd)
      let svfwd := rs.any (·.getId == `svfwd)
      req := { req with tape, vfwd, svfwd, rev := tape || rs.any (·.getId == `rev),
                        fwd := rs.any (·.getId == `fwd) }
    | `(autodiffReducible| (reducible := $b)) => req := { req with reducible := ← parseBool "reducible" b }
    | `(autodiffUnsafe| (unsafe := $b)) => sorrySides ← parseBool "unsafe" b
    | `(autodiffSubsets| (subsets := $b)) => req := { req with subsets := ← parseBool "subsets" b }
    | _ => throwUnsupportedSyntax
  -- a denominator that is positive whatever the variable, by `scalar_ne_zero`, after the user's tactic
  let disch? ← match req.disch? with
    | some tac => `(Lean.Parser.Tactic.tacticSeq| first | ($tac) | scalar_ne_zero)
    | none => `(Lean.Parser.Tactic.tacticSeq| scalar_ne_zero)
  req := { req with disch? := some disch? }
  return (req, sorrySides)

@[command_elab autodiffCmd] def elabAutodiffCmd : CommandElab := fun stx => do
  match stx with
  | `(autodiff $fooId:ident in $args:ident* $opts:autodiffOpt*) =>
    let foo ← liftCoreM (realizeGlobalConstNoOverloadWithInfo fooId)
    let (req, sorrySides) ← liftCoreM <| parseRequest foo args (opts.map (·.raw))
    withScope (fun sc => if sorrySides then
        { sc with opts := sc.opts.setBool `data_synth.sorrySides true } else sc) do
      liftTermElabM (elabAutodiff req)
  | _ => throwUnsupportedSyntax

/-- `@[autodiff x y]`: differentiate `foo` in its arguments `x` and `y`, once, and reuse the result.

```
@[autodiff x]
def loss {n : Nat} (A : R^[n, n]) (x : R^[n]) : R := (A *ᵥ x).dot x

def gradient {n : Nat} (A : R^[n, n]) (x : R^[n]) : R^[n] := (loss.revDeriv A x).2 1
```

What it generates, for `foo … (x : X) (y : Y) … : W` (here with `x y` named):

* **Programs** with exactly `foo`'s arguments, which run at `Float64`:
  `foo.revDeriv … : W × (W → X × Y)`, the value and the pullback (reverse mode), and
  `foo.fwdDeriv … : X × Y → W × W`, the value and the tangent (forward mode). With one named
  argument also `foo.revDerivUpdate`, whose pullback adds into a given cotangent in place
  (`dx ↦ dx + J† dw`), which a loop calling `foo` uses to accumulate without allocating.
* **Theorems** that the programs are the derivatives of `foo` (at a lawful real scalar).
* **Rules** for the AD engine, so that any program calling `foo` is differentiated by calling
  `foo.revDeriv` instead of differentiating `foo`'s body again.

Named arguments must be explicit binders whose types are vector spaces over the scalar `R`
(`R`, tensors `R^[…]`, products of them); one to four of them. All other arguments are held
fixed (data, sizes, indices). A function defined by structural recursion on a natural number
(`| 0, … | n + 1, …`) is differentiated level by level, proved by induction.

Options, in any order: `(conv := …)` how to unfold `foo`, `(disch := …)` a tactic for side
conditions, `(assuming := …)` hypotheses for them, `(rules := rev fwd tape)` which modes,
`(reducible := true)` keep the programs unfoldable, `(unsafe := true)` allow `sorry` side
conditions, `(subsets := true)` also the derivatives in the subsets of the named arguments. Each
option has its own documentation.

Errors name the step that failed: synthesizing the program (with the engine's message: which rule
did not apply to which subterm), a side condition, the correctness theorem, or the rule. -/
syntax (name := «autodiff») "autodiff " ident+ (autodiffOpt)* : attr

initialize registerBuiltinAttribute {
  name := `«autodiff»
  descr := "Makes the definition an AD primitive: its derivative programs and rules (`autodiff`)."
  applicationTime := .afterCompilation
  add := fun foo stx kind => do
    unless kind == .global do throwError "@[autodiff]: only global"
    match stx with
    | `(attr| autodiff $args:ident* $opts:autodiffOpt*) =>
      let (req, sorrySides) ← parseRequest foo args (opts.map (·.raw))
      withOptions (fun o => if sorrySides then o.setBool `data_synth.sorrySides true else o) do
        -- not exported, as under the command: the programs' bodies stay in their module
        withoutExporting (Term.TermElabM.run' (elabAutodiff req)).run'
    | _ => throwUnsupportedSyntax
}

end NumLeanAD.Autodiff
