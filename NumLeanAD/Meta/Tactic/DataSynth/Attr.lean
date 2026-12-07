/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Rule

/-!
# `@[data_synth]`: relations and rules

`@[data_synth out f' in f] structure R …` registers the relation `R` (one output argument, the
function argument, both last). `@[data_synth (prio)?] theorem …` on a theorem whose conclusion is a
registered relation compiles the rule once, here (`compileRule`), and stores it. A relation keeps
its lambda rules (`id`, `const`, `comp`, `letE`, `pi`, `proj`, `conv`) and its `fn`/`simple` rules by head constant, each
list ordered by priority (higher first), then by the number of function arguments (fewer first),
then by declaration order. Rules of kind `other` are kept apart and never selected.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta

/-- The rules of one relation. -/
structure RelRules where
  /-- `id`, `const`, `comp`, `letE`, `pi`, `proj` and `conv` rules. -/
  lambda : Array Rule := #[]
  /-- `fn` and `simple` rules by head constant. -/
  fn : NameMap (Array Rule) := {}
  other : Array Rule := #[]
  deriving Inhabited

structure DataSynthState where
  decls : NameMap RelDecl := {}
  rules : NameMap RelRules := {}
  deriving Inhabited

inductive Entry where
  | decl (d : RelDecl)
  | rule (r : Rule)
  deriving Inhabited

/-- Inserts `r` before the first rule that it precedes: higher priority, then fewer function
arguments; equal rules keep the declaration order. -/
def insertRule (rs : Array Rule) (r : Rule) : Array Rule :=
  let before (s : Rule) := s.prio < r.prio || (s.prio == r.prio && s.numSlots > r.numSlots)
  match rs.findIdx? before with
  | some i => rs.insertIdx! i r
  | none => rs.push r

def DataSynthState.add (s : DataSynthState) : Entry → DataSynthState
  | .decl d => { s with decls := s.decls.insert d.name d }
  | .rule r =>
    let rs := (s.rules.find? r.relName).getD {}
    let rs := match r.kind with
      | .fn | .simple =>
        { rs with fn := rs.fn.insert r.head (insertRule ((rs.fn.find? r.head).getD #[]) r) }
      | .other => { rs with other := rs.other.push r }
      | _ => { rs with lambda := insertRule rs.lambda r }
    { s with rules := s.rules.insert r.relName rs }

initialize dataSynthExt : SimpleScopedEnvExtension Entry DataSynthState ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := {}
    addEntry := DataSynthState.add
  }

def getRelDecl? (n : Name) : CoreM (Option RelDecl) :=
  return (dataSynthExt.getState (← getEnv)).decls.find? n

/-- The `fn` and `simple` rules of `rel` for the body head `head`, in selection order. -/
def getRules (rel head : Name) : CoreM (Array Rule) :=
  return ((dataSynthExt.getState (← getEnv)).rules.find? rel >>= (·.fn.find? head)).getD #[]

/-- The first rule of the lambda kind `kind` (`id`, `const`, `comp`, `letE`, `pi` or `proj`) of `rel`. -/
def getLambdaRule? (rel : Name) (kind : RuleKind) : CoreM (Option Rule) :=
  return ((dataSynthExt.getState (← getEnv)).rules.find? rel).bind
    (·.lambda.find? (·.kind == kind))

/-- The conversion rule of the relation `to` whose premise is of the relation `from`
(`HasRevFDerivUpdate.toHasRevFDeriv` for `to = HasRevFDeriv`). -/
def getConvRule? («from» to : Name) : CoreM (Option Rule) :=
  return ((dataSynthExt.getState (← getEnv)).rules.find? to).bind
    (·.lambda.find? fun r => r.kind == .conv && r.slotRels == #[«from»])

/-- Registers the relation `declName` with the output argument `outs` and the function `fn`. -/
def addRelDecl (declName : Name) (outs : Array Name) (fn : Option Name)
    (attrKind : AttributeKind) : MetaM Unit := do
  let info ← getConstInfo declName
  forallTelescope info.type fun xs _ => do
    let names ← xs.mapM (·.fvarId!.getUserName)
    let some fnName := fn
      | throwError "data_synth: {.ofConstName declName} needs the function argument: \
          `@[data_synth out f' in f]`"
    unless outs.size == 1 do
      throwError "data_synth: {.ofConstName declName} needs exactly one output argument: \
        `@[data_synth out f' in f]`"
    let idx (n : Name) : MetaM Nat := do
      let some i := names.idxOf? n
        | throwError "data_synth: {.ofConstName declName} has no argument {n}"
      pure i
    let (fnArg, outArg) := (← idx fnName, ← idx outs[0]!)
    dataSynthExt.add (.decl { name := declName, nargs := xs.size, fnArg, outArg }) attrKind

/-- Compiles the theorem `declName` as a rule of the relation of its conclusion. -/
def addRule (declName : Name) (prio : Nat) (attrKind : AttributeKind) : MetaM Unit := do
  let info ← getConstInfo declName
  let rel? ← forallTelescope info.type fun _ concl => do
    match concl.getAppFn.constName? with
    | some n => getRelDecl? n
    | none => pure none
  let some rel := rel?
    | throwError "data_synth: {.ofConstName declName} is neither a relation (its type does not \
        end in a sort) nor a theorem whose conclusion is a registered relation"
  let decls := (dataSynthExt.getState (← getEnv)).decls
  dataSynthExt.add (.rule (← compileRule rel declName prio decls.find?)) attrKind

/-- `@[data_synth]`: register a derivative rule (on a theorem) or a relation (on a structure).

**On a theorem**: the theorem becomes a rule of the AD engine (`data_synth`, `revFDeriv_simproc`,
`@[autodiff]`). It must conclude a registered relation about a function built from one operation,
with premises for the pieces, e.g. the rule of a product

```
@[data_synth]
theorem HMul.hMul.arg_a0a1.HasRevFDeriv_rule (f g : X → ℝ) (hf : HasRevFDeriv ℝ f f')
    (hg : HasRevFDeriv ℝ g g') :
    HasRevFDeriv ℝ (fun x => f x * g x) (fun x => … f' … g' …)
```

The rule is compiled once, here: its kind (`comp`, `let`, a function of the variable, …) and the
pattern of the function. An error at this point says why the engine could never use it. Rules are
tried by priority, `@[data_synth 1100]` (higher first, default 1000), then fewer function
arguments first, then declaration order.

**On a structure**: `@[data_synth out f' in f] structure R …` registers `R` as a relation whose
argument `f` is the function and `f'` the output to compute (both must be the last two
arguments), as `HasRevFDeriv K f f'`. This is how the engine knows which argument to fill. -/
syntax (name := data_synth) "data_synth" (ppSpace prio)? (" out " ident+)? (" in " ident)? : attr

initialize registerBuiltinAttribute {
  name := `data_synth
  descr := "a derivative rule of the AD engine (on a theorem), or a relation it computes (on a \
    structure: `out f' in f`)"
  applicationTime := .afterCompilation
  add := fun declName stx attrKind => discard <| MetaM.run do
    let info ← getConstInfo declName
    let isSort ← forallTelescope info.type fun _ b => pure b.isSort
    if isSort then
      let outs := stx[2][1].getArgs.map (·.getId)
      addRelDecl declName outs (if stx[3].isNone then none else some stx[3][1].getId) attrKind
    else
      addRule declName (← getAttrParamOptPrio stx[1]) attrKind
  erase := fun _ => throwError "can't remove `data_synth` attribute (not implemented yet)"
}

end NumLeanAD.DataSynth
