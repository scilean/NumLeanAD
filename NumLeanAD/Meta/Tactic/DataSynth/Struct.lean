/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean

/-!
# `@[data_synth_struct]`: the structures the engine sees through

A registered structure is transparent to the engine, as `Prod` is. In the emitter a constructor
application is a virtual value (no binding, its fields values of their own) and a projection of one
is the field (`Emit.Value.ctor`); a projection of the numeral `0` is the field's `0`; in the node
machinery a projection is a step of a projection chain of the engine's variable (`Fwd.Node.chain`),
so that a `simple` rule on a field applies at the field and its pullback updates that field of the
cotangent in place, through the lemmas found by name:

* `<rel>.restrict.<proj>`, the restriction of relation `rel` to the field (`R K g g' →
  R K (fun s => g s.f) …`; `HasRevFDerivUpdate.restrict` from a `Decomposition`);
* `NumLeanAD.Lens.step.<proj>`, the lens of a part of the field as a part of the structure
  (`Lens.comp` from a `Decomposition`).

Registration is an opt-in: a structure with proofs among its fields (`Fin`, `Subtype`) or one that
is a value with an invariant of its own (`Tensor`) must stay opaque. The engine's own tuples (the
context of a `let` chain, the packed `(x, acc)` of a fold, a node's `(y, D)`) are `Prod`s whatever is
registered. `derive_ad_structure` registers what it generates.

Rejected at registration: a class, an inductive that is not a structure, a field whose type depends
on an earlier field or is a proposition.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta

/-- What the engine needs of a registered structure. `fieldTypes` are over the structure's
parameters as loose bound variables (`instantiateRev`) and its level parameters. -/
structure StructInfo where
  name : Name
  ctor : Name
  levelParams : List Name
  numParams : Nat
  projs : Array Name
  fieldTypes : Array Expr
  deriving Inhabited

namespace StructInfo

def numFields (i : StructInfo) : Nat := i.projs.size

/-- The type of the field `j` at the levels `ls` and the parameters `params`. -/
def fieldType (i : StructInfo) (j : Nat) (ls : List Level) (params : Array Expr) : Expr :=
  (i.fieldTypes[j]!.instantiateLevelParams i.levelParams ls).instantiateRev params

end StructInfo

/-- The registered structures, by each of their names. -/
structure StructTable where
  structs : NameMap StructInfo := {}
  ctors : NameMap StructInfo := {}
  /-- A projection function: its structure and field. -/
  projs : NameMap (StructInfo × Nat) := {}
  deriving Inhabited

namespace StructTable

def add (t : StructTable) (i : StructInfo) : StructTable :=
  { structs := t.structs.insert i.name i
    ctors := t.ctors.insert i.ctor i
    projs := (i.projs.zipIdx).foldl (fun m (p, j) => m.insert p (i, j)) t.projs }

/-- The structure of a saturated constructor application `S.mk params fields`. -/
def ctorApp? (t : StructTable) (e : Expr) : Option StructInfo :=
  match e.getAppFn with
  | .const c _ =>
    match t.ctors.find? c with
    | some i => if e.getAppNumArgs == i.numParams + i.numFields then some i else none
    | none => none
  | _ => none

/-- The field and the structure value of a projection of a registered structure:
`S.f params p` or `.proj S j p`. -/
def projOf? (t : StructTable) (e : Expr) : Option (Nat × Expr) :=
  match e with
  | .proj s j p => if t.structs.contains s then some (j, p) else none
  | .app _ p =>
    match e.getAppFn with
    | .const c _ =>
      match t.projs.find? c with
      | some (i, j) => if e.getAppNumArgs == i.numParams + 1 then some (j, p) else none
      | none => none
    | _ => none
  | _ => none

/-- The type of the field of the projection function `proj` of a value of type `T`. -/
def fieldTypeOf? (t : StructTable) (proj : Name) (T : Expr) : Option Expr :=
  match t.projs.find? proj, T.getAppFn with
  | some (i, j), .const _ ls => some (i.fieldType j ls T.getAppArgs)
  | _, _ => none

end StructTable

initialize structExt : SimplePersistentEnvExtension StructInfo StructTable ←
  registerSimplePersistentEnvExtension {
    addEntryFn := StructTable.add
    addImportedFn := fun es => es.foldl (fun t a => a.foldl StructTable.add t) {} }

def getStructTable : CoreM StructTable := return structExt.getState (← getEnv)

/-- The name of the lemma `base.<proj>` (`<rel>.restrict`, `Lens.step`): the projection's user-facing
name under `base`, a structure private to a `module` file included. -/
def structLemmaName (base proj : Name) : Name :=
  base ++ (privateToUserName? proj).getD proj

/-- The lemma `base.<proj>` in the environment: public, or private to the current module. -/
def findStructLemma? (base proj : Name) : CoreM (Option Name) := do
  let env ← getEnv
  let n := structLemmaName base proj
  if env.contains n then return some n
  let p := mkPrivateName env n
  return if env.contains p then some p else none

/-- `StructInfo` of the structure `n`, or an error saying why it cannot be registered. -/
def structInfoOf (n : Name) : MetaM StructInfo := do
  let env ← getEnv
  unless isStructure env n do throwError "data_synth_struct: {n} is not a structure"
  if isClass env n then throwError "data_synth_struct: {n} is a class"
  let some (.inductInfo ind) := env.find? n | throwError "data_synth_struct: {n} is not inductive"
  let ctor := (getStructureCtor env n).name
  let projs := (getStructureFields env n).map fun f =>
    (getProjFnForField? env n f).getD .anonymous
  if projs.any (· == .anonymous) then throwError "data_synth_struct: {n}: a field has no projection"
  let fieldTypes ← forallBoundedTelescope (← getConstInfo ctor).type (some ind.numParams)
    fun ps b => forallTelescope b fun fs _ => do
      fs.mapM fun f => do
        let ty ← inferType f
        if ty.hasAnyFVar (fs.contains <| .fvar ·) then
          throwError "data_synth_struct: {n}: the type of a field depends on another field"
        if ← isProp ty then
          throwError "data_synth_struct: {n}: a field is a proof"
        return ty.abstract ps
  return { name := n, ctor, levelParams := ind.levelParams, numParams := ind.numParams,
           projs, fieldTypes }

/-- `@[data_synth_struct]`: the engine sees through this structure (the module doc). -/
initialize registerBuiltinAttribute {
  name := `data_synth_struct
  descr := "the data_synth engine sees through this structure, as it does `Prod`"
  add := fun n _ kind => do
    unless kind == .global do throwError "data_synth_struct: must be global"
    let i ← (structInfoOf n).run'
    modifyEnv (structExt.addEntry · i)
}

end NumLeanAD.DataSynth
