module

import NumLeanAD
meta import NumLeanAD.Tactic.DataSynth.Close

/-!
# `closeTelescope`: dependent domains, lets, offsets, sharing and linear time
-/

open Lean Meta NumLeanAD.DataSynth

meta section

/-- Closes the local declarations `xs` over `body`, checks that the result is maximally shared and
`==` to `Meta.mkLambdaFVars` that keeps the lets, and returns it. -/
def closeCheck (xs : Array Expr) (body : Expr) : MetaM Expr := Sym.SymM.run do
  let bs ← xs.mapM fun x => do
    let d ← x.fvarId!.getDecl
    let type ← Sym.shareCommon d.type
    let value? ← d.value?.mapM Sym.shareCommon
    return { fvarId := d.fvarId, name := d.userName, type, value?, bi := d.binderInfo : Binder }
  let r ← closeTelescope bs (← Sym.shareCommon body)
  r.checkMaxShared "closeTelescope"
  let expected ← mkLambdaFVars xs body (usedLetOnly := false) (generalizeNondepLet := false)
  unless r == expected do throwError "closeTelescope:{indentExpr r}\nis not{indentExpr expected}"
  return r

/-- `lam`/`let` of the telescope `e`, in order. -/
partial def kinds : Expr → List String
  | .lam _ _ b _ => "lam" :: kinds b
  | .letE _ _ _ b _ => "let" :: kinds b
  | _ => []

-- (i) the dependent-domain probe: `fun (α : Type) (x : α) => x`
#eval show MetaM Unit from do
  withLocalDeclD `α (mkSort 1) fun α => withLocalDeclD `x α fun x => do
    let r ← closeCheck #[α, x] x
    unless r == .lam `α (mkSort 1) (.lam `x (.bvar 0) (.bvar 0) .default) .default do
      throwError "{r}"

-- (ii) lets, values with binders, a dependent hypothesis and an unused let
#eval show MetaM Unit from do
  let N := mkConst ``Nat
  let add := fun a b => mkApp2 (mkConst ``Nat.add) a b
  withLocalDeclD `x N fun x => do
  withLetDecl `y N (add x x) fun y => do
  -- the value has a binder, under which `y` has offset 1
  let fv := Expr.lam `w N (add (.bvar 0) y) .default
  withLetDecl `f (← mkArrow N N) fv fun f => do
  withLetDecl `u N (mkConst ``Nat.zero) fun u => do
  withLocalDeclD `h (← mkEq x y) fun h => do
  withLetDecl `z N (mkApp f (add y x)) fun z => do
    let r ← closeCheck #[x, y, f, u, h, z] (add z (mkApp f z))
    unless kinds r == ["lam", "let", "let", "let", "lam", "let"] do throwError "{kinds r}"
    -- a prefix and the order of the declarations
    let r ← closeCheck #[x, y, z] (add z y)
    unless kinds r == ["lam", "let", "let"] do throwError "{kinds r}"
    -- `start`: the telescope of `z` alone, as a term under `x`, `y`
    let r ← Sym.SymM.run do
      let bs ← #[x, y, z].mapM fun x => do
        let d ← x.fvarId!.getDecl
        return { fvarId := d.fvarId, name := d.userName, type := ← Sym.shareCommon d.type,
                 value? := ← d.value?.mapM Sym.shareCommon : Binder }
      closeTelescope bs (← Sym.shareCommon (add z y)) 2
    unless r == .letE `z N (mkApp f (add (.bvar 0) (.bvar 1))) (add (.bvar 0) (.bvar 1)) false do
      throwError "start:{indentExpr r}"

-- (iii) serial names: the dense path; a variable of another base, with a serial that is also a
-- binder's, and a `_uniq` one stay free
#eval show MetaM Unit from do
  let N := mkConst ``Nat
  let add := fun a b => mkApp2 (mkConst ``Nat.add) a b
  withLocalDeclD `c N fun c => do
    let ids := (Array.range 3).map fun i => FVarId.mk (.num `y i)
    let foreign : Expr := .fvar ⟨.num `z 1⟩
    let ids := ids.set! 1 ⟨.num `y 3⟩  -- a serial equal to the number of binders
    let bs : Array Binder := #[
      { fvarId := ids[0]!, name := `y, type := N, value? := some (add c foreign) },
      { fvarId := ids[1]!, name := `y, type := N },
      { fvarId := ids[2]!, name := `y, type := N, value? := some (add (.fvar ids[1]!) (.fvar ids[0]!)) }]
    let r ← Sym.SymM.run do closeTelescope bs (add (.fvar ids[2]!) foreign)
    let expected : Expr := .letE `y N (add c foreign) (.lam `y N
      (.letE `y N (add (.bvar 0) (.bvar 1)) (add (.bvar 0) foreign) false) .default) false
    unless r == expected do throwError "serial names:{indentExpr r}\nis not{indentExpr expected}"

-- (iv) a chain of lets, each value using the previous two, closes in linear time
def closeChain (n : Nat) : MetaM Float := Sym.SymM.run do
  let N ← Sym.shareCommon (mkConst ``Nat)
  let ids := (Array.range n).map fun i => FVarId.mk (.num `y i)
  let bs ← (Array.range n).mapM fun i => do
    let v := match i with
      | 0 => mkConst ``Nat.zero
      | 1 => mkApp (mkConst ``Nat.succ) (.fvar ids[0]!)
      | _ => mkApp2 (mkConst ``Nat.add) (.fvar ids[i-1]!) (.fvar ids[i-2]!)
    return ({ fvarId := ids[i]!, name := `y, type := N, value? := some (← Sym.shareCommon v) } :
      Binder)
  let body ← Sym.shareCommon (.fvar ids[n-1]!)
  let t0 ← IO.monoNanosNow
  let r ← closeTelescope bs body
  let t1 ← IO.monoNanosNow
  let mut e := r
  let mut lets := 0
  while e.isLet do lets := lets + 1; e := e.letBody!
  unless lets == n && e == .bvar 0 do throwError "chain of {n}: {lets} lets, body {e}"
  return (t1 - t0).toFloat / 1e6

#eval show MetaM Unit from do
  let t8 ← closeChain 8000
  let t16 ← closeChain 16000
  unless t8 < 1000 do throwError "8000 lets took {t8} ms"
  unless t16 < 4 * max t8 20 do throwError "16000 lets took {t16} ms, 8000 took {t8} ms"

end
