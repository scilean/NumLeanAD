/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanAD.Meta.Tactic.DataSynth.Close

/-!
# `closeTelescope`: dependent domains, lets, offsets, sharing and linear time
-/

open Lean Meta NumLeanAD.DataSynth

meta section

/-- Closes the local declarations `xs` over `body`, checks that the result is maximally shared and
`==` to `Meta.mkLambdaFVars` (that keeps the unused lets unless `dropUnused`), and returns it. -/
def closeCheck (xs : Array Expr) (body : Expr) (dropUnused := false) : MetaM Expr :=
    Sym.SymM.run do
  let bs ← xs.mapM fun x => do
    let d ← x.fvarId!.getDecl
    let type ← Sym.shareCommon d.type
    let value? ← d.value?.mapM Sym.shareCommon
    return { fvarId := d.fvarId, name := d.userName, type, value?, bi := d.binderInfo : Binder }
  let r ← closeTelescope bs (← Sym.shareCommon body) (dropUnused := dropUnused)
  r.checkMaxShared "closeTelescope"
  let expected ← mkLambdaFVars xs body (usedLetOnly := dropUnused) (generalizeNondepLet := false)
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

-- (ii') `dropUnused`
#eval show MetaM Unit from do
  let N := mkConst ``Nat
  let add := fun a b => mkApp2 (mkConst ``Nat.add) a b
  withLocalDeclD `x N fun x => do
  withLetDecl `y N (add x x) fun y => do
  let fv := Expr.lam `w N (add (.bvar 0) y) .default
  withLetDecl `f (← mkArrow N N) fv fun f => do
  withLetDecl `u N (mkConst ``Nat.zero) fun u => do
  withLocalDeclD `h (← mkEq x y) fun h => do
  withLetDecl `z N (mkApp f (add y x)) fun z => do
    -- the unused `u` disappears
    let r ← closeCheck #[x, y, f, u, h, z] (add z (mkApp f z)) (dropUnused := true)
    unless kinds r == ["lam", "let", "let", "lam", "let"] do throwError "{kinds r}"
    -- `y` is used only in the type of the kept `h` and the value of `f`
    let r ← closeCheck #[x, y, h] h (dropUnused := true)
    unless kinds r == ["lam", "let", "lam"] do throwError "{kinds r}"
    -- a let used only by a dead let disappears with it
    let r ← closeCheck #[x, y, u, z] x (dropUnused := true)
    unless kinds r == ["lam"] do throwError "{kinds r}"
    -- an unused lambda binder stays, an unused let does not
    let r ← closeCheck #[x, h, y, u] x (dropUnused := true)
    unless kinds r == ["lam", "lam"] do throwError "{kinds r}"
    -- `start`: a dead binder before it stays, one after it goes
    let r ← Sym.SymM.run do
      let bs ← #[x, u, y, f, z].mapM fun x => do
        let d ← x.fvarId!.getDecl
        return { fvarId := d.fvarId, name := d.userName, type := ← Sym.shareCommon d.type,
                 value? := ← d.value?.mapM Sym.shareCommon : Binder }
      closeTelescope bs (← Sym.shareCommon (add y y)) 2 (dropUnused := true)
    unless r == .letE `y N (add (.bvar 1) (.bvar 1)) (add (.bvar 0) (.bvar 0)) false do
      throwError "start, dropUnused:{indentExpr r}"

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

-- (v) a proof telescope is split: the lets the statement of its body depends on come first, the
-- others (the proofs, the data the statement does not mention) in an inner block `@id T …`; the
-- type is the one of the telescope in its order, and a body that is no let-bound proof of the
-- telescope splits nothing
#eval show MetaM Unit from do
  let N := mkConst ``Nat
  let add := fun a b => mkApp2 (mkConst ``Nat.add) a b
  let eq := fun a b => mkApp3 (mkConst ``Eq [1]) N a b
  let rfl := fun a => mkApp2 (mkConst ``Eq.refl [1]) N a
  withLocalDeclD `x N fun x => do
  withLetDecl `y N (add x x) fun y => do
  withLetDecl `e (eq y (add x x)) (rfl y) fun e => do
  withLetDecl `d N (add y x) fun d => do
  withLetDecl `z N (add y y) fun z => do
  withLetDecl `e' (eq z (add y y)) (rfl z) fun e' => do
    let bs : Array Binder := #[
      { fvarId := x.fvarId!, name := `x, type := N },
      { fvarId := y.fvarId!, name := `y, type := N, value? := some (add x x) },
      { fvarId := e.fvarId!, name := `e, type := eq y (add x x), value? := some (rfl y) },
      { fvarId := d.fvarId!, name := `d, type := N, value? := some (add y x) },
      { fvarId := z.fvarId!, name := `z, type := N, value? := some (add y y) },
      { fvarId := e'.fvarId!, name := `e', type := eq z (add y y), value? := some (rfl z) }]
    let plain ← Sym.SymM.run (closeTelescope bs e' (share := false))
    let r ← Sym.SymM.run (closeTelescope bs e' (share := false) (split := true))
    Meta.check r
    -- under `x y z`: `x = #2`, `y = #1`, `z = #0`
    let inner :=
      Expr.letE `e (eq (.bvar 1) (add (.bvar 2) (.bvar 2))) (rfl (.bvar 1))
        (.letE `d N (add (.bvar 2) (.bvar 3))
          (.letE `e' (eq (.bvar 2) (add (.bvar 3) (.bvar 3))) (rfl (.bvar 2)) (.bvar 0) false)
          false) false
    let expected := Expr.lam `x N
      (.letE `y N (add (.bvar 0) (.bvar 0))
        (.letE `z N (add (.bvar 0) (.bvar 0))
          (mkApp2 (mkConst ``id [0]) (eq (.bvar 0) (add (.bvar 1) (.bvar 1))) inner) false)
        false) .default
    unless r == expected do throwError "split:{indentExpr r}\nis not{indentExpr expected}"
    unless ← isDefEq (← inferType r) (← inferType plain) do throwError "split: another type"
    -- nothing dead in the statement, a body that is data, a lambda binder after a let
    unless (← Sym.SymM.run (closeTelescope (bs.extract 0 2) y (share := false) (split := true)))
        == (← Sym.SymM.run (closeTelescope (bs.extract 0 2) y (share := false))) do
      throwError "split: a telescope of data"
    unless (← Sym.SymM.run (closeTelescope bs (add z z) (share := false) (split := true)))
        == (← Sym.SymM.run (closeTelescope bs (add z z) (share := false))) do
      throwError "split: a body that is no variable"
    let bs' := bs.set! 3 { fvarId := d.fvarId!, name := `d, type := N }
    unless (← Sym.SymM.run (closeTelescope bs' e' (share := false) (split := true)))
        == (← Sym.SymM.run (closeTelescope bs' e' (share := false))) do
      throwError "split: a lambda binder after a let"

-- (iv) a chain of lets, each value using the previous two, closes in linear time; with
-- `dropUnused` the same if all are live, and if the body is the first variable (one let survives)
def closeChain (n : Nat) (dropUnused := false) (first := false) : MetaM Float := Sym.SymM.run do
  let N ← Sym.shareCommon (mkConst ``Nat)
  let ids := (Array.range n).map fun i => FVarId.mk (.num `y i)
  let bs ← (Array.range n).mapM fun i => do
    let v := match i with
      | 0 => mkConst ``Nat.zero
      | 1 => mkApp (mkConst ``Nat.succ) (.fvar ids[0]!)
      | _ => mkApp2 (mkConst ``Nat.add) (.fvar ids[i-1]!) (.fvar ids[i-2]!)
    return ({ fvarId := ids[i]!, name := `y, type := N, value? := some (← Sym.shareCommon v) } :
      Binder)
  let body ← Sym.shareCommon (.fvar ids[if first then 0 else n-1]!)
  let t0 ← IO.monoNanosNow
  let r ← closeTelescope bs body (dropUnused := dropUnused)
  let t1 ← IO.monoNanosNow
  let mut e := r
  let mut lets := 0
  while e.isLet do lets := lets + 1; e := e.letBody!
  unless lets == (if first then 1 else n) && e == .bvar 0 do
    throwError "chain of {n}: {lets} lets, body {e}"
  return (t1 - t0).toFloat / 1e6

#eval show MetaM Unit from do
  for (drop, first) in [(false, false), (true, false), (true, true)] do
    -- the best of three runs, so that a busy machine does not look like a superlinear one
    let mut t8 := 1e9
    let mut t16 := 1e9
    for _ in [0:3] do
      t8 := min t8 (← closeChain 8000 drop first)
      t16 := min t16 (← closeChain 16000 drop first)
    unless t8 < 1000 do throwError "8000 lets took {t8} ms"
    unless t16 < 4 * max t8 20 do throwError "16000 lets took {t16} ms, 8000 took {t8} ms"

end
