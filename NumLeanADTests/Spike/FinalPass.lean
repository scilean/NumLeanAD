module

public meta import Lean
public meta import NumLeanAD
public meta import NumLeanADTests.Bench.Harness

/-!
# Spike: one final simplification pass (the second candidate of Phase 3's two-tier paragraph)

`synth goal` runs the Phase 2 engine, then rounds on its output `f₀` inside one `SymM.run`: every
`let` of the current `fₖ` becomes a `have` (so that `Sym.Simp.simpLet` processes the telescope in
parallel form), `Sym.simp` rewrites with the `data_synth_simp` set, and the result is normalized
definitionally again (`normalizeFun`: bindings that became atoms are inlined, dead ones dropped).
A round that fires may expose new zeros, so rounds repeat until `Sym.simp` changes nothing; they are
bounded by the number of bindings of `f₀` plus 2. The equation `H : f₀ = fₖ` chains the rounds' proofs
with `Eq.trans`, typed at the normalized term (the normalization step is a zeta/atom reduction, so
the kernel's definitional check stands for `Eq.refl`), and the result is
`Eq.mp (congrArg goal H) proof`. The returned count is the number of rounds that changed the term.
-/

public meta section

namespace NumLeanADTests.Spike.FinalPass

open Lean Meta NumLeanAD NumLeanAD.DataSynth

/-- Every `let` of `e` as a `have`. -/
partial def toHave (e : Expr) : Expr :=
  e.replace fun
    | .letE n t v b false => some (.letE n (toHave t) (toHave v) (toHave b) true)
    | _ => none

/-- `(f', proof, rounds)`, `proof : goal f'`, for `goal = @R K _ X _ _ Y _ _ f`. -/
def synth (goal : Expr) : MetaM (Expr × Expr × Nat) := do
  let r ← synthFwd goal
  let .forallE _ ty _ _ ← whnf (← inferType goal) | throwError "not a goal{indentExpr goal}"
  let u ← getLevel ty
  let thms ← DataSynth.getSimpTheorems
  let bound := Bench.countLets r.out + 2
  let (f, H, rounds) ← Sym.SymM.run do
    let mut f := r.out
    let mut H? : Option Expr := none
    let mut rounds := 0
    repeat
      match ← Sym.simp (← Sym.shareCommon (toHave f)) { post := thms.rewrite } with
      | .rfl .. => break
      | .step e' h .. =>
        if rounds == bound then throwError "spike-final: more than {bound} rounds"
        rounds := rounds + 1
        let (f₂, _) ← normalizeFun e' (← mkFreshId)
        H? := some <| match H? with
          | none => h
          | some H => mkApp6 (mkConst ``Eq.trans [u]) ty r.out f f₂ H h
        f := f₂
    return (f, H?, rounds)
  let some H := H | return (r.out, r.proof, 0)
  let eq := mkAppN (mkConst ``congrArg [u, 1]) #[ty, mkSort 0, r.out, f, goal, H]
  return (f, mkAppN (mkConst ``Eq.mp [0]) #[mkApp goal r.out, mkApp goal f, eq, r.proof], rounds)

end NumLeanADTests.Spike.FinalPass
