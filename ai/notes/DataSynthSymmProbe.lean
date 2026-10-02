/-
Investigation probes for the installed Lean 4.34.1 SymM implementation.

Run from the repository root:
  lean +leanprover/lean4:v4.34.1 ai/notes/DataSynthSymmProbe.lean

These assertions record observed API behavior, including limitations. They are
not a specification of the proposed data_synth implementation. In particular,
the final probe deliberately detects a dependent-binder closure problem in the
installed version; revisiting that assertion is appropriate after a Lean fix.
-/
import Lean
import Lean.Meta.Sym

open Lean Meta Elab Command
namespace DataSynthSymmProbe

abbrev AliasNat := Nat

structure Rel (f out : Nat → Nat) : Prop where
  eqn : f = out

theorem relLet (g : Nat → Nat) :
    Rel (fun x => Nat.add (g x) (g x))
      (fun x => let y := g x; Nat.add y y) := ⟨rfl⟩

theorem eqLet (g : Nat → Nat) :
    (fun x => Nat.add (g x) (g x)) =
      (fun x => let y := g x; Nat.add y y) := rfl

theorem relOther (g : Nat → Nat) :
    Rel (fun x => Nat.mul (g x) (g x))
      (fun x => Nat.mul (g x) (g x)) := ⟨rfl⟩

class Missing (α : Type) where
  value : α

theorem needsInstance (n : Nat) [Missing Nat] : Nat.succ n = Nat.succ n := rfl

def hasLet (e : Expr) : Bool := (e.find? Expr.isLet).isSome

def ensure (ok : Bool) (label : String) : MetaM Unit := do
  unless ok do throwError "probe failed: {label}"
  logInfo m!"PASS {label}"

run_elab do
  let raw := (← getConstInfo ``relLet).type
  ensure (hasLet raw) "raw relation theorem retains output let"
  let pattern ← Sym.mkPatternFromDecl ``relLet
  ensure (!hasLet pattern.pattern) "standard relation pattern zeta-reduces output let"
  let (patternLhsOnly, _) ← Sym.mkPatternFromDeclWithKey ``relLet
    (fun e => pure (e, ())) (zetaReduceLHSOnly := true)
  ensure (!hasLet patternLhsOnly.pattern) "LHS-only option still zeta-reduces arbitrary relation output"
  let (_, rhs) ← Sym.mkEqPatternFromDecl ``eqLet
  ensure (hasLet rhs) "equality pattern preserves RHS let"

  let (left, _) ← Sym.mkPatternFromDeclWithKey ``relLet
    (fun e => pure (e.getAppArgs[0]!, ()))
  let (right, _) ← Sym.mkPatternFromDeclWithKey ``relOther
    (fun e => pure (e.getAppArgs[0]!, ()))
  ensure (left.mkDiscrTreeKeys == #[DiscrTree.Key.other] &&
    right.mkDiscrTreeKeys == #[DiscrTree.Key.other])
    "distinct lambda bodies both index as Key.other"
  let tree := Sym.insertPattern (Sym.insertPattern ({} : DiscrTree Nat) left 1) right 2
  let target := mkLambda `x .default (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 0))
  ensure ((Sym.getMatch (← getMCtx) tree target).size == 2)
    "lambda query retrieves both body heads"

run_elab do
  Sym.SymM.run do
    let nat ← Sym.shareCommon (mkConst ``Nat)
    let alias ← Sym.shareCommon (mkConst ``AliasNat)
    ensure (Sym.isSameExpr nat alias) "shareCommon unfolds reducible alias and shares result"
    let pair ← mkAppM ``Prod.mk #[mkNatLit 1, mkNatLit 2]
    let projection ← Sym.shareCommon (.proj ``Prod 0 pair)
    ensure ((projection.find? Expr.isProj).isNone)
      "shareCommon folds kernel projection"
    let letExpr ← Sym.shareCommon (mkLet `y nat (mkNatLit 0)
      (mkApp (mkConst ``Nat.succ) (mkBVar 0)))
    letExpr.checkMaxShared
    ensure (hasLet letExpr) "shareCommon preserves let syntax"
    let rhs ← Sym.shareCommon (mkApp (mkConst ``Nat.succ) (mkNatLit 0))
    let rejectsLet ← try
      discard <| Sym.isDefEqS letExpr rhs (zetaDelta := false)
      pure false
    catch _ => pure true
    ensure rejectsLet "isDefEqS rejects raw let even with zetaDelta false"

run_elab do
  Sym.SymM.run do
    let nat ← Sym.shareCommon (mkConst ``Nat)
    withLocalDeclD `x nat fun x => do
      let x ← Sym.shareCommon x
      let outer ← mkFreshExprMVar (some nat)
      let outer ← Sym.shareCommon outer
      let value ← Sym.shareCommon (mkApp (mkConst ``Nat.succ) x)
      withLetDecl `y nat value fun y => do
        let y ← Sym.shareCommon y
        ensure (!(← Sym.isDefEqS y value (unify := false) (zetaDelta := false)))
          "zetaDelta false keeps local let opaque"
        ensure (← Sym.isDefEqS y value (unify := false) (zetaDelta := true))
          "zetaDelta true unfolds local let"
        ensure (!(← Sym.isDefEqS outer y (zetaDelta := false)))
          "earlier metavariable cannot capture later local let"
        let closedLambda ← Sym.mkLambdaFVarsS #[y] y
        let closedLet ← mkLetFVars #[y] y (usedLetOnly := false)
          (generalizeNondepLet := false)
        ensure (closedLambda.isLambda && closedLet.isLet)
          "mkLambdaFVarsS abstracts a let variable as lambda, not let"
        let proof ← mkEqRefl value
        ensure (← isDefEq (← inferType proof) (← mkEq y value))
          "local let equality is available to ordinary proof checking"
        let generalized ← Sym.mkLambdaFVarsS #[y] (← Sym.shareCommon proof)
        let expected ← Sym.mkForallFVarsS #[y] (← Sym.shareCommon (← mkEq y value))
        ensure (!(← isDefEq (← inferType generalized) expected))
          "abstracting let-dependent proof as independent input loses correctness"

run_elab do
  Sym.SymM.run do
    let nat ← Sym.shareCommon (mkConst ``Nat)
    let natFn ← Sym.shareCommon (← mkArrow nat nat)
    let f ← mkFreshExprMVar (some natFn)
    let f ← Sym.shareCommon f
    withLocalDeclD `x nat fun x => do
      let x ← Sym.shareCommon x
      let lhs ← Sym.shareCommon (mkApp2 (mkConst ``Nat.add) (mkApp f x) x)
      let rhs ← Sym.shareCommon
        (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) x x) x)
      ensure (!(← Sym.isDefEqS lhs rhs (zetaDelta := false)))
        "Miller unification does not abstract a pre-existing open input"
      let lhs ← Sym.mkLambdaFVarsS #[x] lhs
      let rhs ← Sym.mkLambdaFVarsS #[x] rhs
      ensure (← Sym.isDefEqS lhs rhs (zetaDelta := false))
        "Miller unification works when comparing closed lambdas"

run_elab do
  let (pattern, _) ← Sym.mkEqPatternFromDecl ``needsInstance
  Sym.SymM.run do
    let target ← Sym.shareCommon (mkApp (mkConst ``Nat.succ) (mkNatLit 0))
    let some result ← pattern.match? target
      | throwError "expected structural instance probe match"
    ensure (result.unresolvedInsts.size == 1)
      "successful pattern match reports unresolved instance"
    let rule ← Sym.mkBackwardRuleFromDecl ``needsInstance
    let target ← Sym.shareCommon (← mkEq target target)
    let goal ← mkFreshExprMVar target .syntheticOpaque
    let result ← rule.apply goal.mvarId!
    ensure (match result with | .failed => true | _ => false)
      "BackwardRule.apply rejects unresolved instance"

run_elab do
  Sym.SymM.run do
    let type ← Sym.shareCommon (mkSort (.succ .zero))
    withLocalDeclD `α type fun α => do
      let α ← Sym.shareCommon α
      withLocalDeclD `x α fun x => do
        let x ← Sym.shareCommon x
        let symLambda ← Sym.mkLambdaFVarsS #[α, x] x
        let metaLambda ← mkLambdaFVars #[α, x] x
        ensure (symLambda.containsFVar α.fvarId! && !metaLambda.hasFVar)
          "mkLambdaFVarsS leaves earlier dependent binder free in later domain"

end DataSynthSymmProbe
