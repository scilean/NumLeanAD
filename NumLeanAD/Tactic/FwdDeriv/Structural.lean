import NumLeanAD.Tactic.FwdDeriv.Projection

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta

private def transactional (attempt : FwdDerivM (Option Result)) : FwdDerivM (Option Result) := do
  let metaState ← getMCtx
  let searchState ← get
  try
    return ← attempt
  catch _ =>
    setMCtx metaState
    set searchState
    pure none

private structure PreparedRule where
  proof : Expr
  premises : Array Expr

private def projectIndex (root : Expr) (size index : Nat) : MetaM Expr := do
  let mut value := root
  for _ in [:index] do value ← mkAppM ``Prod.snd #[value]
  if index + 1 < size then mkAppM ``Prod.fst #[value] else pure value

private def replaceLeaves (leaves replacements : Array Expr) (e : Expr) : Expr :=
  e.replace fun subterm =>
    match leaves.findIdx? (· == subterm) with
    | some i => some replacements[i]!
    | none => none

/-- Instantiate a structural theorem, fixing selected named parameters before its conclusion is
unified with the requested target. The returned expressions are its explicit proof premises. -/
private def prepareRule (name : Name) (fixed : Name → Option Expr)
    (target : Expr) : MetaM PreparedRule := do
  let mut proof ← mkConstWithFreshMVarLevels name
  let mut type ← inferType proof
  let mut premises := #[]
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let arg ← match fixed binderName with
      | some value => pure value
      | none => mkFreshExprMVar binderType .natural binderName
    if binderInfo.isExplicit then premises := premises.push arg
    proof := mkApp proof arg
    type := body.instantiate1 arg
  unless ← isDefEq type target do
    throwError "{name} does not match the structural target"
  pure { proof, premises }

private def solveDecl (decl : Decl) (goal : Goal) (recurse : Recurse) : FwdDerivM Result := do
  let result ← recurse goal
  withAssignableSyntheticOpaque do
    unless ← isDefEq decl.output result.ydy do
      throwError "validated structural child has an incompatible output"
  match (← read).config.proof with
  | .full =>
    let some proof := result.proof | throwError "validated structural child has no proof"
    decl.mvarId.assign proof
  | .synthetic =>
    decl.mvarId.assign (← mkSorry (mkApp decl.goal.abstractedTarget result.ydy) true)
  pure result

private def solvePremise (premise : Expr) (recurse : Recurse) : FwdDerivM Result := do
  let decl ← recognize premise.mvarId!
  solveDecl decl decl.goal recurse

private def leadingLet (goal : Goal) (recurse : Recurse) : FwdDerivM (Option Result) :=
  transactional do
    let .letE _ _ value body _ := goal.y | return none
    let candidate ← goal.mkFreshCandidate
    let valueType ← inferType value
    let proof ← withLocalDeclD `yv valueType fun yv => do
      let context ← flattenContext goal.x
      let oldType ← inferType goal.x
      let g ← withLocalDeclD `old oldType fun old => do
        let mut replacements := #[]
        for i in [:context.leaves.size] do
          replacements := replacements.push (← projectIndex old context.leaves.size i)
        mkLambdaFVars #[old] (replaceLeaves context.leaves replacements value)
      let f ← withLocalDeclD `old oldType fun old => do
        let mut replacements := #[]
        for i in [:context.leaves.size] do
          replacements := replacements.push (← projectIndex old context.leaves.size i)
        let body := replaceLeaves context.leaves replacements (body.instantiate1 yv)
        let inner ← mkLambdaFVars #[old] body
        mkLambdaFVars #[yv] inner
      let prepared ← prepareRule ``NumLean.hasFwdDeriv_let (fun
        | `𝕜 => some goal.𝕜
        | `g => some g
        | `f => some f
        | `xdx => some goal.xdx
        | `zdz => some candidate.ydy
        | _ => none) candidate.target
      unless prepared.premises.size == 2 do
        throwError "hasFwdDeriv_let has an unexpected premise shape"
      -- The theorem premise retains the computed dual input, while recursive search sees the fresh
      -- let variable and old context. This prevents computed primal values from expanding the body.
      let valueDecl ← recognize prepared.premises[0]!.mvarId!
      let valueGoal := { valueDecl.goal with x := goal.x, y := value }
      let _ ← solveDecl valueDecl valueGoal recurse
      let bodyX ← mkAppM ``Prod.mk #[yv, goal.x]
      let bodyDecl ← recognize prepared.premises[1]!.mvarId!
      let bodyGoal := { bodyDecl.goal with x := bodyX, y := body.instantiate1 yv }
      let _ ← solveDecl bodyDecl bodyGoal recurse
      let abstraction ← mkLambdaFVars #[yv] prepared.proof
      mkAppM' abstraction #[value]
    let retainedProof := if (← read).config.proof == .full then some proof else none
    pure <| some { ydy := candidate.ydy, proof := retainedProof }

private def leadingPi (goal : Goal) (recurse : Recurse) : FwdDerivM (Option Result) :=
  transactional do
    let .lam _ indexType _ _ := goal.y | return none
    let _ ← synthInstance (mkApp (← mkConstWithFreshMVarLevels ``Fintype) indexType)
    let candidate ← goal.mkFreshCandidate
    let prepared ← prepareRule ``NumLean.hasFwdDeriv_pi (fun
      | `𝕜 => some goal.𝕜
      | `x => some goal.x
      | `e => some goal.y
      | `xdx => some goal.xdx
      | _ => none) candidate.target
    unless prepared.premises.size == 1 do
      throwError "hasFwdDeriv_pi has an unexpected premise shape"
    let premise := prepared.premises[0]!
    let premiseType ← inferType premise
    let .forallE indexName domain pointwise _ := premiseType | return none
    unless ← isDefEq domain indexType do return none
    let pointwiseProof ← withLocalDeclD indexName domain fun index => do
      let pointwiseGoal ← mkFreshExprSyntheticOpaqueMVar (pointwise.instantiate1 index)
      let _ ← solvePremise pointwiseGoal recurse
      mkLambdaFVars #[index] pointwiseGoal
    premise.mvarId!.assign pointwiseProof
    let retainedProof := if (← read).config.proof == .full then some prepared.proof else none
    pure <| some { ydy := candidate.ydy, proof := retainedProof }

/-- Dispatch literal leading lets and lambdas without zeta-reducing the symbolic output. -/
def dispatchBinderStructural (goal : Goal) (recurse : Recurse) : FwdDerivM (Option Result) := do
  match goal.y with
  | .letE .. => leadingLet goal recurse
  | .lam .. => leadingPi goal recurse
  | _ => pure none

end NumLean.Tactic.FwdDeriv
