import Lean


open Lean Meta


structure FunctionData where
  /-- Local context in which `vars` and `e` live -/
  ctx : LocalContext
  /-- Local instances connected to the local context `ctx`. -/
  insts : LocalInstances
  /-- Array of free variables w.r.t. which we differentiate `e` -/
  vars : Array Expr
  /-- Expression we differentiate. -/
  e : Expr

protected def FunctionData.withLCtx (data : FunctionData) (a : MetaM α) : MetaM α := do
  withLCtx data.ctx data.insts a

def FunctionData.toExpr (data : FunctionData) : MetaM Expr :=  data.withLCtx do
  let f ← mkLambdaFVars data.vars data.e
  return /- TODO: uncurry `f` into function with a single argument!!! -/ f

structure DerivInput where
  /-- Name of the derivative we take. -/
  derivName : Name
  /-- Field w.r.t. which we take the derivative -/
  field : Expr
  /-- Function/expression we differentiate -/
  funData : FunctionData
  /-- Point where we take the derivative, potentially with its tangent(s) -/
  xdx : Expr

/-- Create derivatie statement like `HasFwdDeriv 𝕜 f xdx ?ydy` -/
def DerivInput.statement (input : DerivInput) : MetaM Expr := input.funData.withLCtx do
  let f ← input.funData.toExpr
  -- this can be potentially slow as it might need to synthesize lots of instances!!!
  let s ← mkAppM input.derivName #[input.field, f, input.xdx]
  -- add output argument `ydy` as metavariable
  let (xs, _, _) ← forallMetaBoundedTelescope (← inferType s) 1
  return (mkAppN s xs)

structure DerivResult where
  proof : Expr
  ydy : Expr

abbrev DerivM := MetaM

structure Theorem where
  thrmName : Name
  priority : Nat
  -- some other metadata I guess

def getCandidates (derivName : Name) (e : Expr) : DerivM (Array Theorem) :=

  sorry


def tryTheorem? (thrm : Theorem) (input : DerivInput) : DerivM (Option DerivResult) :=
  -- the core is standard `simp` like `tryTheorem`
  -- i.e.
  -- 1. call forallMetaTelescope on the theorems statement
  -- 2. try unifying with input.statement -- this unification is probably also very slow and should be under a big scrutiny
  -- 3. synthesize remaining argument/assumptions using discharger and this tactic itself recursively
  --    on all goals of the type `HasFwdDeriv` and alike
  --    The main thing is that for `HasFwdDeriv` assumptions we should construct the corresponding
  --    `DerivInput` and pass it on. We do not want to call this tactic recursivelly on `HasFwdDeriv f xdx ?ydy` and
  --    recovert `DerivInput` from it.
  sorry

def main (input : DerivInput) : DerivM (Option DerivResult) := input.funData.withLCtx do


  -- check if some `vars` is missing from `e`, if yes we should apply projection rule to reduce `input.funData.vars`

  -- check leading `let` or `fun`, if yes apply specialized `let` and `pi` rules

  -- check theorems
  let candidates ← getCandidates input.derivName input.funData.e

  for c in candidates do
    if let some r ← tryTheorem? c input then
      return r

  return none
