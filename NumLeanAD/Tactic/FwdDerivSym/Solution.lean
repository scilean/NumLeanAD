import NumLeanAD.Tactic.FwdDerivSym.Types

namespace NumLean.Tactic.FwdDerivSym

/-- Pointer-free recipe data. Expression-bearing search nodes never cross the pipeline boundary. -/
inductive SolutionKind where
  | identity | constant | productProjection | registeredRule | letBinding | pi
  deriving Inhabited, BEq, Repr

structure RuleAssignment where
  binder : Lean.Name
  value : String
  deriving Inhabited, Repr

structure Evidence where
  kind : String
  type : String
  term : String
  deriving Inhabited, Repr

structure Solution where
  output : String
  kind : SolutionKind
  rule? : Option Lean.Name := none
  assignments : Array RuleAssignment := #[]
  children : Array Nat := #[]
  evidence : Array Evidence := #[]
  /-- Collision-prone diagnostic equality hint; exact equality requires structural comparison. -/
  recipeFingerprint : Nat
  deriving Inhabited, Repr

def Solution.summary (solution : Solution) : String :=
  let rule := match solution.rule? with
    | some name => s!", rule={name}"
    | none => ""
  s!"{repr solution.kind}{rule}, children={repr solution.children}, evidence={solution.evidence.size}"

end NumLean.Tactic.FwdDerivSym
