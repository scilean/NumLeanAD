import NumLeanAD.Tactic.FwdDeriv
import NumLeanAD.Tactic.FwdDerivSym

/-!
Stage S7 differential correctness tests.  This module intentionally imports the two public
interfaces separately and only exercises their production entry points/search APIs.
-/

namespace NumLean.Tactic.FwdDerivSym.S7EquivalenceTest

open scoped BigOperators RealInnerProductSpace
open Lean Meta Elab Command NumLean

private structure RunResult where
  ydy : Expr
  proof : Expr
  root : Name

private partial def proofRoot (proof : Expr) : MetaM Name := do
  let proof ← whnf (← instantiateMVars proof)
  match proof with
  | .mdata _ body => proofRoot body
  | .letE _ _ value body _ => proofRoot (body.instantiate1 value)
  | .lam _ _ body _ => proofRoot body
  | .app .. =>
    let fn := proof.getAppFn
    match fn with
    | .const name _ => pure name
    | _ => proofRoot fn
  | .const name _ => pure name
  | _ => throwError "S7 could not identify realized proof root:{indentExpr proof}"

private def checkClosedRoot (label : String) (target ydy proof : Expr) : MetaM Unit := do
  if ydy.hasExprMVar || ydy.hasLevelMVar || proof.hasExprMVar || proof.hasLevelMVar then
    throwError "{label}: result retained expression or universe metavariables"
  let args := target.getAppArgs
  unless target.getAppFn.constName? == some ``HasFwdDeriv && args.size == 19 do
    throwError "{label}: result target is not exactly HasFwdDeriv"
  let exactType := mkAppN target.getAppFn (args.set! 18 ydy)
  unless (← inferType proof) == exactType || (← isDefEq (← inferType proof) exactType) do
    throwError "{label}: proof does not have the exact HasFwdDeriv root type"

private def runLegacy (target : Expr) : MetaM RunResult := do
  let args := target.getAppArgs
  let output ← mkFreshExprSyntheticOpaqueMVar (← inferType args[18]!)
  let target := mkAppN target.getAppFn (args.set! 18 output)
  let goal ← mkFreshExprSyntheticOpaqueMVar target
  let (result, _) ← NumLean.Tactic.FwdDeriv.synthesizeMVar goal.mvarId!
    { config := { proof := .full, profile := true } }
  let some proof ← getExprMVarAssignment? goal.mvarId!
    | throwError "legacy full search did not commit its proof"
  let some committedYdy ← getExprMVarAssignment? output.mvarId!
    | throwError "legacy full search did not commit its output"
  unless ← isDefEq result.ydy committedYdy do
    throwError "legacy returned and committed outputs differ"
  checkClosedRoot "legacy" target committedYdy proof
  pure { ydy := committedYdy, proof, root := ← proofRoot proof }

private def runSym (target : Expr) (guard : Bool := true) : MetaM RunResult := do
  let args := target.getAppArgs
  let output ← mkFreshExprSyntheticOpaqueMVar (← inferType args[18]!)
  let target := mkAppN target.getAppFn (args.set! 18 output)
  let goal ← mkFreshExprSyntheticOpaqueMVar target
  let stats ← NumLean.Tactic.FwdDerivSym.synthesizeAndCommit goal.mvarId!
    { profile := true, debugCoarseCaptureGuard := guard }
  unless stats.committed do throwError "Sym full search did not report a commit"
  let some proof ← getExprMVarAssignment? goal.mvarId!
    | throwError "Sym full search did not commit its proof"
  let some ydy ← getExprMVarAssignment? output.mvarId!
    | throwError "Sym full search did not commit its output"
  checkClosedRoot "Sym" target ydy proof
  let some dag := stats.selectedRecipeDag? | throwError "Sym profile omitted its selected recipe DAG"
  let some root := dag.nodes[dag.rootId]? | throwError "Sym recipe DAG has an invalid root"
  let proofRoot ← proofRoot proof
  unless proofRoot == root.rule do
    throwError "Sym recipe/proof roots differ: recipe={root.rule}, proof={proofRoot}"
  pure { ydy, proof, root := proofRoot }

private def checkSymModes (label : String) (off on : RunResult) : MetaM Unit := do
  unless ← isDefEq off.ydy on.ydy do
    throwError "{label}: guard-on/off outputs differ"
  unless off.root == on.root do
    throwError "{label}: guard-on/off proof roots differ: off={off.root}, on={on.root}"
  unless ← isDefEq (← inferType off.proof) (← inferType on.proof) do
    throwError "{label}: guard-on/off proof types differ"
  unless ← isDefEq off.proof on.proof do
    throwError "{label}: guard-on/off proofs differ by proof irrelevance"

private def runSymResult (target : Expr) (guard : Bool) : MetaM (Except String RunResult) := do
  try pure (.ok (← runSym target guard))
  catch ex => pure (.error (← ex.toMessageData.toString))

/-- Compare full production runs and their actual realized proof heads. -/
elab "#s7_equiv " symRoot:ident " / " legacyRoot:ident type:term : command =>
  runTermElabM fun _ => do
    let type ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    forallTelescope (← instantiateMVars type) fun _ target => do
      let args := target.getAppArgs
      unless target.getAppFn.constName? == some ``HasFwdDeriv && args.size == 19 do
        throwError "S7 fixture is not a fully applied HasFwdDeriv type"
      let old ← runLegacy target
      let symOff ← runSym target false
      let sym ← runSym target true
      unless ← isDefEq old.ydy sym.ydy do
        throwError "S7 generated outputs differ\nlegacy:{indentExpr old.ydy}\nSym:{indentExpr sym.ydy}"
      unless ← isDefEq symOff.ydy sym.ydy do
        throwError "S7 guard-on/off generated outputs differ"
      unless ← isDefEq (← inferType symOff.proof) (← inferType sym.proof) do
        throwError "S7 guard-on/off proof types differ"
      unless ← isDefEq symOff.proof sym.proof do
        throwError "S7 guard-on/off proofs differ by proof irrelevance"
      unless sym.root == symRoot.getId && symOff.root == sym.root do
        throwError "S7 Sym proof root changed: expected {symRoot.getId}, off={symOff.root}, on={sym.root}"
      unless old.root == legacyRoot.getId do
        throwError "S7 legacy proof root changed: expected {legacyRoot.getId}, got {old.root}"

-- Shared registered and structural families.
#s7_equiv NumLean.hasFwdDeriv_id / NumLean.hasFwdDeriv_id
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_const / NumLean.hasFwdDeriv_const
  ∀ x dx c : ℝ, HasFwdDeriv ℝ (fun _ : ℝ => c) x c (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_prod / NumLean.hasFwdDeriv_prod
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z : ℝ => (z, z)) x (x, x) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_fst / NumLean.hasFwdDeriv_fst
  ∀ p dp : ℝ × ℝ, HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) p p.1 (p, dp) _
#s7_equiv NumLean.hasFwdDeriv_snd / NumLean.hasFwdDeriv_snd
  ∀ p dp : ℝ × ℝ, HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.2) p p.2 (p, dp) _
#s7_equiv NumLean.hasFwdDeriv_apply / NumLean.hasFwdDeriv_apply
  ∀ (x dx : Fin 3 → ℝ) (i : Fin 3), HasFwdDeriv ℝ (fun z => z i) x (x i) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_add / NumLean.hasFwdDeriv_add
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => z + z) x (x + x) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_sub / NumLean.hasFwdDeriv_sub
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => z - z) x (x - x) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_mul / NumLean.hasFwdDeriv_mul
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => z * z) x (x * x) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_inner / NumLean.hasFwdDeriv_inner
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => inner ℝ z z) x (inner ℝ x x) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_norm_sq / NumLean.hasFwdDeriv_norm_sq
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => ‖z‖ ^ 2) x (‖x‖ ^ 2) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_smul_const / NumLean.hasFwdDeriv_smul_const
  ∀ x dx c : ℝ, HasFwdDeriv ℝ (fun z => z • c) x (x • c) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_smul_prod_search / NumLean.hasFwdDeriv_smul_prod_search
  ∀ x dx c : ℝ, HasFwdDeriv ℝ (fun z => c • (z, z)) x (c • (x, x)) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_smul_search / NumLean.hasFwdDeriv_smul_search
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => z • z) x (x • x) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_smul_prod_search / NumLean.hasFwdDeriv_smul_prod_search
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => z • (z, z)) x (x • (x, x)) (x, dx) _

-- Sharing, nested syntax, and leading lets that both implementations currently support.
#s7_equiv NumLean.hasFwdDeriv_mul / NumLean.hasFwdDeriv_mul
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => (z + z) * (z + z)) x ((x + x) * (x + x)) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_prod / NumLean.hasFwdDeriv_prod
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => ((z + z) * z, z + z)) x ((x + x) * x, x + x) (x, dx) _
#s7_equiv NumLean.hasFwdDeriv_mul / NumLean.hasFwdDeriv_mul
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => let y := z + z; y * z) x
    (let y := x + x; y * x) (x, dx) _

-- ProductProjection: one, contiguous, sparse, deep homogeneous, and right-spine final leaf.
#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ a b da db : ℝ, HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) (a, b) a ((a, b), (da, db)) _
#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ a b c d da db dc dd : ℝ,
    HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × ℝ)) => (z.2.1, z.2.2.1))
      (a, b, c, d) (b, c) ((a, b, c, d), (da, db, dc, dd)) _
#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ a b c d da db dc dd : ℝ,
    HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × ℝ)) => (z.1, z.2.2.2))
      (a, b, c, d) (a, d) ((a, b, c, d), (da, db, dc, dd)) _
#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ a b c d e f g da db dc dd de df dg : ℝ,
    HasFwdDeriv ℝ
      (fun z : ℝ × (ℝ × (ℝ × (ℝ × (ℝ × (ℝ × ℝ))))) => (z.1, z.2.2.2.1, z.2.2.2.2.2.2))
      (a, b, c, d, e, f, g) (a, d, g)
      ((a, b, c, d, e, f, g), (da, db, dc, dd, de, df, dg)) _
#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ a b c d da db dc dd : ℝ,
    HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × ℝ)) => z.2.2.2)
      (a, b, c, d) d ((a, b, c, d), (da, db, dc, dd)) _

-- Heterogeneous products and universe-polymorphic torsors.
universe u vX vY vTX vTY
#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ {𝕜 : Type u} {X : Type vX} {Y : Type vY} {TX : Type vTX} {TY : Type vTY},
    [NontriviallyNormedField 𝕜] → [NormedAddCommGroup TX] → [NormedSpace 𝕜 TX] →
    [NormedAddCommGroup TY] → [NormedSpace 𝕜 TY] → [TopologicalSpace X] →
    [FiberedAddTorsor.TopologicalFiberedAddTorsor TX X] → [TopologicalSpace Y] →
    [FiberedAddTorsor.TopologicalFiberedAddTorsor TY Y] →
    ∀ x : X, ∀ y : Y, ∀ dx : TX, ∀ dy : TY,
      HasFwdDeriv 𝕜 (fun z : X × Y => z.2) (x, y) y ((x, y), (dx, dy)) _

private abbrev exactLeafTorsor : FiberedAddTorsor ℝ ℝ := inferInstance
private abbrev exactProductTorsor : FiberedAddTorsor (ℝ × ℝ) (ℝ × ℝ) :=
  @FiberedAddTorsor.instProd ℝ ℝ _ _ ℝ ℝ exactLeafTorsor exactLeafTorsor

#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ a b da db : ℝ,
    @HasFwdDeriv ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance exactProductTorsor inferInstance
      (fun z => z.1) (a, b) a ((a, b), (da, db)) _

private abbrev ExactDeep := ℝ × (ℝ × (ℝ × ℝ))
private abbrev exactPairTailTorsor : FiberedAddTorsor (ℝ × ℝ) (ℝ × ℝ) :=
  @FiberedAddTorsor.instProd ℝ ℝ _ _ ℝ ℝ exactLeafTorsor exactLeafTorsor
private abbrev exactTripleTailTorsor :
    FiberedAddTorsor (ℝ × (ℝ × ℝ)) (ℝ × (ℝ × ℝ)) :=
  @FiberedAddTorsor.instProd ℝ (ℝ × ℝ) _ _ ℝ (ℝ × ℝ)
    exactLeafTorsor exactPairTailTorsor
private abbrev exactDeepTorsor : FiberedAddTorsor ExactDeep ExactDeep :=
  @FiberedAddTorsor.instProd ℝ (ℝ × (ℝ × ℝ)) _ _ ℝ (ℝ × (ℝ × ℝ))
    exactLeafTorsor exactTripleTailTorsor

#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ a b c d da db dc dd : ℝ,
    @HasFwdDeriv ℝ ExactDeep (ℝ × ℝ) ExactDeep (ℝ × ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      exactDeepTorsor exactProductTorsor
      (fun z => (z.1, z.2.2.2)) (a, b, c, d) (a, d)
      ((a, b, c, d), (da, db, dc, dd)) _

#s7_equiv NumLean.hasFwdDeriv_productProjection_compatibleSource / NumLean.hasFwdDeriv_productProjection
  ∀ (a da : ℝ) (b db : ℝ × ℝ),
    @HasFwdDeriv ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      exactTripleTailTorsor exactProductTorsor
      (fun z => z.2) (a, b) b ((a, b), (da, db)) _

/-! The scalar corpus uses an explicit grammar.  Depth one is exhaustive; depth three is sampled
by a fixed seed schedule.  This is Meta construction, not a list of hand-written Lean terms. -/
private inductive CorpusExpr where
  | input | captured
  | add (a b : CorpusExpr) | sub (a b : CorpusExpr) | mul (a b : CorpusExpr)
  | smulConst (a : CorpusExpr) | letSq (a : CorpusExpr)
  deriving Inhabited, Repr

private def CorpusExpr.depends : CorpusExpr → Bool
  | .input => true
  | .captured => false
  | .add a b | .sub a b | .mul a b => a.depends || b.depends
  | .smulConst a | .letSq a => a.depends

private def CorpusExpr.expectedRoot (e : CorpusExpr) : Name :=
  if !e.depends then ``NumLean.hasFwdDeriv_const else match e with
  | .input => ``NumLean.hasFwdDeriv_id
  | .captured => ``NumLean.hasFwdDeriv_const
  | .add .. => ``NumLean.hasFwdDeriv_add
  | .sub .. => ``NumLean.hasFwdDeriv_sub
  | .mul .. | .letSq .. => ``NumLean.hasFwdDeriv_mul
  | .smulConst .. => ``NumLean.hasFwdDeriv_smul_const

private partial def CorpusExpr.render (e : CorpusExpr) (x c : Expr) : MetaM Expr := do match e with
  | .input => pure x
  | .captured => pure c
  | .add a b => mkAppM ``HAdd.hAdd #[← a.render x c, ← b.render x c]
  | .sub a b => mkAppM ``HSub.hSub #[← a.render x c, ← b.render x c]
  | .mul a b => mkAppM ``HMul.hMul #[← a.render x c, ← b.render x c]
  | .smulConst a => mkAppM ``HSMul.hSMul #[← a.render x c, c]
  | .letSq a =>
    let value ← a.render x c
    withLocalDeclD `shared (mkConst ``Real) fun shared => do
      let body ← mkAppM ``HMul.hMul #[shared, shared]
      let .lam _ _ body _ ← mkLambdaFVars #[shared] body | unreachable!
      pure (.letE `shared (mkConst ``Real) value body false)

private def corpusDepthOne : Array CorpusExpr :=
  let leaves := #[.input, .captured]
  let binary := leaves.flatMap fun a =>
    leaves.flatMap fun b => #[.add a b, .sub a b, .mul a b]
  leaves ++ binary ++ leaves.flatMap fun a => #[.smulConst a, .letSq a]

private partial def seededCorpusExpr (seed depth : Nat) : CorpusExpr :=
  if depth == 0 then if seed % 2 == 0 then .input else .captured
  else
    let a := seededCorpusExpr (seed * 1664525 + 1013904223) (depth - 1)
    let b := seededCorpusExpr (seed * 22695477 + 1) (depth - 1)
    match seed % 5 with
    | 0 => .add a b
    | 1 => .sub a b
    | 2 => .mul a b
    | 3 => .smulConst a
    | _ => .letSq a

private def mkScalarCorpusTarget (e : CorpusExpr) (x dx c : Expr) : MetaM Expr := do
  let body ← e.render x c
  let f ← withLocalDeclD `z (mkConst ``Real) fun z => do
    mkLambdaFVars #[z] (← e.render z c)
  let xdx ← mkAppM ``Prod.mk #[x, dx]
  let outputType ← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real]
  let output ← mkFreshExprMVar (some outputType)
  mkAppM ``HasFwdDeriv #[mkConst ``Real, f, x, body, xdx, output]

private def mkProductCorpusTarget (a b : CorpusExpr) (x dx c : Expr) : MetaM Expr := do
  let body ← mkAppM ``Prod.mk #[← a.render x c, ← b.render x c]
  let f ← withLocalDeclD `z (mkConst ``Real) fun z => do
    mkLambdaFVars #[z] (← mkAppM ``Prod.mk #[← a.render z c, ← b.render z c])
  let xdx ← mkAppM ``Prod.mk #[x, dx]
  let yType ← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real]
  let outputType ← mkAppM ``Prod #[yType, yType]
  let output ← mkFreshExprMVar (some outputType)
  mkAppM ``HasFwdDeriv #[mkConst ``Real, f, x, body, xdx, output]

run_meta withLocalDeclD `x (mkConst ``Real) fun x =>
  withLocalDeclD `dx (mkConst ``Real) fun dx =>
  withLocalDeclD `c (mkConst ``Real) fun c => do
    let generated := corpusDepthOne ++ (Array.range 32).map fun seed => seededCorpusExpr seed 3
    let mut shared : Nat := 0
    let mut legacyOnly : Nat := 0
    let mut rootDivergences : Nat := 0
    for h : i in [:generated.size] do
      let expression := generated[i]
      let target ← mkScalarCorpusTarget expression x dx c
      let old ← runLegacy target
      let off ← runSymResult target false
      let on ← runSymResult target true
      match off, on with
      | .ok symOff, .ok sym =>
        checkSymModes s!"generated scalar case {i}" symOff sym
        unless ← isDefEq old.ydy sym.ydy do
          throwError "generated corpus case {i} output mismatch: {repr expression}"
        let legacyRootValid := old.root == expression.expectedRoot ||
          (match expression with | .letSq .. => old.root == ``NumLean.hasFwdDeriv_let | _ => false)
        unless legacyRootValid && sym.root == expression.expectedRoot do
          throwError "generated corpus case {i} root mismatch: expression={repr expression}, expected={expression.expectedRoot}, legacy={old.root}, Sym={sym.root}"
        if old.root != sym.root then rootDivergences := rootDivergences + 1
        shared := shared + 1
      | .error offFailure, .error onFailure =>
        unless offFailure == onFailure &&
            offFailure.contains "fwd_deriv_sym: unsupported\nprimary reason:" do
          throwError "generated corpus case {i} guard failures diverged: {repr expression}\noff={offFailure}\non={onFailure}"
        legacyOnly := legacyOnly + 1
      | _, _ =>
        throwError "generated corpus case {i} succeeded in only one guard mode: {repr expression}"
    unless shared + legacyOnly == generated.size do
      throwError "generated corpus accounting failed"
    logInfo m!"S7 generated scalar corpus: total={generated.size}, shared={shared}, legacyOnly={legacyOnly}, rootDivergences={rootDivergences}, grammarDepth=3, exhaustiveDepth=1, seeds=32"
    let productCases : Array (CorpusExpr × CorpusExpr) := #[
      (.input, .input), (.input, .captured),
      (.add .input .captured, .mul .input .input),
      (.letSq .input, .smulConst .input)]
    for h : i in [:productCases.size] do
      let (a, b) := productCases[i]
      let target ← mkProductCorpusTarget a b x dx c
      let old ← runLegacy target
      let symOff ← runSym target false
      let sym ← runSym target true
      checkSymModes s!"generated product case {i}" symOff sym
      unless (← isDefEq old.ydy sym.ydy) && old.root == ``NumLean.hasFwdDeriv_prod &&
          sym.root == ``NumLean.hasFwdDeriv_prod do
        throwError "generated product corpus case {i} diverged: legacy={old.root}, Sym={sym.root}"
    logInfo m!"S7 generated product corpus: shared={productCases.size}"

private def rightProduct (xs : Array Expr) : MetaM Expr := do
  let mut result := xs.back!
  for i in [0:xs.size - 1] do
    result ← mkAppM ``Prod.mk #[xs[xs.size - 2 - i]!, result]
  pure result

private def rightProjection (root : Expr) (size index : Nat) : MetaM Expr := do
  let mut value := root
  for _ in [:index] do value ← mkAppM ``Prod.snd #[value]
  if index + 1 < size then mkAppM ``Prod.fst #[value] else pure value

run_meta do
  let fixture := (Array.range 10).foldr
    (fun _ body => mkForall `v .default (mkConst ``Real) body) (mkConst ``True)
  forallTelescope fixture fun vars _ => do
    let mut count : Nat := 0
    let mut rootDivergences : Nat := 0
    for size in [2:6] do
      for index in #[0, size - 1] do
        let x ← rightProduct vars[:size]
        let dx ← rightProduct vars[5:5 + size]
        let xType ← inferType x
        let f ← withLocalDeclD `z xType fun z => do
          mkLambdaFVars #[z] (← rightProjection z size index)
        let y ← whnf (← rightProjection x size index)
        let xdx ← mkAppM ``Prod.mk #[x, dx]
        let outputType ← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real]
        let output ← mkFreshExprMVar (some outputType)
        let target ← mkAppM ``HasFwdDeriv #[mkConst ``Real, f, x, y, xdx, output]
        if target.getAppArgs[:18].any (·.hasExprMVar) then
          throwError "generated projection target retained non-output metavariables: size={size}, index={index}{indentExpr target}"
        let old ← try runLegacy target catch ex =>
          throwError "generated projection legacy failure: size={size}, index={index}\n{ex.toMessageData}"
        let symOff ← runSym target false
        let sym ← runSym target true
        checkSymModes s!"generated projection size={size} index={index}" symOff sym
        unless ← isDefEq old.ydy sym.ydy do
          throwError "generated projection corpus output mismatch: size={size}, index={index}"
        unless old.root == ``NumLean.hasFwdDeriv_productProjection &&
            sym.root == ``NumLean.hasFwdDeriv_productProjection_compatibleSource do
          throwError "generated ProductProjection roots changed: size={size}, index={index}, legacy={old.root}, Sym={sym.root}"
        rootDivergences := rootDivergences + 1
        count := count + 1
    logInfo m!"S7 generated projection corpus: shared={count}, rootDivergences={rootDivergences}, sizes=2..5, endpoints=first/last"

-- Ordinary declarations ensure both public tactics elaborate and kernel-check committed proofs.
elab "s7_legacy_exact" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let result ← runLegacy target
    unless ← isDefEq result.ydy target.getAppArgs[18]! do
      throwError "legacy declaration output differs from its expected output"
    goal.assign result.proof
    Lean.Elab.Tactic.replaceMainGoal []

elab "s7_sym_exact" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let result ← runSym target
    unless ← isDefEq result.ydy target.getAppArgs[18]! do
      throwError "Sym declaration output differs from its expected output"
    goal.assign result.proof
    Lean.Elab.Tactic.replaceMainGoal []

theorem legacyCommitted (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z => (z + z) * z) x ((x + x) * x) (x, dx)
      ((x + x) * x, (x + x) • dx + x • (dx + dx)) := by s7_legacy_exact
theorem symCommitted (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z => (z + z) * z) x ((x + x) * x) (x, dx)
      ((x + x) * x, (x + x) • dx + x • (dx + dx)) := by s7_sym_exact

theorem legacyProjectionCommitted (a b c d da db dc dd : ℝ) :
    @HasFwdDeriv ℝ ExactDeep (ℝ × ℝ) ExactDeep (ℝ × ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      exactDeepTorsor exactProductTorsor
      (fun z => (z.1, z.2.2.2)) (a, b, c, d) (a, d)
      ((a, b, c, d), (da, db, dc, dd)) ((a, d), (da, dd)) := by s7_legacy_exact

theorem symProjectionCommitted (a b c d da db dc dd : ℝ) :
    @HasFwdDeriv ℝ ExactDeep (ℝ × ℝ) ExactDeep (ℝ × ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      exactDeepTorsor exactProductTorsor
      (fun z => (z.1, z.2.2.2)) (a, b, c, d) (a, d)
      ((a, b, c, d), (da, db, dc, dd)) ((a, d), (da, dd)) := by s7_sym_exact

run_meta do
  for name in #[``legacyCommitted, ``symCommitted, ``legacyProjectionCommitted,
      ``symProjectionCommitted] do
    let info ← getConstInfo name
    if info.type.hasExprMVar || info.type.hasLevelMVar then
      throwError "kernel declaration {name} retained metavariables"
    match info with
    | .thmInfo _ => pure ()
    | _ => throwError "S7 committed fixture {name} is not an ordinary theorem declaration"

-- Capability matrix: each row runs legacy and Sym on the same elaborated goal body.
inductive S7AutoWitness : Prop where | intro

def s7AutoFn (x : ℝ) : ℝ := -x
@[fwd_deriv 7000] theorem s7AutoRule (x dx : ℝ)
    (_ : S7AutoWitness := by exact .intro) :
    HasFwdDeriv ℝ s7AutoFn x (-x) (x, dx) (-x, -dx) := by
  simpa [s7AutoFn] using hasFwdDeriv_neg (hasFwdDeriv_id (𝕜 := ℝ) x (x, dx))

private def s7ExpectedRejection (tag : Name) : Option ProductionRejection :=
  if tag == `neg || tag == `constSmul then some .patternMismatch
  else if tag == `norm then some (.undeterminedData 14)
  else if tag == `sum then some (.forallRecursivePremise 18)
  else if tag == `comp then some (.undeterminedData 2)
  else if tag == `pi then some .patternMismatch
  else if tag == `autoParam then some (.autoParamPremise 2)
  else none

private def s7ExpectedLegacyRoot (tag : Name) : Option Name :=
  if tag == `neg then some ``NumLean.hasFwdDeriv_neg
  else if tag == `constSmul then some ``NumLean.hasFwdDeriv_const_smul
  else if tag == `norm then some ``NumLean.hasFwdDeriv_norm
  else if tag == `sum then some ``NumLean.hasFwdDeriv_sum_search
  else if tag == `comp then some ``NumLean.hasFwdDeriv_comp
  else if tag == `pi then some ``NumLean.hasFwdDeriv_pi
  else if tag == `autoParam then some ``s7AutoRule
  else none

/-- Assert exact capability divergence on one goal: legacy succeeds and Sym rejects precisely. -/
elab "#s7_capability " tag:ident type:term : command =>
  runTermElabM fun _ => do
    let some expected := s7ExpectedRejection tag.getId
      | throwError "unknown S7 rejection tag {tag.getId}"
    let some expectedLegacyRoot := s7ExpectedLegacyRoot tag.getId
      | throwError "missing S7 legacy root for {tag.getId}"
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    forallTelescope (← instantiateMVars target) fun _ target => do
      let old ← runLegacy target
      unless old.root == expectedLegacyRoot do
        throwError "S7 capability {tag.getId} legacy proof root changed: expected={expectedLegacyRoot}, actual={old.root}"
      let args := target.getAppArgs
      let output ← mkFreshExprMVar (some (← inferType args[18]!))
      let target := mkAppN target.getAppFn (args.set! 18 output)
      let selection ← Sym.SymM.run do
        let lineage ← registerContext (← getLCtx)
        let .ok search ← prepareProductionSearch target lineage
          | throwError "S7 rejection fixture failed target sanitation"
        selectProductionRecipe (← getCompiledRules) search
      let precise := if tag.getId == `comp then selection.orderedFailures.contains expected
        else selection.primaryFailure? == some expected
      unless selection.recipe?.isNone && precise do
        throwError "S7 rejection changed: tag={tag.getId}, primary={repr selection.primaryFailure?}, ordered={repr selection.orderedFailures}, recipe={selection.recipe?.isSome}"
      if tag.getId == `sum then
        let attempted := selection.attempts.map (·.rule)
        unless attempted.contains ``NumLean.hasFwdDeriv_sum &&
            attempted.contains ``NumLean.hasFwdDeriv_sum_search do
          throwError "S7 sum fixture did not audit both sum rules: {attempted}"

#s7_capability neg
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => -z) x (-x) (x, dx) _
#s7_capability constSmul
  ∀ x dx c : ℝ, HasFwdDeriv ℝ (fun z => c • z) x (c • x) (x, dx) _
#s7_capability norm
  ∀ (x dx e de : ℝ) (f : ℝ → ℝ) (g' : ℝ →L[ℝ] ℝ),
    HasFwdDeriv ℝ f x e (x, dx) (e, de) →
    HasFDerivAt (fun y : ℝ => ‖y‖) g' e →
    HasFwdDeriv ℝ (fun z => ‖f z‖) x ‖e‖ (x, dx) _
#s7_capability sum
  ∀ (u : Finset (Fin 3)) (x dx : ℝ),
    HasFwdDeriv ℝ (∑ _i ∈ u, fun z : ℝ => z) x (∑ _i ∈ u, x) (x, dx) _

opaque s7Outer : ℝ → ℝ
opaque s7Inner : ℝ → ℝ
#s7_capability comp
  ∀ (x dx dy dz : ℝ),
    HasFwdDeriv ℝ s7Inner x (s7Inner x) (x, dx) (s7Inner x, dy) →
    HasFwdDeriv ℝ s7Outer (s7Inner x) (s7Outer (s7Inner x))
      (s7Inner x, dy) (s7Outer (s7Inner x), dz) →
    HasFwdDeriv ℝ (fun z => s7Outer (s7Inner z)) x
      (s7Outer (s7Inner x)) (x, dx) _
#s7_capability pi
  ∀ x dx : ℝ, HasFwdDeriv ℝ (fun z => fun _ : Fin 2 => z) x (fun _ : Fin 2 => x) (x, dx) _
#s7_capability autoParam
  ∀ x dx : ℝ, HasFwdDeriv ℝ s7AutoFn x (-x) (x, dx) _

private def metaStateSignature : MetaM (Nat × Nat × Nat × Nat × Nat) := do
  let state ← getMCtx
  pure (state.mvarCounter, state.decls.toList.length, state.eAssignment.toList.length,
    state.lAssignment.toList.length, state.dAssignment.toList.length)

private def publicSymFailure (goal output : MVarId) (stepLimit : Bool) : TermElabM String := do
  let before ← metaStateSignature
  let tactic ← if stepLimit then `(tactic| fwd_deriv_sym (maxSteps := 0))
    else `(tactic| fwd_deriv_sym (maxDepth := 0))
  let message ← try
      discard <| Lean.Elab.Tactic.run goal (Lean.Elab.Tactic.evalTactic tactic)
      pure "unexpected success"
    catch ex => ex.toMessageData.toString
  if ← goal.isAssigned then throwError "failed public Sym tactic assigned its goal"
  if ← output.isAssigned then throwError "failed public Sym tactic assigned its output"
  unless (← metaStateSignature) == before do
    throwError "failed public Sym tactic did not restore exact Meta state"
  pure message

-- Limits are deterministic through the public tactic and preserve exact caller state.
elab "#s7_limit " depth:num " / " steps:num type:term : command =>
  runTermElabM fun _ => do
    unless (depth.getNat == 0) != (steps.getNat == 0) do
      throwError "S7 limit fixture must set exactly one limit to zero"
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let run := do
      let args := target.getAppArgs
      let output ← mkFreshExprMVar (some (← inferType args[18]!))
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkAppN target.getAppFn (args.set! 18 output))
      publicSymFailure goal.mvarId! output.mvarId! (steps.getNat == 0)
    let first ← run
    let second ← run
    unless first == second do throwError "Sym bounded failure is nondeterministic"
    let expected := if steps.getNat == 0 then "primary reason: step limit reached"
      else "primary reason: depth limit reached"
    unless first.contains expected && first.contains "attempted rules:" &&
        first.contains "limits:" do
      throwError "Sym bounded failure changed:\n{first}"

variable (limitX limitDx : ℝ)
#s7_limit 0 / 100 HasFwdDeriv ℝ (fun z => z + z) limitX (limitX + limitX) (limitX, limitDx) _
#s7_limit 100 / 0 HasFwdDeriv ℝ (fun z => z + z) limitX (limitX + limitX) (limitX, limitDx) _

private partial def expressionConstants : Expr → Array Name
  | .const name _ => #[name]
  | .app f a => expressionConstants f ++ expressionConstants a
  | .lam _ t b _ | .forallE _ t b _ => expressionConstants t ++ expressionConstants b
  | .letE _ t v b _ => expressionConstants t ++ expressionConstants v ++ expressionConstants b
  | .mdata _ b | .proj _ _ b => expressionConstants b
  | _ => #[]

private partial def auditSymCallPath (forbidden : Array Name) (pending : List Name)
    (visited : Std.HashSet Name := {}) : MetaM Unit := match pending with
  | [] => pure ()
  | name :: rest => do
    if visited.contains name then auditSymCallPath forbidden rest visited
    else
      let visited := visited.insert name
      if forbidden.contains name then throwError "Sym production call path reaches legacy search {name}"
      let info ← getConstInfo name
      let children := info.value?.map expressionConstants |>.getD #[] |>.filter fun child =>
        child.toString.startsWith "NumLean.Tactic.FwdDerivSym" || forbidden.contains child
      auditSymCallPath forbidden (children.toList ++ rest) visited

-- Traverse the Sym-owned production call graph and reject every edge to legacy search.
run_meta do
  let forbidden := #[``NumLean.Tactic.FwdDeriv.synthesizeMVar,
    ``NumLean.Tactic.FwdDeriv.synthesize, ``NumLean.Tactic.FwdDeriv.dispatchStructural]
  auditSymCallPath forbidden [``NumLean.Tactic.FwdDerivSym.synthesizeAndCommit,
    ``NumLean.Tactic.FwdDerivSym.runPipeline]

end NumLean.Tactic.FwdDerivSym.S7EquivalenceTest
