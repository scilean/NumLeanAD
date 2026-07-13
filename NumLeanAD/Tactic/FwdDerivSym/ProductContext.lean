import NumLeanAD.Tactic.FwdDerivSym.Dependency
import NumLeanAD.AD.ProductProjection

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

structure ProjectionRecipe where
  scalar : Expr
  selectedSlots : Array Nat
  selectedLeaves : Array Expr
  primalProductType : Option Expr
  tangentProductType : Option Expr
  primalLeafTypes : Array Expr
  tangentLeafTypes : Array Expr
  leafNormedAddCommGroups : Array Expr
  leafNormedSpaces : Array Expr
  leafTopologies : Array Expr
  leafFiberedAddTorsors : Array Expr
  leafSpaces : Array Expr
  sourceSpace : Expr
  sourceVAddCompatibility : Expr
  projectedSpace : Expr
  paths : Array (Array Bool)
  compressedX : Option Expr
  compressedXdx : Option Expr
  restrictedBody : Expr
  replacementNodes : Nat
  pointerReuse : Nat
  deriving Inhabited

/-- Nested projection-planning diagnostics. These phases are disjoint within recipe construction. -/
structure ProjectionBuildStats where
  exactStructureNs : Nat := 0
  parallelDescriptorNs : Nat := 0
  sourceStructureDecompositionNs : Nat := 0
  productProgramNs : Nat := 0
  replacementNs : Nat := 0
  compatibilityNs : Nat := 0
  deriving Inhabited, Repr

private def profileNow (enabled : Bool) : IO Nat :=
  if enabled then IO.monoNanosNow else pure 0

private def profileElapsed (enabled : Bool) (start : Nat) : IO Nat :=
  if enabled then (· - start) <$> IO.monoNanosNow else pure 0

private def rightAssociated (values : Array Expr) : Lean.Meta.Sym.SymM (Option Expr) := do
  if values.isEmpty then return none
  let mut result := values.back!
  for i in [0:values.size - 1] do
    result ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.mk #[values[values.size - 2 - i]!, result])
  return some (← Lean.Meta.Sym.shareCommon result)

private def rightAssociatedTypes (types : Array Expr) : Lean.Meta.Sym.SymM (Option Expr) := do
  if types.isEmpty then return none
  let mut result := types.back!
  for i in [0:types.size - 1] do
    result ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod #[types[types.size - 2 - i]!, result])
  return some (← Lean.Meta.Sym.shareCommon result)

private def projectIndex (root : Expr) (size index : Nat) : Lean.Meta.Sym.SymM Expr := do
  let mut value := root
  for _ in [:index] do value ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.snd #[value])
  if index + 1 < size then Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.fst #[value])
  else Lean.Meta.Sym.shareCommon value

private def sharedType (e : Expr) : Lean.Meta.Sym.SymM Expr := do
  let e ← Lean.Meta.Sym.shareCommon e
  Lean.Meta.Sym.shareCommon (← Lean.Meta.Sym.inferType e)

private partial def flattenParallelType (label : String) (expected : Nat) (root : Expr) :
    Lean.Meta.Sym.SymM (Array Expr) := do
  if expected == 0 then
    throwError "fwd_deriv_sym: malformed {label} product topology: expected at least one leaf"
  let rec loop (remaining : Nat) (current : Expr) (result : Array Expr) := do
    let current ← Lean.Meta.Sym.shareCommon current
    if remaining == 1 then return result.push current
    let current ← Lean.Meta.Sym.unfoldReducible current
    let args := current.getAppArgs
    unless current.isAppOfArity ``Prod 2 && args.size == 2 do
      throwError "fwd_deriv_sym: malformed {label} product topology: expected a right-associated product with {expected} leaves"
    loop (remaining - 1) args[1]! (result.push args[0]!)
  loop expected root #[]

structure ParallelProductDescriptor where
  primalLeafTypes : Array Expr
  tangentLeafTypes : Array Expr
  tangentLeaves : Array Expr
  deriving Inhabited

private def buildParallelDescriptor (context : ProductContext) (xdx : Expr) :
    Lean.Meta.Sym.SymM ParallelProductDescriptor := do
  let xdx ← Lean.Meta.Sym.shareCommon xdx
  let xdxType ← sharedType xdx
  unless xdxType.isAppOfArity ``Prod 2 do
    throwError "fwd_deriv_sym: malformed dual input topology: expected a primal/tangent pair"
  let point ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.fst #[xdx])
  let tangent ← Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.snd #[xdx])
  let primalLeafTypes ← context.leaves.mapM sharedType
  let primalRootType ← sharedType context.root
  let pointType ← sharedType point
  unless ← isDefEq pointType primalRootType do
    throwError "fwd_deriv_sym: malformed primal product topology: dual input point type differs from context"
  let expectedPrimalType := (← rightAssociatedTypes primalLeafTypes).get!
  unless ← isDefEq primalRootType expectedPrimalType do
    throwError "fwd_deriv_sym: malformed primal product topology: context type does not match its right spine"
  let tangentRootType ← sharedType tangent
  let tangentLeafTypes ← flattenParallelType "tangent" context.leaves.size tangentRootType
  let mut tangentLeaves := #[]
  for i in [:context.leaves.size] do
    let tangentLeaf ← projectIndex tangent context.leaves.size i
    let actualType ← sharedType tangentLeaf
    unless ← isDefEq actualType tangentLeafTypes[i]! do
      throwError "fwd_deriv_sym: malformed tangent product topology at leaf {i}"
    tangentLeaves := tangentLeaves.push tangentLeaf
  pure { primalLeafTypes, tangentLeafTypes, tangentLeaves }

private def coherenceError (detail : MessageData) : Lean.Meta.Sym.SymM α :=
  throwError "fwd_deriv_sym: product calculus coherence rejection: {detail}"

private def splitProductStructure (label : String) (constructor : Name) (root : Expr) :
    Lean.Meta.Sym.SymM (Expr × Expr) := do
  let reduced ← Lean.Meta.Sym.unfoldReducible root
  unless reduced.getAppFn.constName? == some constructor do
    coherenceError m!"{label} is not the componentwise {constructor} constructor; found {reduced.getAppFn.constName?}"
  let args := reduced.getAppArgs
  if args.size < 2 then coherenceError m!"malformed {label} constructor"
  pure (args[args.size - 2]!, args[args.size - 1]!)

private partial def flattenProductStructure (label : String) (constructor : Name)
    (count : Nat) (root : Expr) : Lean.Meta.Sym.SymM (Array Expr) := do
  if count == 0 then coherenceError m!"empty {label} product"
  if count == 1 then return #[root]
  let (left, right) ← splitProductStructure label constructor root
  pure (#[left] ++ (← flattenProductStructure label constructor (count - 1) right))

private def standardSelfTorsor (tangent point ng : Expr) : Lean.Meta.Sym.SymM Expr := do
  unless ← isDefEq tangent point do
    coherenceError "homogeneous self torsor has different point and tangent types"
  let applyProjection (name : Name) (arg : Expr) := do
    let mut type ← inferType (← mkConstWithFreshMVarLevels name)
    let mut count := 0
    while type.isForall do
      let .forallE _ binderType body _ := type | unreachable!
      let value ← mkFreshExprMVar binderType
      type := body.instantiate1 value
      count := count + 1
    let options := (Array.replicate count none).set! (count - 1) (some arg)
    mkAppOptM name options
  let addCommGroup ← applyProjection ``NormedAddCommGroup.toAddCommGroup ng
  let addGroup ← applyProjection ``AddCommGroup.toAddGroup addCommGroup
  Lean.Meta.Sym.shareCommon (← mkAppOptM ``NumLean.instFiberedAddTorsor
    #[some tangent, some addGroup])

private partial def flattenFiberedAddTorsors (count offset : Nat) (root : Expr)
    (tangents points ngs : Array Expr) : Lean.Meta.Sym.SymM (Array Expr) := do
  if count == 0 then coherenceError "empty FiberedAddTorsor product"
  if count == 1 then return #[root]
  let reduced ← Lean.Meta.Sym.unfoldReducible root
  if reduced.getAppFn.constName? == some ``FiberedAddTorsor.instProd then
    let args := reduced.getAppArgs
    if args.size < 2 then coherenceError "malformed FiberedAddTorsor product constructor"
    let left := args[args.size - 2]!
    let right := args[args.size - 1]!
    pure (#[left] ++ (← flattenFiberedAddTorsors (count - 1) (offset + 1) right
      tangents points ngs))
  else if reduced.getAppFn.constName? == some ``NumLean.instFiberedAddTorsor then
    let mut result := #[]
    for i in [:count] do
      let j := offset + i
      result := result.push (← standardSelfTorsor tangents[j]! points[j]! ngs[j]!)
    pure result
  else
    coherenceError m!"FiberedAddTorsor is neither the componentwise {``FiberedAddTorsor.instProd} constructor nor the standard homogeneous {``NumLean.instFiberedAddTorsor} constructor; found {reduced.getAppFn.constName?}"

private def mkVAddCompatibility (componentwise original : Expr) : Lean.Meta.Sym.SymM Expr := do
  let compatibilityType ← mkAppM ``FiberedAddTorsor.VAddCompatible
    #[componentwise, original]
  let proof ← mkFreshExprMVar compatibilityType
  let goals ← proof.mvarId!.apply (← mkConstWithFreshMVarLevels
    ``FiberedAddTorsor.VAddCompatible.mk)
  let [fieldId] := goals | coherenceError "malformed VAddCompatible constructor"
  let fieldType ← fieldId.getType
  let witness ← forallTelescope fieldType fun args body => do
    let equality ← mkAppM ``Eq.refl #[body.getAppArgs[1]!]
    mkLambdaFVars args equality
  fieldId.assign witness
  let proof ← instantiateMVars proof
  if proof.hasExprMVar || proof.hasLevelMVar then
    coherenceError "unclosed source torsor compatibility witness"
  Lean.Meta.Sym.shareCommon proof

private def exactProductSpace (scalar field tangent point ng ns top torsor : Expr) :
    Lean.Meta.Sym.SymM Expr := do
  let applyProjection (name : Name) (arg : Expr) := do
    let mut type ← inferType (← mkConstWithFreshMVarLevels name)
    let mut count := 0
    while type.isForall do
      let .forallE _ binderType body _ := type | unreachable!
      let value ← mkFreshExprMVar binderType
      type := body.instantiate1 value
      count := count + 1
    let options := (Array.replicate count none).set! (count - 1) (some arg)
    mkAppOptM name options
  let addCommGroup ← applyProjection ``NormedAddCommGroup.toAddCommGroup ng
  let addGroup ← applyProjection ``AddCommGroup.toAddGroup addCommGroup
  let semi ← applyProjection ``NormedAddCommGroup.toSeminormedAddCommGroup ng
  let pseudo ← applyProjection ``SeminormedAddCommGroup.toPseudoMetricSpace semi
  let uniform ← applyProjection ``PseudoMetricSpace.toUniformSpace pseudo
  let tangentTop ← applyProjection ``UniformSpace.toTopologicalSpace uniform
  let mut topoType ← mkConstWithFreshMVarLevels
    ``FiberedAddTorsor.TopologicalFiberedAddTorsor
  for arg in #[tangent, point, addGroup, tangentTop, top] do topoType := mkApp topoType arg
  let topo ← synthInstance topoType
  let raw ← applyProjection
    ``FiberedAddTorsor.TopologicalFiberedAddTorsor.toFiberedAddTorsor topo
  unless ← isDefEq raw torsor do
    coherenceError "the available topological torsor does not own the exact target torsor"
  let fixed : Std.HashMap Name Expr := ({} : Std.HashMap Name Expr)
    |>.insert `𝕜 scalar |>.insert `TX tangent |>.insert `X point
    |>.insert `ng ng |>.insert `ns ns |>.insert `top top |>.insert `torsor topo
  let mut term ← mkConstWithFreshMVarLevels ``NumLean.ProductSpace.of
  let mut type ← inferType term
  while type.isForall do
    let .forallE name binderType body _ := type | unreachable!
    let arg := fixed[name]?.getD field
    unless ← isDefEq (← inferType arg) binderType do
      coherenceError m!"exact ProductSpace.of field {name} has an incompatible type"
    term := mkApp term arg
    type := body.instantiate1 arg
  let closed ← instantiateMVars term
  if closed.hasExprMVar || closed.hasLevelMVar then coherenceError "unclosed exact leaf descriptor"
  Lean.Meta.Sym.shareCommon closed

private def productSpaceProd (left right : Expr) : Lean.Meta.Sym.SymM Expr := do
  Lean.Meta.Sym.shareCommon (← mkAppM ``NumLean.ProductSpace.prod #[left, right])

private def foldProductSpaces (spaces : Array Expr) : Lean.Meta.Sym.SymM Expr := do
  let mut result := spaces.back!
  for i in [0:spaces.size - 1] do
    result ← productSpaceProd spaces[spaces.size - 2 - i]! result
  pure result

def productSpaceField (name : Name) (space : Expr) : Lean.Meta.Sym.SymM Expr := do
  Lean.Meta.Sym.shareCommon (← mkAppM name #[space])

private structure ExactProductDescriptor where
  normedAddCommGroups : Array Expr
  normedSpaces : Array Expr
  topologies : Array Expr
  fiberedAddTorsors : Array Expr
  spaces : Array Expr
  sourceSpace : Expr
  sourceVAddCompatibility : Expr

private structure ExactLeafKey where
  scalar : Lean.Meta.Sym.ExprPtr
  field : Lean.Meta.Sym.ExprPtr
  tangent : Lean.Meta.Sym.ExprPtr
  point : Lean.Meta.Sym.ExprPtr
  normedAddCommGroup : Lean.Meta.Sym.ExprPtr
  normedSpace : Lean.Meta.Sym.ExprPtr
  topology : Lean.Meta.Sym.ExprPtr
  fiberedAddTorsor : Lean.Meta.Sym.ExprPtr
  deriving BEq, Hashable

private def buildExactProductDescriptor (context : ProductContext)
    (parallel : ParallelProductDescriptor) (profile memoExactLeaves : Bool) :
    Lean.Meta.Sym.SymM (ExactProductDescriptor × Nat × Nat × Nat × Nat) := do
  let some structures := context.structures?
    | coherenceError "projection context has no exact HasFwdDeriv structures"
  let some sourceTangent := context.sourceTangent?
    | coherenceError "projection context has no exact source tangent type"
  let some sourcePoint := context.sourcePoint?
    | coherenceError "projection context has no exact source point type"
  let some scalar := context.scalar?
    | coherenceError "projection context has no exact scalar type"
  let count := context.leaves.size
  let decompositionStart ← profileNow profile
  let ngs ← flattenProductStructure "NormedAddCommGroup" ``Prod.normedAddCommGroup count
    structures.sourceNormedAddCommGroup
  let nss ← flattenProductStructure "NormedSpace" ``Prod.normedSpace count
    structures.sourceNormedSpace
  let tops ← flattenProductStructure "topology" ``instTopologicalSpaceProd count
    structures.sourceTopology
  let torsors ← flattenFiberedAddTorsors count 0 structures.sourceFiberedAddTorsor
    parallel.tangentLeafTypes parallel.primalLeafTypes ngs
  let sourceStructureDecompositionNs ← profileElapsed profile decompositionStart
  let productStart ← profileNow profile
  let mut spaces := #[]
  let mut leafCache : Std.HashMap ExactLeafKey Expr := {}
  for i in [:count] do
    let key : ExactLeafKey := {
      scalar := { expr := scalar }
      field := { expr := structures.field }
      tangent := { expr := parallel.tangentLeafTypes[i]! }
      point := { expr := parallel.primalLeafTypes[i]! }
      normedAddCommGroup := { expr := ngs[i]! }
      normedSpace := { expr := nss[i]! }
      topology := { expr := tops[i]! }
      fiberedAddTorsor := { expr := torsors[i]! } }
    let space ← match if memoExactLeaves then leafCache[key]? else none with
      | some space => pure space
      | none => do
        let tangent := parallel.tangentLeafTypes[i]!
        let point := parallel.primalLeafTypes[i]!
        exactProductSpace scalar structures.field tangent point ngs[i]! nss[i]! tops[i]! torsors[i]!
    leafCache := leafCache.insert key space
    spaces := spaces.push space
  let sourceSpace ← foldProductSpaces spaces
  let productProgramNs ← profileElapsed profile productStart
  let structureStart ← profileNow profile
  let checks := #[(``NumLean.ProductSpace.Tangent, sourceTangent),
    (``NumLean.ProductSpace.Point, sourcePoint),
    (``NumLean.ProductSpace.normedAddCommGroup, structures.sourceNormedAddCommGroup),
    (``NumLean.ProductSpace.normedSpace, structures.sourceNormedSpace),
    (``NumLean.ProductSpace.topologicalSpace, structures.sourceTopology)]
  for (field, expected) in checks do
    unless ← isDefEq (← productSpaceField field sourceSpace) expected do
      coherenceError m!"refolded root field {field} differs from the exact HasFwdDeriv argument"
  let sourceTorsor ← productSpaceField ``NumLean.ProductSpace.fiberedAddTorsor sourceSpace
  let exactStructureNs ← profileElapsed profile structureStart
  let compatibilityStart ← profileNow profile
  let sourceVAddCompatibility ←
    mkVAddCompatibility sourceTorsor structures.sourceFiberedAddTorsor
  let compatibilityNs ← profileElapsed profile compatibilityStart
  pure (⟨ngs, nss, tops, torsors, spaces, sourceSpace, sourceVAddCompatibility⟩,
    exactStructureNs, sourceStructureDecompositionNs, productProgramNs, compatibilityNs)

private partial def replacementWork (slots : Std.HashMap FVarId Nat) (bits : DependencyBits)
    (e : Expr) (seen : PHashSet Lean.Meta.Sym.ExprPtr) : Nat × Nat × PHashSet Lean.Meta.Sym.ExprPtr :=
  let ptr : Lean.Meta.Sym.ExprPtr := { expr := e }
  if seen.contains ptr then (0, 1, seen) else
    let seen := seen.insert ptr
    let own := match e with
      | .fvar id => if let some slot := slots[id]? then if bits.contains slot then 1 else 0 else 0
      | _ => 0
    let children := match e with
      | .app f a => #[f, a]
      | .lam _ t b _ | .forallE _ t b _ => #[t, b]
      | .letE _ t v b _ => #[t, v, b]
      | .mdata _ b | .proj _ _ b => #[b]
      | _ => #[]
    children.foldl (init := (own, 0, seen)) fun (nodes, reuse, seen) child =>
      let (childNodes, childReuse, seen) := replacementWork slots bits child seen
      (nodes + childNodes, reuse + childReuse, seen)

/-- Reflect dependency bits and exact product structures, optionally timing nested construction. -/
def buildProjectionRecipeProfiled (context : ProductContext) (bits : DependencyBits) (xdx y : Expr)
    (profile memoExactLeaves : Bool) :
    Lean.Meta.Sym.SymM (ProjectionRecipe × ProjectionBuildStats) := do
  let y ← Lean.Meta.Sym.shareCommon y
  let typeStart ← profileNow profile
  let descriptor ← buildParallelDescriptor context xdx
  let parallelDescriptorNs ← profileElapsed profile typeStart
  let (exact, exactStructureNs, sourceStructureDecompositionNs, exactProductNs,
      compatibilityNs) ← buildExactProductDescriptor context descriptor profile memoExactLeaves
  let productStart ← profileNow profile
  let scalar := context.scalar?.get!
  let mut selectedSlots := #[]
  let mut selectedLeaves := #[]
  let mut pointTypes := #[]
  let mut tangentTypes := #[]
  let mut tangents := #[]
  let mut paths := #[]
  for i in [:context.leaves.size] do
    if bits.contains i then
      let leaf := context.leaves[i]!
      let tangentLeaf := descriptor.tangentLeaves[i]!
      selectedSlots := selectedSlots.push i
      selectedLeaves := selectedLeaves.push leaf
      pointTypes := pointTypes.push descriptor.primalLeafTypes[i]!
      tangentTypes := tangentTypes.push descriptor.tangentLeafTypes[i]!
      tangents := tangents.push tangentLeaf
      paths := paths.push (Array.replicate i false |>.push (i + 1 < context.leaves.size))
  let primalProductType ← rightAssociatedTypes pointTypes
  let tangentProductType ← rightAssociatedTypes tangentTypes
  let compressedX ← rightAssociated selectedLeaves
  let compressedTangent ← rightAssociated tangents
  let compressedXdx ← match compressedX, compressedTangent with
    | some x, some dx => some <$> (Lean.Meta.Sym.shareCommon (← mkAppM ``Prod.mk #[x, dx]))
    | _, _ => pure none
  let selectedSpaces := selectedSlots.map fun i => exact.spaces[i]!
  let projectedSpace ← if selectedSpaces.isEmpty then
      coherenceError "empty projected ProductSpace"
    else foldProductSpaces selectedSpaces
  let productProgramNs := exactProductNs + (← profileElapsed profile productStart)
  let replacementStart ← profileNow profile
  let restrictedBody ← match primalProductType with
    | none => pure y
    | some type => withLocalDeclD `x type fun x => do
      let replacements ← selectedSlots.mapIdxM fun j _ => projectIndex x selectedSlots.size j
      let body ← Lean.Meta.Sym.replaceS y fun e _ => do
        match e with
        | .fvar id =>
          match context.slots[id]? with
          | some slot =>
            match selectedSlots.findIdx? (· == slot) with
            | some j => pure (some replacements[j]!)
            | none => pure none
          | none => pure none
        | _ => pure none
      let body ← Lean.Meta.Sym.shareCommon body
      Lean.Meta.Sym.shareCommon (← mkLambdaFVars #[x] body)
  let replacementNs ← profileElapsed profile replacementStart
  let (replacementNodes, pointerReuse, _) := replacementWork context.slots bits y {}
  let recipe := ProjectionRecipe.mk scalar selectedSlots selectedLeaves primalProductType tangentProductType
    descriptor.primalLeafTypes descriptor.tangentLeafTypes exact.normedAddCommGroups
    exact.normedSpaces exact.topologies exact.fiberedAddTorsors exact.spaces exact.sourceSpace
    exact.sourceVAddCompatibility projectedSpace paths
    compressedX compressedXdx restrictedBody replacementNodes pointerReuse
  let expressions := (#[recipe.primalProductType, recipe.tangentProductType, recipe.compressedX,
      recipe.compressedXdx].filterMap id).push recipe.restrictedBody
  for expression in expressions do
    expression.checkMaxShared "fwd_deriv_sym recipe expression"
  let stats : ProjectionBuildStats := {
    exactStructureNs := exactStructureNs
    parallelDescriptorNs := parallelDescriptorNs
    sourceStructureDecompositionNs := sourceStructureDecompositionNs
    productProgramNs := productProgramNs
    replacementNs := replacementNs
    compatibilityNs := compatibilityNs }
  pure (recipe, stats)

/-- Unprofiled recipe construction used by diagnostics and focused tests. -/
def buildProjectionRecipe (context : ProductContext) (bits : DependencyBits) (xdx y : Expr) :
    Lean.Meta.Sym.SymM ProjectionRecipe :=
  (·.1) <$> buildProjectionRecipeProfiled context bits xdx y false true

private partial def leafProjection (spaces : Array Expr) (index : Nat) :
    Lean.Meta.Sym.SymM Expr := do
  if spaces.size == 1 then
    return ← Lean.Meta.Sym.shareCommon
      (← mkAppM ``NumLean.ProductProjection.id #[spaces[0]!])
  let rest := spaces.extract 1 spaces.size
  let restSpace ← foldProductSpaces rest
  if index == 0 then
    Lean.Meta.Sym.shareCommon
      (← mkAppM ``NumLean.ProductProjection.fst #[spaces[0]!, restSpace])
  else
    let snd ← Lean.Meta.Sym.shareCommon
      (← mkAppM ``NumLean.ProductProjection.snd #[spaces[0]!, restSpace])
    let selected ← leafProjection rest (index - 1)
    Lean.Meta.Sym.shareCommon (← mkAppM ``NumLean.ProductProjection.comp #[selected, snd])

/-- Build the reviewed typed projection program described by an S2 recipe. -/
def buildProductProjectionProgram (recipe : ProjectionRecipe) :
    Lean.Meta.Sym.SymM Expr := do
  unless !recipe.selectedSlots.isEmpty &&
      recipe.primalLeafTypes.size == recipe.tangentLeafTypes.size do
    throwError "fwd_deriv_sym: malformed nonempty projection descriptor"
  let spaces := recipe.leafSpaces
  let mut selected := #[]
  for slot in recipe.selectedSlots do selected := selected.push (← leafProjection spaces slot)
  let mut result := selected.back!
  for i in [0:selected.size - 1] do
    result ← Lean.Meta.Sym.shareCommon (← mkAppM ``NumLean.ProductProjection.prodMk
      #[selected[selected.size - 2 - i]!, result])
  pure result

end NumLean.Tactic.FwdDerivSym
