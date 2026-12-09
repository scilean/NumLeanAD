/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Hello
public import NumLeanADGradBench.Llsq
public import NumLeanADGradBench.Lse
public import NumLeanADGradBench.Ode
public import NumLeanADGradBench.Det
public import NumLeanADGradBench.KMeans
public import NumLeanADGradBench.Gmm
public import NumLeanADGradBench.Lstm
public import NumLeanADGradBench.Ba
public import NumLeanADGradBench.Ht
public import NumLeanADGradBench.Saddle
public import NumLeanADGradBench.Particle
public import Lean.Data.Json

@[expose] public section

/-!
# GradBench inputs as `Float64` tensors

Decoders from `Lean.Json` (the `input` of a GradBench `evaluate` message, or the `input` field of
a reference file) into `Float64` tensors, and `prepare`, which turns `(module, function, input)`
into the primal as a closure with an encoder of its result in the shape the eval expects
(`evals/<eval>/README.md`). Shared by the GradBench tool (`Benchmarks/NumLeanADGradBenchTool.lean`), the
reference checks and the timing harness.
-/

namespace NumLeanADGradBench

open Lean NumLean

/-- Lift a decoding result into `IO` (a `userError`). -/
def ofExcept {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

/-- A JSON number as a `Float`. -/
def getFloat (j : Json) : Except String Float := (·.toFloat) <$> j.getNum?

/-- A JSON array of numbers. -/
def getFloats (j : Json) : Except String (Array Float) := do (← j.getArr?).mapM getFloat

/-- A JSON array of integers. -/
def getInts (j : Json) : Except String (Array Int) := do (← j.getArr?).mapM Json.getInt?

/-- A JSON array of arrays of numbers: the rows, not yet checked for a common width. -/
def getRows (j : Json) : Except String (Array (Array Float)) := do (← j.getArr?).mapM getFloats

/-- Field `name` of a JSON object. -/
def getField (j : Json) (name : String) : Except String Json := j.getObjVal? name

/-- The input `field` of a reference file. -/
def getInput (j : Json) (field : String) : Except String Json :=
  j.getObjVal? "input" >>= (·.getObjVal? field)

/-- The output `field` of a reference file. -/
def getOutput (j : Json) (field : String) : Except String Json :=
  j.getObjVal? "outputs" >>= (·.getObjVal? field)

/-! Decoders into tensors. Every size is checked and a mismatch is an error: no padding. -/

/-- `Float64^[a.size]` from an array. -/
def ofArray (a : Array Float) : Float64^[a.size] :=
  Tensor.ofFn fun i => a[i]

/-- `Float64^[a.size - 1 + 1]` from a nonempty array, for the primals on `R^[n + 1]`. -/
def ofArrayPos (a : Array Float) (h : 0 < a.size) : Float64^[a.size - 1 + 1] :=
  Tensor.ofFn fun i => a[i.val]'(by have := i.isLt; omega)

/-- `Float64^[n]` from an array of exactly `n` numbers. -/
def vectorOf (what : String) (a : Array Float) (n : Nat) : Except String (Float64^[n]) :=
  if h : a.size = n then .ok (Tensor.ofFn fun i => a[i.val]'(by omega))
  else .error s!"{what}: expected {n} entries, got {a.size}"

/-- `Float64^[r, c]` from `r` rows of exactly `c` numbers (a ragged row is an error). -/
def matrixOf (what : String) (rows : Array (Array Float)) (r c : Nat) :
    Except String (Float64^[r, c]) :=
  if hr : rows.size = r then
    if hc : ∀ i : Fin rows.size, rows[i].size = c then
      .ok (Tensor.ofFn fun ij =>
        let i : Fin rows.size := ⟨ij.1.val, by omega⟩
        rows[i][ij.2.val]'(by rw [hc i]; exact ij.2.isLt))
    else .error s!"{what}: ragged rows, expected width {c}"
  else .error s!"{what}: expected {r} rows, got {rows.size}"

/-- `gmm`'s `l`: `r` rows of `d (d − 1) / 2` numbers, each the storage of the packed strict lower
triangle `Float64^[LTri d]` (`Gmm.LTri`: its numbering is the input's). -/
def triMatrixOf (what : String) (rows : Array (Array Float)) (r d : Nat) :
    Except String (Float64^[r, LTri d]) := do
  let m ← matrixOf what rows r (Gmm.triSize d)
  return m.reindex rfl

/-- `Float64^[r, c]` from a flat row-major array of exactly `r · c` numbers. -/
def matrixOfFlat (what : String) (a : Array Float) (r c : Nat) : Except String (Float64^[r, c]) :=
  if h : a.size = r * c then
    .ok (Tensor.ofFn fun ij => a[ij.1.val * c + ij.2.val]'(by
      rw [h]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right ij.1.isLt ij.2.isLt))
  else .error s!"{what}: expected {r * c} entries, got {a.size}"

/-- `Float64^[n1, n2, n3]` from a JSON `[[[…]]]` of exactly those sizes. -/
def tensor3Of (what : String) (j : Json) (n1 n2 n3 : Nat) :
    Except String (Float64^[n1, n2, n3]) := do
  let mats ← (← j.getArr?).mapM getRows
  if h1 : mats.size = n1 then
    if h2 : ∀ i : Fin mats.size, mats[i].size = n2 then
      if h3 : ∀ i : Fin mats.size, ∀ k : Fin mats[i].size, mats[i][k].size = n3 then
        return Tensor.ofFn fun idx =>
          let i : Fin mats.size := ⟨idx.1.val, by omega⟩
          let k : Fin mats[i].size := ⟨idx.2.1.val, by rw [h2 i]; exact idx.2.1.isLt⟩
          mats[i][k][idx.2.2.val]'(by rw [h3 i k]; exact idx.2.2.isLt)
      else throw s!"{what}: ragged rows, expected width {n3}"
    else throw s!"{what}: expected {n2} rows per matrix"
  else throw s!"{what}: expected {n1} matrices, got {mats.size}"

/-- `lstm`'s `main_params`, `2l` rows of `4b` numbers (`[layer, weight|bias]` rows, `[gate, j]`
columns), as `Float64^[l, 2, 4, b]`; the row/column arithmetic is the JSON layout. -/
def mainParamsOf (rows : Array (Array Float)) (l b : Nat) : Except String (Float64^[l, 2, 4, b]) := do
  let M ← matrixOf "main_params" rows (2 * l) (4 * b)
  return Tensor.ofFn fun idx =>
    M[(⟨idx.1.val * 2 + idx.2.1.val, by omega⟩ : Fin (2 * l)),
      (⟨idx.2.2.1.val * b + idx.2.2.2.val,
        Nat.mul_add_lt_mul_of_lt_of_lt_right idx.2.2.1.isLt idx.2.2.2.isLt⟩ : Fin (4 * b))]

/-- `lstm`'s `state`, `2l` rows of `b` (`[layer, hidden|cell]` rows), as `Float64^[l, 2, b]`. -/
def stateOf (rows : Array (Array Float)) (l b : Nat) : Except String (Float64^[l, 2, b]) := do
  let M ← matrixOf "state" rows (2 * l) b
  return Tensor.ofFn fun idx => M[(⟨idx.1.val * 2 + idx.2.1.val, by omega⟩ : Fin (2 * l)), idx.2.2]

/-- A checked lookup table from `Nat` entries (`Tensor.LookupMap.mk?`). -/
def mkLookup (m n : Nat) (a : Array Nat) : IO (Tensor.LookupMap m n) := do
  let err := IO.userError s!"lookup table of {a.size} entries is not a map Fin {m} → Fin {n}"
  if h : a.size = m then
    match Tensor.LookupMap.mk? n (h ▸ IndexArray.ofArray a) with
    | some map => pure map
    | none => throw err
  else throw err

/-- The entries of a vector tensor. -/
def toArray {n : Nat} (x : Float64^[n]) : Array Float :=
  Array.ofFn fun (i : Fin n) => x[i]

/-- Row-major entries of a matrix tensor. -/
def toArrayMat {r c : Nat} (x : Float64^[r, c]) : Array Float :=
  (Array.ofFn fun (i : Fin r) => Array.ofFn fun (j : Fin c) => x[i, j]).flatten

/-- A vector tensor encodes as the JSON array of its entries. -/
instance {n : Nat} : ToJson (Float64^[n]) := ⟨fun x => toJson (toArray x)⟩

/-- A matrix tensor encodes as the flat JSON array of its row-major entries. -/
instance {r c : Nat} : ToJson (Float64^[r, c]) := ⟨fun x => toJson (toArrayMat x)⟩

/-- The entries of a tensor at any index type in the order of its `IndexType` (row-major for the
`R^[n₁, …, nₖ]` shapes). -/
def toArrayIdx {I : Type} {nI : Nat} [IndexType I nI] (x : Tensor Float64 I) : Array Float :=
  Array.ofFn fun (k : Fin nI) => x[(IndexType.fromFin k : I)]

/-- A matrix tensor as a JSON array of rows (the shape of `gmm`'s `mu`, `q`, `l`). -/
def toRows {r c : Nat} (x : Float64^[r, c]) : Json :=
  toJson (Array.ofFn fun (i : Fin r) => Array.ofFn fun (j : Fin c) => x[i, j])

/-- A GradBench module as the tool knows it: its name, the functions the tool implements, and the
primal among them (the one the reference checks and the timing driver run). -/
structure ModuleInfo where
  name : String
  functions : List String
  primal : String

/-- The twelve modules the tool implements, with the functions each serves (the primal and, where
the gradient is synthesized, the gradient); `particle` and `saddle` offer their four AD-mode
variants as one primal. -/
def registry : List ModuleInfo :=
  [⟨"hello", ["square", "double"], "square"⟩,
   ⟨"llsq", ["primal", "gradient"], "primal"⟩,
   ⟨"lse", ["primal", "gradient"], "primal"⟩,
   ⟨"ode", ["primal", "gradient"], "primal"⟩,
   ⟨"det", ["primal", "gradient"], "primal"⟩,
   ⟨"kmeans", ["cost", "dir"], "cost"⟩,
   ⟨"gmm", ["objective", "jacobian"], "objective"⟩,
   ⟨"lstm", ["objective", "jacobian"], "objective"⟩,
   ⟨"ba", ["objective", "jacobian"], "objective"⟩,
   ⟨"ht", ["objective", "jacobian"], "objective"⟩,
   ⟨"particle", ["rr", "ff", "fr", "rf"], "rr"⟩,
   ⟨"saddle", ["rr", "ff", "fr", "rf"], "rr"⟩]

/-- The registry entry of a module. -/
def findModule (name : String) : Option ModuleInfo := registry.find? (·.name = name)

/-- Does the tool implement `name`? -/
def isModule (name : String) : Bool := (findModule name).isSome

/-- A prepared function in two stages: applying it computes the result (the timed part, as
GradBench's C++ tools time `compute` alone) and captures it in a thunk; forcing the thunk encodes it
to `Json`. The thunk is a runtime object rather than a second `Unit →` argument because the compiler
eta-expands a function returning a function to its full arity, which would make the first
application a partial application doing no work. -/
abbrev Prepared := Unit → Thunk Json

/-- The encoding thunk of a computed result `r`, opaque to the compiler so that `r` is a strict
argument, computed where `stage` is applied, and not floated into the thunk's closure. -/
@[noinline, nospecialize] def stage {α : Type} (encode : α → Json) (r : α) : Thunk Json :=
  Thunk.mk fun _ => encode r

/-- The two stages of a computation `f` whose result encodes through `ToJson`. -/
def ready {α : Type} [ToJson α] (f : Unit → α) : Prepared := fun _ => stage toJson (f ())

/-- The timed application of a thunk, behind an opaque `IO` boundary so that the compiler neither
drops nor shares the pure `p ()` between iterations; `call p` for `p : Prepared` computes and
returns the encoding thunk, `call fun _ => t.get` forces it. -/
@[noinline] def call {α : Type} (p : Unit → α) : IO α := pure (p ())

/-- Decode `input` and select the primal of `module`/`function`; `none` for a module or a
function it does not know, an `IO` error if the input does not decode. -/
def prepare (module function : String) (input : Json) : IO (Option Prepared) := do
  match module, function with
  | "hello", "square" =>
    let x ← ofExcept (getFloat input)
    return some (ready fun _ => Hello.square (R := Float64) x)
  | "hello", "double" =>
    let x ← ofExcept (getFloat input)
    return some (ready fun _ => Hello.gradient (R := Float64) x)
  | "llsq", "primal" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    let n ← ofExcept (getField input "n" >>= Json.getNat?)
    let xs := ofArray x
    return some (ready fun _ => Llsq.primal xs n)
  | "llsq", "gradient" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    let n ← ofExcept (getField input "n" >>= Json.getNat?)
    let xs := ofArray x
    return some (ready fun _ => Llsq.gradient xs n)
  | "lse", "primal" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    if h : 0 < x.size then
      let xs := ofArrayPos x h
      return some (ready fun _ => Lse.primal xs)
    else throw (IO.userError "lse: empty input")
  | "lse", "gradient" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    if h : 0 < x.size then
      let xs := ofArrayPos x h
      return some (ready fun _ => Lse.gradient xs)
    else throw (IO.userError "lse: empty input")
  | "ode", "primal" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    let s ← ofExcept (getField input "s" >>= Json.getNat?)
    let xs := ofArray x
    return some (ready fun _ => Ode.primal xs s)
  | "ode", "gradient" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    let s ← ofExcept (getField input "s" >>= Json.getNat?)
    if h : 0 < x.size then
      let xs := ofArrayPos x h
      return some (ready fun _ => Ode.gradient xs s)
    else throw (IO.userError "ode: empty input")
  | "det", "primal" =>
    let a ← ofExcept (getField input "A" >>= getFloats)
    let ell ← ofExcept (getField input "ell" >>= Json.getNat?)
    let A ← ofExcept (matrixOfFlat "A" a ell ell)
    return some (ready fun _ => Det.primal ell A)
  | "det", "gradient" =>
    let a ← ofExcept (getField input "A" >>= getFloats)
    let ell ← ofExcept (getField input "ell" >>= Json.getNat?)
    match ell with
    | 0 => throw (IO.userError "det: the gradient of a 0 × 0 determinant has no entries")
    | m + 1 =>
      let A ← ofExcept (matrixOfFlat "A" a (m + 1) (m + 1))
      return some (ready fun _ => Det.gradient m A)
  | "kmeans", "cost" | "kmeans", "dir" =>
    let prow ← ofExcept (getField input "points" >>= getRows)
    let crow ← ofExcept (getField input "centroids" >>= getRows)
    let d := (prow.getD 0 #[]).size
    let P ← ofExcept (matrixOf "points" prow prow.size d)
    match crow.size with
    | 0 => throw (IO.userError "kmeans: no centroids")
    | k + 1 =>
      let C ← ofExcept (matrixOf "centroids" crow (k + 1) d)
      -- the `Float64` fast paths, the distances as kernel launches (`KMeans.costK_eq`, `dirK_eq`)
      if function = "cost" then
        return some (ready fun _ => KMeans.costK P C)
      else
        return some fun _ => stage toRows (KMeans.dirK P C)
  | "gmm", "objective" | "gmm", "jacobian" =>
    let d ← ofExcept (getField input "d" >>= Json.getNat?)
    let k ← ofExcept (getField input "k" >>= Json.getNat?)
    let n ← ofExcept (getField input "n" >>= Json.getNat?)
    let m ← ofExcept (getField input "m" >>= Json.getNat?)
    let gamma ← ofExcept (getField input "gamma" >>= getFloat)
    let alpha ← ofExcept (getField input "alpha" >>= getFloats)
    let mu ← ofExcept (getField input "mu" >>= getRows)
    let q ← ofExcept (getField input "q" >>= getRows)
    let l ← ofExcept (getField input "l" >>= getRows)
    let x ← ofExcept (getField input "x" >>= getRows)
    match k with
    | 0 => throw (IO.userError "gmm: k = 0")
    | k' + 1 =>
      let alpha' ← ofExcept (vectorOf "alpha" alpha (k' + 1))
      let mu' ← ofExcept (matrixOf "mu" mu (k' + 1) d)
      let q' ← ofExcept (matrixOf "q" q (k' + 1) d)
      let l' ← ofExcept (triMatrixOf "l" l (k' + 1) d)
      let x' ← ofExcept (matrixOf "x" x n d)
      if function = "objective" then
        return some (ready fun _ => Gmm.objective alpha' mu' q' l' x' m gamma)
      else
        -- `gmm.hpp` `to_json`: `alpha` flat, `mu`, `q`, `l` as rows per component
        let encode (g : Gmm.Params Float64 d k') : Json :=
          Json.mkObj [("alpha", toJson g.1.1), ("mu", toRows g.1.2), ("q", toRows g.2.1),
            ("l", toRows (g.2.2.reindex (J := Fin (k' + 1) × Fin (Gmm.triSize d)) rfl))]
        return some fun _ => stage encode (Gmm.jacobian alpha' mu' q' l' x' m gamma)
  | "lstm", "objective" | "lstm", "jacobian" =>
    let mp ← ofExcept (getField input "main_params" >>= getRows)
    let ep ← ofExcept (getField input "extra_params" >>= getRows)
    let st ← ofExcept (getField input "state" >>= getRows)
    let sq ← ofExcept (getField input "sequence" >>= getRows)
    let l := mp.size / 2
    let b := (mp.getD 0 #[]).size / 4
    let W ← ofExcept (mainParamsOf mp l b)
    let E ← ofExcept (matrixOf "extra_params" ep 3 b)
    let S ← ofExcept (stateOf st l b)
    match sq.size with
    | 0 => throw (IO.userError "lstm: empty sequence")
    | c + 1 =>
      let Q ← ofExcept (matrixOf "sequence" sq (c + 1) b)
      if function = "objective" then
        return some (ready fun _ => Lstm.objective W E S Q)
      else
        -- the flat layout of the reference: `main_params` row-major, then `extra_params`
        let encode (g : Lstm.Params Float64 l b) : Json :=
          toJson (toArrayIdx g.1 ++ toArrayMat g.2)
        return some fun _ => stage encode (Lstm.jacobian W E S Q)
  | "ba", "objective" | "ba", "jacobian" =>
    let n ← ofExcept (getField input "n" >>= Json.getNat?)
    let m ← ofExcept (getField input "m" >>= Json.getNat?)
    let p ← ofExcept (getField input "p" >>= Json.getNat?)
    let cam ← ofExcept (getField input "cam" >>= getFloats >>= (vectorOf "cam" · 11))
    let x ← ofExcept (getField input "x" >>= getFloats >>= (vectorOf "x" · 3))
    let w ← ofExcept (getField input "w" >>= getFloat)
    let feat ← ofExcept (getField input "feat" >>= getFloats >>= (vectorOf "feat" · 2))
    -- the one camera, point, weight and feature, duplicated (`ba.hpp` `from_json`)
    let cams : Float64^[n, 11] := Tensor.ofFn fun ij => cam[ij.2]
    let X : Float64^[m, 3] := Tensor.ofFn fun ij => x[ij.2]
    let ws : Float64^[p] := Tensor.replicate w
    let feats : Float64^[p, 2] := Tensor.ofFn fun ij => feat[ij.2]
    let obs : Ba.Obs n m p :=
      { cam := ← mkLookup p n ((Array.range p).map (· % n))
        pt := ← mkLookup p m ((Array.range p).map (· % m)) }
    if function = "objective" then
      -- the eval's repeated form (`ba.hpp` `to_json`): the first observation's errors, repeated `p` times
      let encode (r : Float64^[p, 2] × Float64^[p]) : Json :=
        let re := toArrayMat r.1
        Json.mkObj
          [("reproj_error", Json.mkObj
              [("elements", toJson #[re.getD 0 0, re.getD 1 0]), ("repeated", toJson p)]),
           ("w_err", Json.mkObj [("element", toJson ((toArray r.2).getD 0 0)), ("repeated", toJson p)])]
      -- the `Float64` fast path, one launch per output (`Ba.objectiveK_eq`)
      return some fun _ => stage encode (Ba.objectiveK cams X ws feats obs)
    else
      -- the hypotheses of the Jacobian's rules (`Ba.lean`: `hrot`, `hdepth`), asserted on the data
      if let some i := Ba.domainCheck cams X obs then
        throw (IO.userError s!"ba: observation {i} is degenerate (a zero rotation vector, or a \
          point at depth 0 in its camera): the Jacobian's rules assume `0 < rot.dot rot` and \
          `Xcam[2] ≠ 0`")
      -- `ba.hpp` `to_json` of `SparseMat`: the first observation's two rows (camera 11, point 3,
      -- weight 1 columns each) and the last weight row, with the `rows` offsets of the whole matrix
      let encode (J : Float64^[p, 2, 15] × Float64^[p]) : Json :=
        if hp : 0 < p then
          let c0 := (obs.cam.get ⟨0, hp⟩).val
          let x0 := (obs.pt.get ⟨0, hp⟩).val
          let rowCols : Array Nat :=
            (Array.ofFn fun i : Fin 11 => 11 * c0 + i.val) ++
              (Array.ofFn fun i : Fin 3 => 11 * n + 3 * x0 + i.val) ++ #[11 * n + 3 * m]
          let rowVals (r : Fin 2) : Array Float := Array.ofFn fun c : Fin 15 => J.1[(⟨0, hp⟩ : Fin p), r, c]
          Json.mkObj
            [("rows", toJson ((Array.ofFn fun k : Fin 30 => 15 * k.val) ++ #[30 * p + p])),
             ("cols", toJson (rowCols ++ rowCols ++ #[11 * n + 3 * m + (p - 1)])),
             ("vals", toJson (rowVals 0 ++ rowVals 1 ++ #[J.2[(⟨p - 1, by omega⟩ : Fin p)]]))]
        else Json.mkObj [("rows", toJson (#[] : Array Nat)), ("cols", toJson (#[] : Array Nat)),
          ("vals", toJson (#[] : Array Float))]
      return some fun _ => stage encode (Ba.jacobian cams X ws feats obs)
  | "ht", "objective" | "ht", "jacobian" =>
    let theta ← ofExcept (getField input "theta" >>= getFloats >>= (vectorOf "theta" · 26))
    let data : Json ← ofExcept (getField input "data")
    let model : Json ← ofExcept (data.getObjVal? "model")
    let parents ← ofExcept (model.getObjVal? "parents" >>= getInts)
    unless parents.size = Ht.nBones do
      throw (IO.userError s!"ht: expected {Ht.nBones} parents, got {parents.size}")
    let rel ← ofExcept (model.getObjVal? "base_relatives" >>= (tensor3Of "base_relatives" · Ht.nBones 4 4))
    let inv ← ofExcept (model.getObjVal? "inverse_base_absolutes" >>=
      (tensor3Of "inverse_base_absolutes" · Ht.nBones 4 4))
    let bp ← ofExcept (model.getObjVal? "base_positions" >>= getRows)
    let nv := bp.size
    let basePositions ← ofExcept (matrixOf "base_positions" bp nv 4)
    let weights ← ofExcept (model.getObjVal? "weights" >>= getRows >>= (matrixOf "weights" · nv Ht.nBones))
    let tris ← ofExcept (model.getObjVal? "triangles" >>= Json.getArr?)
    let tris ← ofExcept (tris.mapM getInts)
    let nt := tris.size
    let mirrored ← ofExcept (model.getObjVal? "is_mirrored" >>= Json.getBool?)
    let corr ← ofExcept (data.getObjVal? "correspondences" >>= getInts)
    let pts ← ofExcept (data.getObjVal? "points" >>= getRows)
    let np := pts.size
    let points ← ofExcept (matrixOf "points" pts np 3)
    unless corr.size = np do
      throw (IO.userError s!"ht: {corr.size} correspondences for {np} points")
    let us ← ofExcept (getField input "us" >>= getRows)
    let hmodel : Ht.Model Float64 _ nv nt ← do
      if h3 : ∀ i : Fin tris.size, tris[i].size = 3 then
        let tri := fun (k : Fin 3) => mkLookup nt nv
          (Array.ofFn fun (i : Fin tris.size) => (tris[i][k.val]'(by rw [h3 i]; exact k.isLt)).toNat)
        pure { parents := ← mkLookup Ht.nBones (Ht.nBones + 1)
                 (parents.map fun x => if x < 0 then Ht.nBones else x.toNat)
               baseRelatives := rel, inverseBaseAbsolutes := inv, basePositions, weights
               skin := Ht.skinMatrixOf weights basePositions, skin_eq := rfl
               tri0 := ← tri 0, tri1 := ← tri 1, tri2 := ← tri 2
               isMirrored := mirrored }
      else throw (IO.userError "ht: a triangle without three vertices")
    let corrNat := corr.map Int.toNat
    if function = "jacobian" then
      -- the hypotheses of the Jacobian's rules (`Ht.lean`: `hnorm`, `hpos`), asserted on the data
      unless Ht.domainCheck theta do
        throw (IO.userError "ht: the global rotation theta[0..2] is degenerate (‖θ‖ < 0.0001): the \
          Jacobian's rules assume the rotation branch of angle_axis_to_rotation_matrix")
    -- `ht.hpp` `to_json` of `JacOutput`: row `3 i + j` of `err_{i,j}`, the columns `us_i` (complicated
    -- only) then `theta`
    if us.isEmpty then
      let corrMap ← mkLookup np nv corrNat
      if function = "objective" then
        return some (ready fun _ => Ht.objectiveSimple theta hmodel corrMap points)
      else
        let encode (J : Float64^[26, np, 3]) : Json :=
          toJson (Array.ofFn fun i : Fin np => Array.ofFn fun j : Fin 3 =>
            Array.ofFn fun c : Fin 26 => J[c, i, j]).flatten
        return some fun _ => stage encode (Ht.jacobianSimple theta hmodel corrMap points)
    else
      let corrMap ← mkLookup np nt corrNat
      let usT ← ofExcept (matrixOf "us" us np 2)
      if function = "objective" then
        -- the `Float64` fast path, the residuals as one kernel launch (`Ht.objectiveComplicatedK_eq`)
        return some (ready fun _ => Ht.objectiveComplicatedK theta usT hmodel corrMap points)
      else
        let encode (J : Tensor Float64 ((Fin np × Fin 3) × Fin 26) × Float64^[np, 3, 2]) : Json :=
          toJson (Array.ofFn fun i : Fin np => Array.ofFn fun j : Fin 3 =>
            #[J.2[i, j, (0 : Fin 2)], J.2[i, j, (1 : Fin 2)]] ++
              Array.ofFn fun c : Fin 26 => J.1[((i, j), c)]).flatten
        return some fun _ => stage encode (Ht.jacobianComplicated theta usT hmodel corrMap points)
  | "particle", "ff" | "particle", "fr" | "particle", "rf" | "particle", "rr" =>
    let w ← ofExcept (getField input "w" >>= getFloat)
    let run : Float64 → Float64 := match function with
      | "ff" => Particle.ff
      | "fr" => Particle.fr
      | "rf" => Particle.rf
      | _ => Particle.rr
    return some (ready fun _ => run w)
  | "saddle", "ff" | "saddle", "fr" | "saddle", "rf" | "saddle", "rr" =>
    let s ← ofExcept (getField input "start" >>= getFloats >>= (vectorOf "start" · 2))
    let run : Float64^[2] → Float64^[2] × Float64^[2] := match function with
      | "ff" => Saddle.ff
      | "fr" => Saddle.fr
      | "rf" => Saddle.rf
      | _ => Saddle.rr
    return some fun _ =>
      stage (fun (r : Float64^[2] × Float64^[2]) => toJson (toArray r.1 ++ toArray r.2)) (run s)
  | _, _ => return none

end NumLeanADGradBench
