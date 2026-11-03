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
(`evals/<eval>/README.md`). Shared by the GradBench tool (`NumLeanADGradBenchTool.lean`), the
reference checks and the timing harness.
-/

namespace NumLeanADGradBench

open Lean NumLean

def ofExcept {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def getFloat (j : Json) : Except String Float := (·.toFloat) <$> j.getNum?

def getFloats (j : Json) : Except String (Array Float) := do (← j.getArr?).mapM getFloat

def getInts (j : Json) : Except String (Array Int) := do (← j.getArr?).mapM Json.getInt?

/-- A nested array `[[…], …]` flattened row-major, with its row count and width. -/
def getFloatMatrix (j : Json) : Except String (Array Float × Nat × Nat) := do
  let rows ← (← j.getArr?).mapM getFloats
  let width := if h : 0 < rows.size then rows[0].size else 0
  return (rows.flatten, rows.size, width)

/-- A nested array `[[[…]]]` flattened row-major, with its three sizes. -/
def getFloatTensor3 (j : Json) : Except String (Array Float × Nat × Nat × Nat) := do
  let mats ← (← j.getArr?).mapM getFloatMatrix
  let (n2, n3) := if h : 0 < mats.size then (mats[0].2.1, mats[0].2.2) else (0, 0)
  return ((mats.map (·.1)).flatten, mats.size, n2, n3)

/-- The input `x` of a reference file. -/
def getInput (j : Json) (field : String) : Except String Json :=
  j.getObjVal? "input" >>= (·.getObjVal? field)

/-- The output `field` of a reference file. -/
def getOutput (j : Json) (field : String) : Except String Json :=
  j.getObjVal? "outputs" >>= (·.getObjVal? field)

/-- `Float64^[a.size]` from an array (`Tensor.ofFn`). -/
def ofArray (a : Array Float) : Float64^[a.size] :=
  Tensor.ofFn fun i => a[i]

/-- `Float64^[a.size - 1 + 1]` from a nonempty array, for the primals on `R^[n + 1]`. -/
def ofArrayPos (a : Array Float) (h : 0 < a.size) : Float64^[a.size - 1 + 1] :=
  Tensor.ofFn fun i => a[i.val]'(by have := i.isLt; omega)

/-- `Float64^[rows, cols]` from a row-major flat array. -/
def ofArrayMatrix (a : Array Float) (rows cols : Nat) (h : a.size = rows * cols) :
    Float64^[rows, cols] :=
  Tensor.ofFn fun ij => a[ij.1.val * cols + ij.2.val]'(by
    rw [h]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right ij.1.isLt ij.2.isLt)

/-! Constructors without size proofs (missing entries read as `0`), for the nested layouts of
`gmm`, `lstm`, `ba` and `ht`; callers check the sizes. -/

def ofArrayVecD (a : Array Float) (n : Nat) : Float64^[n] :=
  Tensor.ofFn fun i => a.getD i.val 0

def ofArrayMatD (a : Array Float) (r c : Nat) : Float64^[r, c] :=
  Tensor.ofFn fun ij => a.getD (ij.1.val * c + ij.2.val) 0

def ofArray3D (a : Array Float) (n1 n2 n3 : Nat) : Float64^[n1, n2, n3] :=
  Tensor.ofFn fun idx => a.getD ((idx.1.val * n2 + idx.2.1.val) * n3 + idx.2.2.val) 0

/-- `lstm`'s `main_params` (`2l` rows of `4b`) as `Float64^[l, 2, 4, b]`. -/
def ofArrayMainParams (a : Array Float) (l b : Nat) : Float64^[l, 2, 4, b] :=
  Tensor.ofFn fun idx =>
    a.getD (((idx.1.val * 2 + idx.2.1.val) * 4 + idx.2.2.1.val) * b + idx.2.2.2.val) 0

/-- `lstm`'s `state` (`2l` rows of `b`) as `Float64^[l, 2, b]`. -/
def ofArrayState (a : Array Float) (l b : Nat) : Float64^[l, 2, b] :=
  Tensor.ofFn fun idx => a.getD ((idx.1.val * 2 + idx.2.1.val) * b + idx.2.2.val) 0

/-- A checked lookup table from `Nat` entries (`Tensor.LookupMap.mk?`). -/
def mkLookup (m n : Nat) (a : Array Nat) : IO (Tensor.LookupMap m n) := do
  match Tensor.LookupMap.mk? m n (Buffer.ofArray (a.map (·.toUInt64))) with
  | some map => pure map
  | none => throw (IO.userError s!"lookup table of {a.size} entries is not a map Fin {m} → Fin {n}")

/-- The entries of a vector tensor. -/
def toArray {n : Nat} (x : Float64^[n]) : Array Float :=
  Array.ofFn fun (i : Fin n) => x[i]

/-- Row-major entries of a matrix tensor. -/
def toArrayMat {r c : Nat} (x : Float64^[r, c]) : Array Float :=
  (Array.ofFn fun (i : Fin r) => Array.ofFn fun (j : Fin c) => x[i, j]).flatten

/-- A primal ready to run: the computation as a closure (timed by the callers), its result encoded
in the shape the eval expects (the encoding is inside the closure, so it is inside the timing; it
is a few scalars for all evals but `ode` and `ht`). -/
abbrev Prepared := Unit → Json

/-- The GradBench modules this library implements. -/
def modules : List String :=
  ["hello", "llsq", "lse", "ode", "det", "kmeans", "gmm", "lstm", "ba", "ht", "particle", "saddle"]

/-- The primal function of each module (the one `prepare` implements, besides `hello/double`). -/
def primalFunction : String → String
  | "hello" => "square"
  | "kmeans" => "cost"
  | "gmm" | "lstm" | "ba" | "ht" => "objective"
  | "particle" | "saddle" => "rr"
  | _ => "primal"

def getField (input : Json) (name : String) : Except String Json := input.getObjVal? name

/-- Decode `input` and select the primal of `module`/`function`; `none` if the function is not
implemented (the gradients, jacobians and `dir`), an `IO` error if the input does not decode. -/
def prepare (module function : String) (input : Json) : IO (Option Prepared) := do
  match module, function with
  | "hello", "square" =>
    let x ← ofExcept (getFloat input)
    return some fun _ => toJson (Hello.square (R := Float64) x)
  | "hello", "double" =>
    -- the gradient of `square`, by hand (until the engine produces it)
    let x ← ofExcept (getFloat input)
    return some fun _ => toJson ((2 : Float64) * x)
  | "llsq", "primal" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    let n ← ofExcept (getField input "n" >>= Json.getNat?)
    let xs := ofArray x
    return some fun _ => toJson (Llsq.primal xs n)
  | "lse", "primal" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    if h : 0 < x.size then
      let xs := ofArrayPos x h
      return some fun _ => toJson (Lse.primal xs)
    else throw (IO.userError "lse: empty input")
  | "ode", "primal" =>
    let x ← ofExcept (getField input "x" >>= getFloats)
    let s ← ofExcept (getField input "s" >>= Json.getNat?)
    let xs := ofArray x
    return some fun _ => toJson (toArray (Ode.primal xs s))
  | "det", "primal" =>
    let a ← ofExcept (getField input "A" >>= getFloats)
    let ell ← ofExcept (getField input "ell" >>= Json.getNat?)
    let A := ofArrayMatD a ell ell
    return some fun _ => toJson (Det.primal ell A)
  | "kmeans", "cost" =>
    let (p, n, d) ← ofExcept (getField input "points" >>= getFloatMatrix)
    let (c, k, _) ← ofExcept (getField input "centroids" >>= getFloatMatrix)
    let P := ofArrayMatD p n d
    let C := ofArrayMatD c (k - 1 + 1) d
    return some fun _ => toJson (KMeans.cost P C)
  | "gmm", "objective" =>
    let d ← ofExcept (getField input "d" >>= Json.getNat?)
    let k ← ofExcept (getField input "k" >>= Json.getNat?)
    let n ← ofExcept (getField input "n" >>= Json.getNat?)
    let m ← ofExcept (getField input "m" >>= Json.getNat?)
    let gamma ← ofExcept (getField input "gamma" >>= getFloat)
    let alpha ← ofExcept (getField input "alpha" >>= getFloats)
    let (mu, _, _) ← ofExcept (getField input "mu" >>= getFloatMatrix)
    let (q, _, _) ← ofExcept (getField input "q" >>= getFloatMatrix)
    let (l, _, _) ← ofExcept (getField input "l" >>= getFloatMatrix)
    let (x, _, _) ← ofExcept (getField input "x" >>= getFloatMatrix)
    let t := Gmm.triSize d
    let k1 := k - 1 + 1
    let alpha' := ofArrayVecD alpha k1
    let mu' := ofArrayMatD mu k1 d
    let q' := ofArrayMatD q k1 d
    let l' := ofArrayMatD l k1 t
    let x' := ofArrayMatD x n d
    return some fun _ => toJson (Gmm.objective (k := k - 1) alpha' mu' q' l' x' m gamma)
  | "lstm", "objective" =>
    let (mp, rows, cols) ← ofExcept (getField input "main_params" >>= getFloatMatrix)
    let (ep, _, _) ← ofExcept (getField input "extra_params" >>= getFloatMatrix)
    let (st, _, _) ← ofExcept (getField input "state" >>= getFloatMatrix)
    let (sq, c, _) ← ofExcept (getField input "sequence" >>= getFloatMatrix)
    let l := rows / 2
    let b := cols / 4
    let W := ofArrayMainParams mp l b
    let E := ofArrayMatD ep 3 b
    let S := ofArrayState st l b
    let Q := ofArrayMatD sq (c - 1 + 1) b
    return some fun _ => toJson (Lstm.objective (c := c - 1) W E S Q)
  | "ba", "objective" =>
    let n ← ofExcept (getField input "n" >>= Json.getNat?)
    let m ← ofExcept (getField input "m" >>= Json.getNat?)
    let p ← ofExcept (getField input "p" >>= Json.getNat?)
    let cam ← ofExcept (getField input "cam" >>= getFloats)
    let x ← ofExcept (getField input "x" >>= getFloats)
    let w ← ofExcept (getField input "w" >>= getFloat)
    let feat ← ofExcept (getField input "feat" >>= getFloats)
    let cams : Float64^[n, 11] := Tensor.ofFn fun ij => cam.getD ij.2.val 0
    let X : Float64^[m, 3] := Tensor.ofFn fun ij => x.getD ij.2.val 0
    let ws : Float64^[p] := Tensor.replicate w
    let feats : Float64^[p, 2] := Tensor.ofFn fun ij => feat.getD ij.2.val 0
    let obs : Ba.Obs n m p :=
      { cam := ← mkLookup p n ((Array.range p).map (· % n))
        pt := ← mkLookup p m ((Array.range p).map (· % m)) }
    -- the eval's repeated form (`ba.hpp` `to_json`): the first observation's errors, repeated `p` times
    let encode (r : Float64^[p, 2] × Float64^[p]) : Json :=
      let re := toArrayMat r.1
      Json.mkObj
        [("reproj_error", Json.mkObj
            [("elements", toJson #[re.getD 0 0, re.getD 1 0]), ("repeated", toJson p)]),
         ("w_err", Json.mkObj [("element", toJson ((toArray r.2).getD 0 0)), ("repeated", toJson p)])]
    return some fun _ => encode (Ba.objective cams X ws feats obs)
  | "ht", "objective" =>
    let theta ← ofExcept (getField input "theta" >>= getFloats)
    let data : Json ← ofExcept (getField input "data")
    let model : Json ← ofExcept (data.getObjVal? "model")
    let parents ← ofExcept (model.getObjVal? "parents" >>= getInts)
    let (rel, nb, _, _) ← ofExcept (model.getObjVal? "base_relatives" >>= getFloatTensor3)
    let (inv, _, _, _) ← ofExcept (model.getObjVal? "inverse_base_absolutes" >>= getFloatTensor3)
    let (bp, nv, _) ← ofExcept (model.getObjVal? "base_positions" >>= getFloatMatrix)
    let (wts, _, _) ← ofExcept (model.getObjVal? "weights" >>= getFloatMatrix)
    let tris ← ofExcept (model.getObjVal? "triangles" >>= Json.getArr?)
    let tris ← ofExcept (tris.mapM getInts)
    let mirrored ← ofExcept (model.getObjVal? "is_mirrored" >>= Json.getBool?)
    let corr ← ofExcept (data.getObjVal? "correspondences" >>= getInts)
    let (pts, np, _) ← ofExcept (data.getObjVal? "points" >>= getFloatMatrix)
    let (us, nus, _) ← ofExcept (getField input "us" >>= getFloatMatrix)
    unless theta.size = 26 ∧ nb = 22 ∧ parents.size = 22 do
      throw (IO.userError s!"ht: expected 26 parameters and 22 bones, got {theta.size} and {nb}")
    let nt := tris.size
    let tri := fun (k : Nat) => mkLookup nt nv (tris.map fun t => (t.getD k 0).toNat)
    let hmodel : Ht.Model Float64 _ nv nt :=
      { parents := ← mkLookup 22 23 (parents.map fun x => if x < 0 then 22 else x.toNat)
        baseRelatives := ofArray3D rel 22 4 4
        inverseBaseAbsolutes := ofArray3D inv 22 4 4
        basePositions := ofArrayMatD bp nv 4
        weights := ofArrayMatD wts nv 22
        tri0 := ← tri 0, tri1 := ← tri 1, tri2 := ← tri 2
        isMirrored := mirrored }
    let points := ofArrayMatD pts np 3
    let thetaT : Float64^[26] := Tensor.ofFn fun i => theta.getD i.val 0
    let corrNat := corr.map Int.toNat
    if nus = 0 then
      let corrMap ← mkLookup np nv corrNat
      return some fun _ => toJson (toArrayMat (Ht.objectiveSimple thetaT hmodel corrMap points))
    else
      let corrMap ← mkLookup np nt corrNat
      let usT := ofArrayMatD us np 2
      return some fun _ =>
        toJson (toArrayMat (Ht.objectiveComplicated thetaT usT hmodel corrMap points))
  | "particle", "ff" | "particle", "fr" | "particle", "rf" | "particle", "rr" =>
    let w ← ofExcept (getField input "w" >>= getFloat)
    return some fun _ => toJson (Particle.primal (R := Float64) w)
  | "saddle", "ff" | "saddle", "fr" | "saddle", "rf" | "saddle", "rr" =>
    let start ← ofExcept (getField input "start" >>= getFloats)
    let s := ofArrayVecD start 2
    return some fun _ =>
      let r := Saddle.primal s
      toJson (toArray r.1 ++ toArray r.2)
  | _, _ => return none

end NumLeanADGradBench
