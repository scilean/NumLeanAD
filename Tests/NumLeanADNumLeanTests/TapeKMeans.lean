/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.KMeans
public import NumLeanADGradBench.Lse

@[expose] public section

/-!
# Hand-written tape-form gradients: `kmeans` and `lse`

The programs the tape rules would produce for `KMeans.gradient`/`KMeans.dir` and `Lse.gradient`,
in the shape of `TapePrograms.lean`, to be measured against the closure form in `tapebench`.

`kmeans`: `J = ∇_C Σ_i ‖P_i − C_{a i}‖²` is a loop over the points whose step calls the primitive
`sqDist` once. `sqDist`'s backward pass reads the difference `v_i = P_i − C_{a i}` (the operand of
`sqnorm`, `dy • v + dy • v`) and the assignment `a i` (data, a constant of the step): its tape is
`v_i : R^[d]`, and the loop's stack is `Tensor (R^[d]) (Fin n)` (`sqDistP`/`sqDistB`,
`KMeans.gradientTape`, the tape copied into the slab) or `Vector (R^[d]) n`
(`KMeans.gradientTapeRef`, by reference, `TapeStack.vector`). The backward pass is the closure form's algorithm: `sqDist`'s
pullback builds the full `R^[k+1, d]` cotangent from `0` and the loop adds it to its accumulator,
last point first. `dirTape`/`dirTapeRef` are `KMeans.dir` with the tape gradients.

`lse`: no loop; `logSumExp`'s backward pass reads its input (`dr • x.softmax`), so the tape is
`x` itself, held by reference (`Lse.lseP` returns the argument, no copy), and `Lse.lseGradientTape`
is `lseB x 1`. The closure form is `x.softmax` after `ops_simp` removed the `1 •`; the tape form
keeps it, which is the only difference between the two programs.
-/

namespace NumLeanADNumLeanTests.Tape

open NumLean NumLeanAD
open NumLeanADGradBench.KMeans (sqDist argmin)

variable {R Rs : Type} [RealModelOps R Rs]

/-! ### `kmeans` -/

namespace KMeans

/-- The forward pass of `sqDist points centroids i j`: the value and the tape `v = P_i − C_j`. -/
def sqDistP {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) (i : Fin n)
    (j : Fin (k + 1)) : R × R^[d] :=
  let v := Tensor.ofFn fun l : Fin d => points[i, l] - centroids[j, l]
  (v.dot v, v)

/-- The backward pass of `sqDist` from its tape: `sqnorm`'s pullback `dy • v + dy • v`, then the
`ofFn`'s, one `set` of `−da[l]` per coordinate of `C_j` into the zero cotangent. -/
def sqDistB {d k : Nat} (j : Fin (k + 1)) (v : R^[d]) (dy : R) : R^[k + 1, d] :=
  let da := dy • v + dy • v
  Fin.foldl d (fun dx l =>
    let dyi := da[l]
    let dr := -dyi
    dx.set (j, l) (dx[(j, l)] + dr)) 0

/-- `kmeans`'s `J` in tape form: the points' tapes in a stack `S`, the backward pass the loop over
the reversed range adding `sqDistB` into the accumulator. The stack instance is a parameter so
that the dense and the by-reference storages share the program. -/
def gradientTapeWith {n d k : Nat} {S : Type} [TapeStack (R^[d]) n S] (points : R^[n, d])
    (centroids : R^[k + 1, d]) (a : Fin n → Fin (k + 1)) : R^[k + 1, d] := Id.run do
  let mut tape : S := TapeStack.empty (R^[d]) n
  for_all_fast h : i in 0...n do
    let fi := finOfMem i h
    let (_, v) := sqDistP points centroids fi (a fi)
    tape := TapeStack.set tape fi v
  let mut dx : R^[k + 1, d] := 0
  for_all_fast h : kk in 0...n do
    let i := (finOfMem kk h).rev
    dx := dx + sqDistB (a i) (TapeStack.get tape i) 1
  return dx

/-- `kmeans/gradient` in tape form, the tapes copied into `Tensor (R^[d]) (Fin n)`. -/
def gradientTape {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d])
    (a : Fin n → Fin (k + 1)) : R^[k + 1, d] :=
  gradientTapeWith (S := Tensor (R^[d]) (Fin n)) points centroids a

/-- `kmeans/gradient` in tape form, the tapes by reference in `Vector (R^[d]) n`. -/
def gradientTapeRef {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d])
    (a : Fin n → Fin (k + 1)) : R^[k + 1, d] :=
  letI : TapeStack (R^[d]) n (Vector (R^[d]) n) := TapeStack.vector
  gradientTapeWith (S := Vector (R^[d]) n) points centroids a

/-- `KMeans.dir` with the gradient `g`: the assignment on the primal distances, the Hessian's
diagonal from the cluster sizes. -/
def dirWith {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d])
    (g : R^[n, d] → R^[k + 1, d] → (Fin n → Fin (k + 1)) → R^[k + 1, d]) : R^[k + 1, d] :=
  let assigned : Array (Fin (k + 1)) := Array.ofFn fun i => argmin points centroids i
  let a : Fin n → Fin (k + 1) := fun i => assigned[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)
  let J := g points centroids a
  let sizes : R^[k + 1] :=
    Tensor.ofFn fun j => NumLeanADGradBench.sum n fun i => if a i = j then 1 else 0
  Tensor.ofFn fun jl => J[jl] / (2 * sizes[jl.1])

/-- `kmeans/dir` with `gradientTape`. -/
def dirTape {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R^[k + 1, d] :=
  dirWith points centroids gradientTape

/-- `kmeans/dir` with `gradientTapeRef`. -/
def dirTapeRef {n d k : Nat} (points : R^[n, d]) (centroids : R^[k + 1, d]) : R^[k + 1, d] :=
  dirWith points centroids gradientTapeRef

end KMeans

/-! ### `lse` -/

namespace Lse

/-- The forward pass of `logSumExp`: the value and the tape, the input by reference. -/
def lseP {n : Nat} (x : R^[n + 1]) : R × R^[n + 1] := (x.logSumExp, x)

/-- The backward pass of `logSumExp` from its tape: `dr • softmax`. -/
def lseB {n : Nat} (t : R^[n + 1]) (dr : R) : R^[n + 1] := dr • t.softmax

/-- `lse/gradient` in tape form: `lseB` at the tape of `lseP` and the seed `1`. -/
def lseGradientTape {n : Nat} (x : R^[n + 1]) : R^[n + 1] :=
  let (_, t) := lseP x
  lseB t 1

end Lse

end NumLeanADNumLeanTests.Tape
