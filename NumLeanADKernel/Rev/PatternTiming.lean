/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Rev.PatternTapeExample

/-!
# The three adjoints of a pattern kernel, timed in the interpreter

`timeAdjoints n reps` times the pullback (from zero) of a five-point and a nine-point nonlinear stencil on a grid
`n x n`, at `Float64`, by the interpreter of the kernel language: launch A by one forward run per slot then
launch B (`slots`), launch A by the tape then launch B (`tape`), and one launch over the sources (`one`). It
prints the milliseconds of `reps` pullbacks per method, and the maximal difference to the tape (the three compute
the same sums, in the same order for the gather, so the differences are rounding).

Run it with `#eval NumLeanADKernel.PatternTiming.timeAdjoints 64 3` in a file that imports this one; the results
of 2026-11-22 are in `docs/design/kernels.md`, "Timings of 2026-11-22". Nothing runs at build time.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel
open NumLeanADKernel.PatternExample

namespace NumLeanADKernel.PatternTiming

/-- The offsets of the nine points: the point, the four neighbours, the four corners. -/
def star9 (k : Nat) : Int × Int :=
  match k with
  | 0 => (0, 0)
  | 1 => (-1, 0)
  | 2 => (1, 0)
  | 3 => (0, -1)
  | 4 => (0, 1)
  | 5 => (-1, -1)
  | 6 => (-1, 1)
  | 7 => (1, -1)
  | _ => (1, 1)

/-- The nine-point pattern on the grid `ny x nx` (the two parameters). -/
def star9Pat : AccessPattern { params := [.int, .int], bufs := [] } :=
  AccessPattern.shift2 (fun {_} => .param .here) (fun {_} => .param (.there .here)) (fun {_} => .param .here)
    (fun {_} => .param (.there .here)) 9 (fun q {_} => .litInt (star9 q.val).1) (fun q {_} => .litInt (star9 q.val).2)

/-- A nonlinear nine-point stencil: `(1 + u²) (s / 2 + d / 4 - 3 u)` with the four neighbours `s` and the four
corners `d`. -/
def nine2Fn : ElemKernel .real := kernel% (v : real[9]) (ny nx : int) [] =>
  let c := v[0]
  let s := v[1] + v[2] + v[3] + v[4]
  let d := v[5] + v[6] + v[7] + v[8]
  return (1.0 + c * c) * (0.5 * s + 0.25 * d - 3.0 * c)

/-- The nine-point kernel. -/
def nine2K : PatternKernel := .ofReal [.int, .int] [] [star9Pat] nine2Fn.body

/-- The milliseconds of `reps` runs of `f`, and its last value. -/
def timeIt {α : Type} (reps : Nat) (f : Unit → α) : IO (Nat × α) := do
  let t0 ← IO.monoNanosNow
  let mut r := f ()
  for _ in [1:reps] do
    r := f ()
  let t1 ← IO.monoNanosNow
  return ((t1 - t0) / 1000000, r)

/-- The three pullbacks of `flux2K` on a grid `n x n`: the milliseconds of `reps` runs of each, and the maximal
differences to the tape. -/
def time5 (n reps : Nat) : IO Unit := do
  let u := data 5 (Fin n × Fin n)
  let w := data 11 (Fin n × Fin n)
  let ps : Env Float64 flux2K.params := ((n : Int), (n : Int), ())
  match flux2K.tapeStmt [] with
  | none => IO.println "five-point (flux2K): no transpose"
  | some st =>
    let (tS, gS) ← timeIt reps fun _ => flux2K.gather (flux2K.patAt 0) (flux2K.off 0) ps ()
      (flux2K.slotBuf [] allActive ps () (AnyBuf.ofTensor u, ()) w (Fin n × Fin n)) (0 : Float64^[n, n])
    let (tT, gT) ← timeIt reps fun _ => flux2K.gather (flux2K.patAt 0) (flux2K.off 0) ps ()
      (flux2K.slotBufTape st ps () (AnyBuf.ofTensor u, ()) w (Fin n × Fin n)) (0 : Float64^[n, n])
    let (tO, gO) ← timeIt reps fun _ => flux2K.pullOne (flux2K.patAt 0) (flux2K.off 0) [] allActive ps ()
      (AnyBuf.ofTensor u, ()) w (0 : Float64^[n, n]) (Fin n × Fin n)
    IO.println s!"five-point (flux2K), {n} x {n}, {reps} pullbacks: slots {tS} ms, tape {tT} ms, one {tO} ms; \
      differences to the tape {maxDiff gS gT}, {maxDiff gO gT}; costs {flux2K.adjointCosts [] [flux2K.slots]}"

/-- The three pullbacks of `nine2K` on a grid `n x n`: the milliseconds of `reps` runs of each, and the maximal
differences to the tape. -/
def time9 (n reps : Nat) : IO Unit := do
  let u := data 5 (Fin n × Fin n)
  let w := data 11 (Fin n × Fin n)
  let ps : Env Float64 nine2K.params := ((n : Int), (n : Int), ())
  match nine2K.tapeStmt [] with
  | none => IO.println "nine-point (nine2K): no transpose"
  | some st =>
    let (tS, gS) ← timeIt reps fun _ => nine2K.gather (nine2K.patAt 0) (nine2K.off 0) ps ()
      (nine2K.slotBuf [] allActive ps () (AnyBuf.ofTensor u, ()) w (Fin n × Fin n)) (0 : Float64^[n, n])
    let (tT, gT) ← timeIt reps fun _ => nine2K.gather (nine2K.patAt 0) (nine2K.off 0) ps ()
      (nine2K.slotBufTape st ps () (AnyBuf.ofTensor u, ()) w (Fin n × Fin n)) (0 : Float64^[n, n])
    let (tO, gO) ← timeIt reps fun _ => nine2K.pullOne (nine2K.patAt 0) (nine2K.off 0) [] allActive ps ()
      (AnyBuf.ofTensor u, ()) w (0 : Float64^[n, n]) (Fin n × Fin n)
    IO.println s!"nine-point (nine2K), {n} x {n}, {reps} pullbacks: slots {tS} ms, tape {tT} ms, one {tO} ms; \
      differences to the tape {maxDiff gS gT}, {maxDiff gO gT}; costs {nine2K.adjointCosts [] [nine2K.slots]}"

/-- The two stencils. -/
def timeAdjoints (n reps : Nat) : IO Unit := do
  time5 n reps
  time9 n reps

end NumLeanADKernel.PatternTiming
