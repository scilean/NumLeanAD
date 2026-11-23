import NumLeanADKernelDevice.Backend

/-!
# A pattern kernel and its derivatives on the device against the host, compiled

`lake build kernelDeviceBench && .lake/build/bin/kernelDeviceBench [--sizes 256,1024,4096] [--host-max 256]
[--profile]`

The five-point nonlinear stencil `flux2` (`(1 + u²) Δu` on a grid `n x n`, `NumLeanADKernel/Rev/PatternExample.lean`)
at `CL Float64` and `CL Float32` (NumLeanOpenCL: one launch of NumLean's generated OpenCL per kernel) and at host
`Float64` (NumLean's interpreter of the kernel language, compiled: `instKernelOpsDefault`). The rows:

* `forward`: the launch `flux2K.run` (one launch);
* `tangent`: the tangent launch `flux2K.tanRun` alone (one launch; `flux2.fwdDeriv` is this and the forward run);
* `pullback tape`: launch A by the transpose of the local function (`slotBufTape`), then launch B into a zero
  cotangent (what `flux2.revDeriv` runs: `kernel_rev` chose the tape);
* `pullback slots`: launch A by one forward run per slot (`slotBuf`), then launch B;
* `pullback one`: the one launch over the sources (`pullOne`) into a zero cotangent.

A pullback includes the zero cotangent (one fill on the device). **Method**: the call is enqueued `reps` times,
then one entry of the last result is read (one sync); the time per call is the trial over `reps`, the minimum of
three trials, in milliseconds (`reps` such that a trial takes about 0.3 s). On the host one call, timed once,
for the sizes up to `--host-max` (default 256). With `--profile` (the profiling queue) the `kernels` columns
are the device time of the kernels of a call (the sum of their execution times over the trial, over `reps`): the
wall time minus the kernels is the cost of the host side of the launches. The inputs are on the device before.
The entry read on the device is compared with the host's, bit for bit, where the host runs.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.OpenCL NumLeanAD NumLeanADKernel
open NumLeanADKernel.PatternExample NumLeanADKernelDevice

namespace KernelDeviceBench

/-- The variants that are timed. -/
inductive Op where
  | forward | tangent | tape | slots | one
  deriving BEq, Inhabited

def Op.all : List Op := [.forward, .tangent, .tape, .slots, .one]

def Op.name : Op → String
  | .forward => "forward"
  | .tangent => "tangent"
  | .tape => "pullback tape"
  | .slots => "pullback slots"
  | .one => "pullback one"

section

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R]

/-- One call of a variant on the grid `n x n`, at the state `u`, the tangent `v` and the cotangent `w`. -/
def call (op : Op) (n : Nat) (u v w : R^[n, n]) : R^[n, n] :=
  let ps : Env R flux2K.params := ((n : Int), (n : Int), ())
  match op with
  | .forward => flux2 n n u
  | .tangent => flux2K.tanRun flux2.fwdRules allActive ps () (AnyBuf.ofTensor u, ()) (AnyBuf.ofTensor v, ())
      (Fin n × Fin n) (Fin n × Fin n)
  | .tape => flux2K.gather (flux2K.patAt 0) (flux2K.off 0) ps ()
      (flux2K.slotBufTape flux2.revTape ps () (AnyBuf.ofTensor u, ()) w (Fin n × Fin n)) 0
  | .slots => flux2K.gather (flux2K.patAt 0) (flux2K.off 0) ps ()
      (flux2K.slotBuf flux2.fwdRules allActive ps () (AnyBuf.ofTensor u, ()) w (Fin n × Fin n)) 0
  | .one => flux2K.pullOne (flux2K.patAt 0) (flux2K.off 0) flux2.fwdRules allActive ps () (AnyBuf.ofTensor u, ())
      w 0 (Fin n × Fin n)

end

/-- `f a` behind an opaque boundary, evaluated when the action runs. -/
@[noinline] def run {α β : Type} (f : α → β) (a : α) : IO β := inside f a

/-- Milliseconds per call of `step` (minimum of three trials), with `sync` reading the last result; and the value
`sync` returned. On the host (`host`): one call, timed once (the interpreter takes seconds to minutes). -/
def timeIt {α : Type} (host : Bool) (step : IO α) (sync : α → IO Float) : IO (Float × Float × Float) := do
  if host then
    let t0 ← IO.monoNanosNow
    let r ← step
    let c ← sync r
    return (((← IO.monoNanosNow) - t0).toFloat / 1e6, 0, c)
  -- warm up: build the kernels, fill the buffer pool
  let r ← step
  let c ← sync r
  let t0 ← IO.monoNanosNow
  let r ← step
  let _ ← sync r
  let per := ((← IO.monoNanosNow) - t0).toFloat / 1e6
  let reps := max 3 (min 200 (300.0 / per).toUInt64.toNat)
  let mut best := 1e30
  let mut kernels := 0.0
  for _ in [0:3] do
    let _ ← OpenCL.takeKernelTimes
    let t0 ← IO.monoNanosNow
    let mut last ← step
    for _ in [1:reps] do
      last ← step
    let _ ← sync last
    let t1 ← IO.monoNanosNow
    let k := (← OpenCL.takeKernelTimes).foldl (fun acc (k : OpenCL.KernelTime) => acc + k.nanos) 0
    let wall := (t1 - t0).toFloat / 1e6 / reps.toFloat
    if wall < best then
      best := wall
      kernels := k.toFloat / 1e6 / reps.toFloat
  return (best, kernels, c)

def fmt (x : Float) : String :=
  if x ≥ 100 then toString x.round.toUInt64
  else if x ≥ 1 then
    let s := toString ((x * 10).round / 10)
    match s.splitOn "." with
    | [a, b] => a ++ "." ++ (b.take 1).toString
    | _ => s
  else
    let s := toString ((x * 1000).round / 1000)
    match s.splitOn "." with
    | [a, b] => a ++ "." ++ (b.take 3).toString
    | _ => s

/-- The rows of one size. -/
def bench (n : Nat) (hostMax : Nat) : IO Bool := do
  if hn : n = 0 then return true else
  -- the entry read by the sync: the middle of the grid, off the diagonal
  let i : Fin n × Fin n :=
    (⟨n / 2, Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)⟩,
      ⟨n / 3, Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)⟩)
  let uH ← run (fun _ => data 5 (Fin n × Fin n)) ()
  let vH ← run (fun _ => data 7 (Fin n × Fin n)) ()
  let wH ← run (fun _ => data 11 (Fin n × Fin n)) ()
  let u64 : CLFloat64^[n, n] ← run Tensor.ofHost uH
  let v64 : CLFloat64^[n, n] ← run Tensor.ofHost vH
  let w64 : CLFloat64^[n, n] ← run Tensor.ofHost wH
  let u32 : CLFloat32^[n, n] ← run Tensor.ofHost (to32 uH)
  let v32 : CLFloat32^[n, n] ← run Tensor.ofHost (to32 vH)
  let w32 : CLFloat32^[n, n] ← run Tensor.ofHost (to32 wH)
  let mut ok := true
  for op in Op.all do
    let (t64, k64, c64) ← timeIt false (run (fun (_ : Unit) => call op n u64 v64 w64) ())
      (fun r => return OpenCLType.toHost r[i])
    let (t32, k32, _) ← timeIt false (run (fun (_ : Unit) => call op n u32 v32 w32) ())
      (fun r => return (OpenCLType.toHost r[i] : Float32).toFloat)
    let hostCol ← if n ≤ hostMax then do
        let (tH, _, cH) ← timeIt true (run (fun (_ : Unit) => call op n uH vH wH) ()) (fun r => return r[i])
        let same := cH.toBits == c64.toBits
        unless same do
          ok := false
          IO.eprintln s!"FAILED {op.name} {n}: device {c64}, host {cH}"
        pure s!"{fmt tH} | {fmt (tH / t64)} | {same}"
      else pure "- | - | -"
    let kern := if k64 == 0 then "- | -" else s!"{fmt k64} | {fmt k32}"
    IO.println s!"| {n}² | {op.name} | {fmt t64} | {fmt t32} | {kern} | {hostCol} |"
    (← IO.getStdout).flush
  return ok

/-- The sizes of `--sizes a,b,c`. -/
def parseList (s : String) : List Nat := (s.splitOn ",").filterMap String.toNat?

def main (args : List String) : IO UInt32 := do
  let rec opts (args : List String) (sizes : List Nat) (hostMax : Nat) : List Nat × Nat :=
    match args with
    | "--sizes" :: s :: rest => opts rest (parseList s) hostMax
    | "--host-max" :: s :: rest => opts rest sizes (s.toNat?.getD hostMax)
    | _ :: rest => opts rest sizes hostMax
    | [] => (sizes, hostMax)
  let (sizes, hostMax) := opts args [256, 1024, 4096] 256
  if args.contains "--profile" then OpenCL.enableProfiling
  OpenCL.init
  IO.println (← OpenCL.deviceInfo)
  IO.println ("| grid | operation | CL Float64 ms | CL Float32 ms | kernels CL Float64 ms | kernels CL Float32 ms " ++
    "| host Float64 ms | host / CL Float64 | same bits |")
  IO.println "|---|---|---|---|---|---|---|---|---|"
  let mut ok := true
  for n in sizes do
    ok := (← bench n hostMax) && ok
  return if ok then 0 else 1

end KernelDeviceBench

def main (args : List String) : IO UInt32 := KernelDeviceBench.main args
