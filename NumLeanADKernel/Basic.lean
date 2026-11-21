import NumLeanAD
import NumLeanKernel

/-!
# AD of kernels: the setup

The experiment of the branch `exp/kernel-ad`: forward and reverse mode of NumLeanKernel kernels. This file only
checks that the AD engine and the kernel language load together, on two small work-group programs (`WKernel`, the kernel shape this experiment is about).

These files are not `module`s: NumLeanKernel is not, and a `module` cannot import it.
-/

open NumLean KernelLang

namespace NumLeanADKernel

/-- `z = a x + y` as a work-group program: groups of `l` work items, each storing its own entry. -/
def axpy (l : Nat) : WKernel := workgroup% (a : real) (n : int) [x, y] -> [z] items l =>
  if gid < n then
    z[gid] := a * x[gid] + y[gid]

derive_steps axpy

/-- The staged dot product of a group: every work item stores its product in shared memory, then the first one
sums the group and stores the partial sum. The smallest program with a step boundary. -/
def groupDot (l : Nat) : WKernel := workgroup% (n : int) [x, y] -> [r] shared [s[l]] items l =>
  s[lid] := select(gid < n, x[gid] * y[gid], 0.0)
  syncgroup
  if lid == 0 then
    let mut acc : real := 0
    for t in [0 : ↑(l)] do
      acc := acc + s[t]
    r[group] := acc

/-- The printed OpenCL C of the kernels (pure text, no device). -/
example : String := (axpy 64).toOpenCL .f64 .i32
example : String := (groupDot 64).toOpenCL .f64 .i32

-- the semantics of a work-group program, and the relations of the AD engine
example := @WKernel.evalTensor
example := @NumLeanAD.HasFwdFDeriv
example := @NumLeanAD.HasRevFDeriv

end NumLeanADKernel
