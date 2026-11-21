import NumLeanAD
import NumLeanKernel

/-!
# AD of kernels: the setup

The experiment of the branch `exp/kernel-ad`: forward and reverse mode of NumLeanKernel kernels. This file only
checks that the AD engine and the kernel language load together.

These files are not `module`s: NumLeanKernel is not, and a `module` cannot import it.
-/

open NumLean KernelLang

namespace NumLeanADKernel

/-- `a x + y`, element by element. -/
def axpy : Kernel .real := kernel% (a : real) [x, y] =>
  return a * x[gid] + y[gid]

/-- The printed OpenCL C of the kernel (pure text, no device). -/
example : String := axpy.toOpenCL .f64 .i32

-- the semantics of a kernel at a work item, and the relations of the AD engine
example := @Kernel.evalAt
example := @NumLeanAD.HasFwdFDeriv
example := @NumLeanAD.HasRevFDeriv

end NumLeanADKernel
