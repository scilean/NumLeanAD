/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanAD
import NumLean.Kernel.Notation.Kernel
import NumLean.Kernel.IR.Steps
import NumLean.Kernel.Run.Launch

/-!
# AD of kernels: the setup

Forward and reverse mode of the kernels of NumLean's kernel language (`NumLean/Kernel/`, the namespace
`NumLean.KernelLang`; it was the repository NumLeanKernel). This file only checks that the AD engine and the
kernel language load together, on two small work-group programs (`Kernel`, the kernel shape this library is
about).

**The position of a work item.** In a work-group program `gid` is the position of the *group* in the grid of
groups, and `lid` the position of the work item in its group. A program of groups of `l` work items that works
on the entry of its work item writes that entry as `gid * ↑(l) + lid`.

These files are not `module`s (the kernel language is; nothing here needs to be).
-/

open NumLean NumLean.KernelLang

namespace NumLeanADKernel

/-- `z = a x + y` as a work-group program: groups of `l` work items, each storing its own entry. -/
def axpy (l : Nat) : Kernel := kernel% (a : real) (n : int) [x, y] -> [z] items l =>
  if gid * ↑(l) + lid < n then
    z[gid * ↑(l) + lid] := a * x[gid * ↑(l) + lid] + y[gid * ↑(l) + lid]

derive_steps axpy

/-- The staged dot product of a group: every work item stores its product in shared memory, then the first one
sums the group and stores the partial sum. The smallest program with a step boundary. -/
def groupDot (l : Nat) : Kernel := kernel% (n : int) [x, y] -> [r] shared [s[l]] items l =>
  s[lid] := select(gid * ↑(l) + lid < n, x[gid * ↑(l) + lid] * y[gid * ↑(l) + lid], 0.0)
  syncgroup
  if lid == 0 then
    let mut acc : real := 0
    for t in [0 : ↑(l)] do
      acc := acc + s[t]
    r[group] := acc

-- the semantics of a work-group program, and the relations of the AD engine
example := @Kernel.evalTensor
example := @NumLeanAD.HasFwdFDeriv
example := @NumLeanAD.HasRevFDeriv

end NumLeanADKernel
