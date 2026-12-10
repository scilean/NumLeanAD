/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD
public import NumLean
public import NumLeanADKernel.Site.Lift

/-!
# Kernel sites in a file of the module system

The library is in the module system, so a `module` file (the GradBench programs are) that imports
`NumLeanADKernel.Site.Lift` gets the derivatives of its kernel sites as launches. Two functions with sites and
their derivatives, as in `Site/Example.lean`, and two sites in sequence; `Site/ModuleExampleTest.lean` imports this file and runs them, so
the definitions that the preprocessor generates here (`weighted.jitOfFn_1.reads_b1.revDeriv`, …) are checked to
be visible and compiled for a module that imports this one.
-/

@[expose] public section

namespace NumLeanADKernel.Site.ModuleExample

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- A site that reads a row of `x` and `y` at the index of the item. -/
def weighted {n : Nat} (y : R^[n]) (x : R^[n, 2]) : R^[n] :=
  Tensor.ofFnK fun i => y[i] * (x[i, 0] * x[i, 0] + x[i, 1])

autodiff weighted in x (rules := rev)

/--
info: @[irreducible] def NumLeanADKernel.Site.ModuleExample.weighted.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n, 2] → R^[n] × (R^[n] → R^[n, 2]) :=
fun {R Rs} [RealModelOps R Rs] {n} y x =>
  have y₁ := x.reindex ⋯;
  have x := weighted.jitOfFn_1.reads_b1.revDeriv y y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db1 := dF dy;
    have dx := db1.reindex ⋯;
    dx)
-/
#guard_msgs in
#print weighted.revDeriv

/-- A map, with a literal of its function as a parameter of the kernel. -/
def smooth {n : Nat} (x : R^[n]) : R^[n] :=
  x.map fun v => v * v + 2 * ROps.sin v

autodiff smooth in x

/--
info: @[irreducible] def NumLeanADKernel.Site.ModuleExample.smooth.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have x := smooth.map_1.launch.arg_b0.revDeriv 2 x;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    db0)
-/
#guard_msgs in
#print smooth.revDeriv

/-- Two sites in sequence, the first without the variable: it stays the launch that it is, computed by the
compiled kernel of its site, and the launch of the second is differentiated in `x` and in `s` (the engine's rule
of a `let` asks for both). -/
def scaled {n : Nat} (x y : R^[n]) : R^[n] :=
  let s : R^[n] := Tensor.ofFnK fun i => y[i] * y[i]
  Tensor.ofFnK fun i => x[i] * s[i]

autodiff scaled in x

/--
info: @[irreducible] def NumLeanADKernel.Site.ModuleExample.scaled.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x y =>
  have y₁ :=
    Tensor.ofFnK (fun i => y[i] * y[i])
      {
        kernel :=
          { sig := { params := [], bufs := [KernelLang.Ty.real] },
            body :=
              KernelLang.Body.ret
                (KernelLang.Expr.rbin KernelLang.RBin.mul (KernelLang.Expr.load KernelLang.Var.here KernelLang.Expr.gid)
                  (KernelLang.Expr.load KernelLang.Var.here KernelLang.Expr.gid)) },
        params := PUnit.unit, ins := (KernelLang.AnyBuf.ofTensor (KernelLang.flatT y), PUnit.unit), evalAt_eq := ⋯,
        result := scaled.jitOfFn_1 y, result_eq := ⋯ };
  have x := scaled.jitOfFn_2.launch.arg_b0b1.revDeriv x y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    db0)
-/
#guard_msgs in
#print scaled.revDeriv

end NumLeanADKernel.Site.ModuleExample
