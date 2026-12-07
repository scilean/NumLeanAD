/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Llsq
public import NumLeanAD.Rules.NumLean.Tape.Rules
public import NumLeanAD.Rules.NumLean.Tape.Stack

@[expose] public section

/-!
# Tape-form folds through the engine

`Llsq.gradient` is the tape form of both loops, synthesized by the engine; `tapebench` times it
against `Llsq.gradientClosure` and the hand-written `gradientTape`/`gradientTapeAcc`, and checks the
results.
-/

namespace NumLeanADNumLeanTests.TapeEngine

open NumLean NumLeanAD NumLeanADGradBench NumLeanADGradBench.Llsq

variable {R Rs : Type} [RealModelOps R Rs]

/-- `llsq/gradient` in closure form: the two folds run forward, their pullbacks backward through the
taped closures. To compare with the tape form. -/
def _root_.NumLeanADGradBench.Llsq.gradientClosure {m : Nat} (x : R^[m]) (n : Nat) : R^[m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => primal (Rs := Rs) x n) x).2 1
  rewrite_by
    simp -zeta only [primal, horner, NumLeanADGradBench.sum, for_all_simp]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- `llsq/gradient` in tape form, as `Llsq.gradient`. -/
def llsqGradientStack {m : Nat} (x : R^[m]) (n : Nat) : R^[m] := Llsq.gradient (Rs := Rs) x n

end NumLeanADNumLeanTests.TapeEngine
