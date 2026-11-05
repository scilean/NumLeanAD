module

public import NumLeanADGradBench.Llsq
public import NumLeanAD.NumLean.Tape.Rules
public import NumLeanAD.NumLean.Tape.Stack

@[expose] public section

/-!
# Tape-form folds through the engine

`Llsq.gradient` with both of its loops in tape form, synthesized by the engine: the file opts in to
the stack rule of `for_all_fast` (a local attribute, as `Gmm.lean` does for the stored `ofFn` rules),
and everything else is the same call as `Llsq.gradient`. `tapebench` times it against the closure
form and the hand-written `gradientTape`/`gradientTapeAcc`, and checks the results.
-/

namespace NumLeanADNumLeanTests.TapeEngine

open NumLean NumLeanAD NumLeanADGradBench NumLeanADGradBench.Llsq

variable {R Rs : Type} [RealModelOps R Rs]

attribute [local data_synth 1200] forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule

/-- `llsq/gradient` with the stack rule on both loops: no closure per step. -/
def llsqGradientStack {m : Nat} (x : R^[m]) (n : Nat) : R^[m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => primal (Rs := Rs) x n) x).2 1
  rewrite_by
    simp -zeta only [primal, horner, NumLeanADGradBench.sum, for_all_simp]
    simp -zeta only [revFDeriv_simproc, ops_simp]

end NumLeanADNumLeanTests.TapeEngine
