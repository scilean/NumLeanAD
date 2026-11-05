module

public import NumLeanADGradBench.Llsq
public import NumLeanAD.NumLean.Tape.Rules
public import NumLeanAD.NumLean.Tape.Stack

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

/-- `llsq/gradient` in tape form, as `Llsq.gradient`. -/
def llsqGradientStack {m : Nat} (x : R^[m]) (n : Nat) : R^[m] := Llsq.gradient (Rs := Rs) x n

end NumLeanADNumLeanTests.TapeEngine
