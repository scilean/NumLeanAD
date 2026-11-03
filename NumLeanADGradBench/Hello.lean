module

public import NumLeanADGradBench.Common

@[expose] public section

/-! # GradBench `hello`: `square x = x * x`. -/

namespace NumLeanADGradBench.Hello

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

/-- `square x = x * x` (GradBench `hello/square`); its gradient `double x = 2 * x`. -/
def square (x : R) : R := x * x

-- AD rules the gradient needs: `HMul.hMul` (scalar product) only.

/-- The pullback of `square` at `x` applied to `dr`, synthesized: `x * dr + x * dr` (`simp` with
zeta: the program is two products, nothing to share). -/
def pullback (x dr : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in
    (revFDeriv R (fun x => square (Rs := Rs) x) x).2 dr
  rewrite_by simp only [square, revFDeriv_simproc, ops_simp]

/-- GradBench `hello/double`: the gradient of `square`, the pullback at the seed `1`, synthesized
(`x + x`). -/
def gradient (x : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in
    (revFDeriv R (fun x => square (Rs := Rs) x) x).2 1
  rewrite_by simp only [square, revFDeriv_simproc, ops_simp]

/-- The synthesized programs. -/
example (x dr : R) : pullback (Rs := Rs) x dr = x * dr + x * dr := rfl
example (x : R) : gradient (Rs := Rs) x = x + x := rfl

set_option linter.style.haveILetI false in
/-- `pullback` is the pullback of `square`: the same synthesis as a theorem at the lawful tier
(the engine's `conj x • dr` is `x * dr` there by `ops_simp`, not by `rfl`). -/
theorem pullback_spec [ToReal R] [LawfulRealModelOps R] :
    letI := rclikeOfRCOps R
    HasRevFDeriv R (fun x : R => square (Rs := Rs) x)
      (fun x => (square x, fun dr => pullback x dr)) := by
  letI := rclikeOfRCOps R
  refine hasRevFDeriv_from_hasRevFDeriv (by unfold square; data_synth) ?_
  funext x
  simp only [square, pullback, ops_simp]

end NumLeanADGradBench.Hello
