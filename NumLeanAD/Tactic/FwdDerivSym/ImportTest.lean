import NumLeanAD.Tactic.FwdDerivSym

namespace NumLean.Tactic.FwdDerivSym.ImportTest

variable (x dx : ℝ)

example : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) ?_ := by
    fwd_deriv_sym
  trivial

#fwd_deriv_sym
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) _

end NumLean.Tactic.FwdDerivSym.ImportTest
