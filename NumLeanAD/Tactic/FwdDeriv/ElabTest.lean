import NumLeanAD.Tactic.FwdDeriv

namespace NumLean.Tactic.FwdDeriv.ElabTest

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) ?_ := by
    fwd_deriv (profile := false)
  trivial

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => (z, z).1) x (x, x).1 (x, dx) ?_ := by
    fwd_deriv (maxSteps := 10000)
  trivial

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => let y := z + z; y * z) x
      (let y := x + x; y * x) (x, dx) ?_ := by
    fwd_deriv (proof := full)
  trivial

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => fun _ : Fin 2 => z) x
      (fun _ : Fin 2 => x) (x, dx) ?_ := by
    fwd_deriv (maxDepth := 100)
  trivial

example (x dx : Fin 2 → ℝ) (i : Fin 2) : True := by
  have : HasFwdDeriv ℝ (fun z : Fin 2 → ℝ => z i) x (x i) (x, dx) ?_ := by
    fwd_deriv
  trivial

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) ?_ := by
    fwd_deriv (proof := synthetic)
  trivial

/-- error: expected a goal headed by NumLean.HasFwdDeriv, got
  True -/
#guard_msgs in
example : True := by
  fwd_deriv

variable (x dx : ℝ)
#fwd_deriv (profile := true) HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _
#fwd_deriv (maxSteps := 10000) HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _
#fwd_deriv (proof := synthetic) HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _

/-- error: Structure `Config` does not have a field named `bogus` -/
#guard_msgs in
#fwd_deriv (bogus := true) HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _

end NumLean.Tactic.FwdDeriv.ElabTest
