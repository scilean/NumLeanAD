import NumLeanAD.Tactic.FwdDeriv

namespace NumLean.Tactic.FwdDeriv.NewPlanTest

open NumLean
open FiberedAddTorsor

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := z * t1
      let t3 := z * t2
      z * t3) (x, dx) ?_ := by
    fwd_deriv
  trivial

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := z * t1
      let t3 := z * t2 * t1
      z * t3 * t2 * t1) (x, dx) ?_ := by
    fwd_deriv
  trivial

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := t1 * t1
      let t3 := t2 * t2
      t3 * t3) (x, dx) ?_ := by
    fwd_deriv
  trivial

def customMul (x y : ℝ) : ℝ := x * y

theorem hasFwdDeriv_customMul {TX X : Type*}
    [NormedAddCommGroup TX] [NormedSpace ℝ TX]
    [TopologicalSpace X] [TopologicalFiberedAddTorsor TX X]
    {xdx : X × TX} {ydy zdz : ℝ × ℝ} {f g : X → ℝ}
    (hf : HasFwdDeriv ℝ f xdx ydy) (hg : HasFwdDeriv ℝ g xdx zdz) :
    HasFwdDeriv ℝ (fun x => customMul (f x) (g x)) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       (customMul y z, y * dz + z * dy)) := by
  simpa [customMul, smul_eq_mul] using hasFwdDeriv_mul hf hg

attribute [fwd_deriv 1200] hasFwdDeriv_customMul

example (x dx : ℝ) : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => customMul (customMul z z) z) (x, dx) ?_ := by
    fwd_deriv
  trivial

end NumLean.Tactic.FwdDeriv.NewPlanTest
