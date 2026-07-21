import NumLeanAD.Tactic.FwdDeriv2

open NumLean

set_option maxHeartbeats 0
set_option maxRecDepth 10000

example (x : ℝ) : True := by
  have square : HasRevDeriv ℝ (fun z : ℝ => z * z) x ?_ := by
    fwd_deriv2 (profile := true)
  trivial

example (a b c d : ℝ) : True := by
  have nestedProjection : HasRevDeriv ℝ
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) ((a, b), (c, d)) ?_ := by
    fwd_deriv2 (profile := true)
  trivial

example (x : ℝ) : HasRevDeriv ℝ (fun z : ℝ => z * z) x
    (x * x, fun dy dx =>
      let dx := dx + x * dy
      dx + x * dy) := by
  apply hasRevDeriv_ydf'_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

example (a b c d : ℝ) : HasRevDeriv ℝ
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) ((a, b), (c, d))
    (c, fun dc dxy => (dxy.1, (dxy.2.1 + dc, dxy.2.2))) := by
  apply hasRevDeriv_ydf'_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

example (x y : ℝ) : True := by
  have constant : HasRevDeriv ℝ (fun _ : ℝ => y) x ?_ := by
    fwd_deriv2
  trivial

example (a b : ℝ) : HasRevDeriv ℝ
    (fun p : ℝ × ℝ => p.1 * p.1) (a, b)
    (a * a, fun dy dx =>
      let dx_1 := dx.1 + a * dy
      (dx_1 + a * dy, dx.2)) := by
  apply hasRevDeriv_ydf'_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl
