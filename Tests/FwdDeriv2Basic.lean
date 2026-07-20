import NumLeanAD.Tactic.FwdDeriv2

open NumLean

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x dx : 𝕜}

example : HasFwdDeriv 𝕜 (fun x : 𝕜 => x * x * x) (x, dx)
    (have y := x
     have y_1 := y * y
     have dy := dx
     have dy_1 := y * dy + y * dy
     (y_1 * y, y_1 * dy + y * dy_1)) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl
