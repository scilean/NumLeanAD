import NumLeanAD.Tactic.FwdDeriv2

open NumLean

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x dx : 𝕜}

example : HasFwdDeriv 𝕜 (fun x : 𝕜 => x * x * x) (x, dx)
    (have y := x * x
     have y_1 := y * dx
     have y_2 := x * dx
     (y * x, y_1 + x * (y_2 + y_2))) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl
