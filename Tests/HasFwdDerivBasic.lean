import NumLeanAD.AD.HasFwdDeriv

open NumLean

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x dx : 𝕜}

example : HasFwdDeriv 𝕜 (fun x : 𝕜 => x) (x,dx) (x,dx) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    apply hasFwdDeriv_id
  case eq =>
    rfl

example : HasFwdDeriv 𝕜 (fun x : 𝕜 => x*x*x) (x,dx)
    (have y := x;
     have y_1 := y * y;
     (y_1 * y, y_1 * dx + y * (y * dx + y * dx))):= by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    apply hasFwdDeriv_mul
    apply hasFwdDeriv_mul
    apply hasFwdDeriv_id
    apply hasFwdDeriv_id
    apply hasFwdDeriv_id
  case eq =>
    simp -zeta; lift_lets; simp -zeta; simp


example : HasFwdDeriv 𝕜 (fun x : 𝕜 => let t1 := x*x; let t2 := x*t1; let t3 := x*t2; x*t3) (x,dx)
    sorry := by
  apply hasFwdDeriv_ydy_congr
  case deriv => sorry
  case eq => sorry
  sorry


example : HasFwdDeriv 𝕜 (fun x : 𝕜 => let t1 := x*x; let t2 := x*t1; let t3 := x*t2*t1; x*t3*t2*t1) (x,dx)
    sorry := by
  apply hasFwdDeriv_ydy_congr
  case deriv => sorry
  case eq => sorry
  sorry


example : HasFwdDeriv 𝕜 (fun x : 𝕜 => let t1 := x*x; let t2 := t1*t1; let t3 := t2*t2; t3*t3) (x,dx)
    sorry := by
  apply hasFwdDeriv_ydy_congr
  case deriv => sorry
  case eq => sorry
  sorry
