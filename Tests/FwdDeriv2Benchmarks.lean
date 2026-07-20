import NumLeanAD.Tactic.FwdDeriv2

open NumLean

set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option synthInstance.maxSize 100000

-- Toggle these independently when comparing tactic-owned and Lean profiler output.
-- set_option profiler true
-- set_option trace.profiler true

example (x dx : ℝ) : True := by
  have letLinear3 : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := z * t1
      let t3 := z * t2
      z * t3) (x, dx) ?_ := by
    fwd_deriv2 (profile := true) (maxDepth := 100) (maxSteps := 10000)
  trivial

example (x dx : ℝ) : True := by
  have letPrefixReuse3 : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := z * t1
      let t3 := z * t2 * t1
      z * t3 * t2 * t1) (x, dx) ?_ := by
    fwd_deriv2 (profile := true) (maxDepth := 100) (maxSteps := 10000)
  trivial

example (x dx : ℝ) : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := t1 * t1
      let t3 := t2 * t2
      t3 * t3) (x, dx)
    (have y := x
     have y_1 := y * y
     have y_2 := y_1 * y_1
     have y_3 := y_2 * y_2
     have dy := dx
     have dy_1 := y * dy + y * dy
     have dy_2 := y_1 * dy_1 + y_1 * dy_1
     have dy_3 := y_2 * dy_2 + y_2 * dy_2
     (y_3 * y_3, y_3 * dy_3 + y_3 * dy_3)) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2 (profile := true) (maxDepth := 100) (maxSteps := 10000)
  case eq =>
    syntactic_rfl

example (x dx : ℝ) : True := by
  have letSquare8 : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := t1 * t1
      let t3 := t2 * t2
      let t4 := t3 * t3
      let t5 := t4 * t4
      let t6 := t5 * t5
      let t7 := t6 * t6
      let t8 := t7 * t7
      t8 * t8) (x, dx) ?_ := by
    fwd_deriv2 (profile := true) (maxDepth := 200) (maxSteps := 1000000)
  trivial

example (x dx : ℝ) : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := t1 * t1
      let t3 := t2 * t2
      let t4 := t3 * t3
      let t5 := t4 * t4
      let t6 := t5 * t5
      let t7 := t6 * t6
      let t8 := t7 * t7 + t1 + t2 + t3 + t4 + t5 + t6
      t8 * t8) (x, dx)
    (have t0 := x
     have t1 := t0 * t0
     have t2 := t1 * t1
     have t3 := t2 * t2
     have t4 := t3 * t3
     have t5 := t4 * t4
     have t6 := t5 * t5
     have t7 := t6 * t6
     have s0 := t7 * t7
     have s1 := s0 + t1
     have s2 := s1 + t2
     have s3 := s2 + t3
     have s4 := s3 + t4
     have s5 := s4 + t5
     have s6 := s5 + t6
     have dt0 := dx
     have dt1 := t0 * dt0 + t0 * dt0
     have dt2 := t1 * dt1 + t1 * dt1
     have dt3 := t2 * dt2 + t2 * dt2
     have dt4 := t3 * dt3 + t3 * dt3
     have dt5 := t4 * dt4 + t4 * dt4
     have dt6 := t5 * dt5 + t5 * dt5
     have dt7 := t6 * dt6 + t6 * dt6
     have ds := t7 * dt7 + t7 * dt7 + dt1 + dt2 + dt3 + dt4 + dt5 + dt6
     (s6 * s6, s6 * ds + s6 * ds)) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2 (profile := true) (maxDepth := 200) (maxSteps := 1000000)
  case eq =>
    syntactic_rfl


example (x dx : ℝ) : True := by
  have letSquare8 : HasFwdDeriv ℝ (fun z : ℝ =>
      let t1 := z * z
      let t2 := t1 * t1
      let t3 := t2 * t2
      let t4 := t3 * t3
      let t5 := t4 * t4
      let t6 := t5 * t5
      let t7 := t6 * t6
      let t8 := t7 * t7 + t1 + t2 + t3 + t4 + t5 + t6
      t8 * t8) (x, dx) ?_ := by
    apply hasFwdDeriv_ydy_congr
    case deriv =>
      fwd_deriv2 (profile := true) (maxDepth := 200) (maxSteps := 1000000)
    case eq =>
     conv => lhs
  trivial

-- Cumulative prefix dependencies form a lower-triangular dependency graph. This
-- strict check records the let order produced directly by theorem application.
example (x dx : ℝ) : HasFwdDeriv ℝ (fun z : ℝ =>
      let q1 := z * z
      let p1 := q1 + z
      let q2 := p1 * p1
      let p2 := q2 + q1
      let p3 := p2 + z
      let q3 := p3 * p3
      q3 * q3) (x, dx)
    (have y := x
     have q1 := y * y
     have p1 := q1 + y
     have q2 := p1 * p1
     have p2 := q2 + q1
     have p3 := p2 + y
     have q3 := p3 * p3
     have dy := dx
     have dp1 := y * dy + y * dy + dy
     have dp3 := p1 * dp1 + p1 * dp1 + (y * dy + y * dy) + dy
     have dq3 := p3 * dp3 + p3 * dp3
     (q3 * q3, q3 * dq3 + q3 * dq3)) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2 (profile := true) (maxDepth := 200) (maxSteps := 1000000)
  case eq =>
    syntactic_rfl

-- Four independent diagonal branches followed by a wide top-row reduction.
-- This stresses nested projections, breadth-wise scheduling, and fan-in CSE.
example (a b c d da db dc dd : ℝ) : True := by
  have diagonalTopRow : HasFwdDeriv ℝ
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        let d1 := p.1.1 * p.1.1
        let d2 := p.1.2 * p.1.2
        let d3 := p.2.1 * p.2.1
        let d4 := p.2.2 * p.2.2
        let s1 := d1 + d2
        let s2 := s1 + d3
        let s3 := s2 + d4
        s3 * s3)
      (((a, b), (c, d)), ((da, db), (dc, dd))) ?_ := by
    fwd_deriv2 (profile := true) (maxDepth := 300) (maxSteps := 1000000)
  trivial

-- Fan-out/fan-in with banded and skip dependencies. The same intermediates are
-- consumed along several paths, exercising result caching and root CSE together.
example (x dx : ℝ) : True := by
  have diamondAndSkips : HasFwdDeriv ℝ (fun z : ℝ =>
      let root := z * z
      let left := root * z
      let right := root * root
      let cross := left * right
      let skip1 := cross + root
      let skip2 := skip1 + left
      let join := skip2 * right
      join + cross) (x, dx) ?_ := by
    fwd_deriv2 (profile := true) (maxDepth := 300) (maxSteps := 1000000)
  trivial
