import NumLeanAD.Tactic.FwdDeriv2

open NumLean

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Scalar

variable {x dx c : 𝕜}

example : HasFwdDeriv 𝕜 (fun x : 𝕜 => x) (x, dx) (x, dx) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

example : HasFwdDeriv 𝕜 (fun _ : 𝕜 => c) (x, dx) (c, 0) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

example : HasFwdDeriv 𝕜 (fun x : 𝕜 => x + x) (x, dx)
    (x + x, dx + dx) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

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

end Scalar

section Products

variable {x dx y dy : 𝕜}

example : HasFwdDeriv 𝕜 (fun p : 𝕜 × 𝕜 => (p.1, p.2)) ((x, y), (dx, dy))
    ((x, y), (dx, dy)) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

example : HasFwdDeriv 𝕜 (fun p : 𝕜 × 𝕜 => p.1) ((x, y), (dx, dy)) (x, dx) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

end Products

section Structural

variable {x dx : 𝕜}

example : HasFwdDeriv 𝕜 (fun x : 𝕜 => let y := x * x; y + x) (x, dx)
    (have y := x
     have dy := dx
     have y_1 := y * y
     (y_1 + y, y * dy + y * dy + dy)) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

example : HasFwdDeriv 𝕜 (fun x : 𝕜 => fun _ : Fin 2 => x) (x, dx)
    (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => 𝕜) (fun _ => 𝕜)
      (fun _ => (x, dx))) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

end Structural

section LocalRule

variable {X TX Y TY : Type*}
variable [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
variable [NormedAddCommGroup TY] [NormedSpace 𝕜 TY]
variable [TopologicalSpace X] [FiberedAddTorsor.TopologicalFiberedAddTorsor TX X]
variable [TopologicalSpace Y] [FiberedAddTorsor.TopologicalFiberedAddTorsor TY Y]
variable {f : X → Y} {xdx : X × TX} {ydy : Y × TY}

example (h : HasFwdDeriv 𝕜 f xdx ydy) : HasFwdDeriv 𝕜 f xdx ydy := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

end LocalRule

section RegisteredRules

def twice (x : 𝕜) := x + x

theorem twiceBad {xdx : 𝕜 × 𝕜} (_ : False) :
    HasFwdDeriv 𝕜 twice xdx (xdx.1 + xdx.1, xdx.2 + xdx.2) := by
  contradiction

theorem twiceRule {xdx : 𝕜 × 𝕜} :
    HasFwdDeriv 𝕜 twice xdx (xdx.1 + xdx.1, xdx.2 + xdx.2) := by
  simpa [twice] using hasFwdDeriv_add (hasFwdDeriv_id (𝕜 := 𝕜) xdx)
    (hasFwdDeriv_id (𝕜 := 𝕜) xdx)

attribute [fwd_deriv 3000] twiceBad
attribute [fwd_deriv 2000] twiceRule

example {x dx : 𝕜} : HasFwdDeriv 𝕜 twice (x, dx) (x + x, dx + dx) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

inductive AutoWitness : Prop where
  | intro : AutoWitness

def marked (x : 𝕜) := x

theorem markedRule {xdx : 𝕜 × 𝕜}
    (_ : AutoWitness := by exact AutoWitness.intro) : HasFwdDeriv 𝕜 marked xdx xdx := by
  simpa [marked] using hasFwdDeriv_id (𝕜 := 𝕜) xdx

attribute [fwd_deriv 2000] markedRule

example {x dx : 𝕜} : HasFwdDeriv 𝕜 marked (x, dx) (x, dx) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

end RegisteredRules

section ForallRecursive

variable {ι : Type*} [DecidableEq ι]
variable {u : Finset ι} {A : ι → 𝕜 → 𝕜} {x dx : 𝕜} {ydy : ι → 𝕜 × 𝕜}

example (h : ∀ i ∈ u, HasFwdDeriv 𝕜 (A i) (x, dx) (ydy i)) :
    HasFwdDeriv 𝕜 (∑ i ∈ u, A i) (x, dx) (∑ i ∈ u, ydy i) := by
  apply hasFwdDeriv_ydy_congr
  case deriv =>
    fwd_deriv2
  case eq =>
    syntactic_rfl

end ForallRecursive
