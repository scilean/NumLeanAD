# `HasFwdDeriv` design

## Purpose

`HasFwdDeriv` is intended to be the proposition synthesized by a future forward-mode AD tactic.
The tactic starts with a goal resembling

```lean
HasFwdDeriv 𝕜 f x e xdx ?edy
```

where:

- `f` is the mathematical function whose tangent derivative justifies the result;
- `x` is a symbolic input expression, usually a tuple of free variables;
- `e` is the symbolic expression being differentiated and satisfies `e = f x`;
- `xdx` is the generated dual input program;
- `?edy` is an output metavariable that the tactic must assign to a generated dual program and
  prove correct.

The relation deliberately keeps the symbolic expressions and generated dual programs separate:

```lean
structure HasFwdDeriv (f : X → Y) (x : X) (y : Y)
    (xdx : X × TX) (ydy : Y × TY) : Prop where
  deriv : ∃ f' : TX →L[𝕜] TY,
    HasTDerivAt f f' xdx.1 ∧
    y = f x ∧
    ydy = (f xdx.1, f' xdx.2)
```

This records two related but distinct evaluations:

```text
symbolic:  x     ↦ y       with y = f x
dual:      xdx   ↦ ydy     with ydy = (f xdx.1, f' xdx.2)
```

There is intentionally no requirement that `x = xdx.1`. That equality normally holds at the
top-level goal, but does not hold syntactically for internal composition steps.

## Composition

Suppose `e₁` contains the free variables represented by `x`, while `e₂` contains a fresh symbolic
variable `y`. Composition uses

```lean
theorem hasFwdDeriv_comp {x y e₁ e₂ xdx ydy zdz}
    {g : X → Y} (hg : HasFwdDeriv 𝕜 g x e₁ xdx ydy)
    {f : Y → Z} (hf : HasFwdDeriv 𝕜 f y e₂ ydy zdz) :
    HasFwdDeriv 𝕜 (fun x => f (g x)) x (f e₁) xdx zdz
```

The premises provide two parallel substitution paths:

```text
symbolic:
  e₁ = g x
  e₂ = f y
  apply the outer abstraction to the concrete inner expression to obtain f e₁

dual program:
  ydy.1 = g xdx.1
  zdz.1 = f ydy.1
```

The outer symbolic input `y` and evaluated primal `ydy.1` serve different purposes. The former is
used to decompose `e₂`; the latter is the generated primal result passed to the outer derivative.
Using `f e₁` rather than `f (g x)` preserves the concrete symbolic expression produced by the
inner premise. Its correctness follows from `e₁ = g x`.

## Compose symbolic outputs

Every compositional rule must construct its symbolic output from the symbolic outputs of its
premises. It must not reconstruct that expression by applying the abstract mathematical functions
to `x`. For example, multiplication has the shape

```lean
(hc : HasFwdDeriv 𝕜 c x e₁ xdx ydy)
(hd : HasFwdDeriv 𝕜 d x e₂ xdx zdz) :
HasFwdDeriv 𝕜 (fun x => c x * d x) x (e₁ * e₂) xdx ...
```

The symbolic equalities from the premises prove `e₁ * e₂ = c x * d x`. The same principle gives

```text
pairing:    (e₁, e₂)
addition:   e₁ + e₂
subtraction:e₁ - e₂
negation:   -e
scaling:    c • e
smul:       e₁ • e₂
sum:        ∑ i, e i
norm:       ‖e‖
inner:      inner e₁ e₂
norm square:‖e‖²
```

Expressions such as `c x * d x` are propositionally equivalent, but using them discards the
concrete syntax that the extra symbolic arguments were introduced to retain.

## Apply, pi, and let rules

Finite function spaces require rules for evaluation and pointwise construction. The implementation
currently uses `[Fintype I]`; it can be specialized to NumLean's `IndexType` later if the tactic
needs its explicit cardinality and indexing operations.

The apply rule projects both parts of an opaque dual function input at the same index:

```lean
theorem hasFwdDeriv_apply {I : Type*} [Fintype I] (i : I)
    (x : I → X) (xdx : (I → X) × (I → TX)) :
    HasFwdDeriv 𝕜 (fun x : I → X => x i) x (x i) xdx
      (let (x, dx) := xdx
       (x i, dx i))
```

The pi rule assembles independently computed component results into one primal function and one
tangent function:

```lean
theorem hasFwdDeriv_pi {I : Type*} [Fintype I]
    {f : X → I → Y} {x : X} {e : I → Y}
    {xdx : X × TX} {ydy : I → Y × TY}
    (hf : ∀ i, HasFwdDeriv 𝕜 (fun x => f x i) x (e i) xdx (ydy i)) :
    HasFwdDeriv 𝕜 f x e xdx
      (Equiv.arrowProdEquivProdArrow I (fun _ => Y) (fun _ => TY) ydy)
```

This uses a finite pointwise `FiberedAddTorsor` instance. The algebraic instance defines fibers,
`+ᵥ`, and `-ᵥ` pointwise. The topological instance requires a finite index type because its
eventual-fiber proof intersects one neighborhood condition for every component.

The let rule must distinguish the newly introduced context variable from the complete old context:

```lean
theorem hasFwdDeriv_let {x y e₁ e₂ xdx ydy zdz}
    {g : X → Y} (hg : HasFwdDeriv 𝕜 g x e₁ xdx ydy)
    {f : Y → X → Z}
    (hf : HasFwdDeriv 𝕜 (fun yx : Y × X => f yx.1 yx.2) (y, x) e₂
      (let (y, dy) := ydy
       let (x, dx) := xdx
       ((y, x), (dy, dx))) zdz) :
    HasFwdDeriv 𝕜
      (fun x =>
        let y := g x
        f y x)
      x (f e₁ x) xdx zdz
```

It is crucial that the body has type

```text
f : Y → X → Z
```

where `Y` is the new variable and `X` is the entire previous context. The combined context is
therefore `Y × X`: the new variable is prepended while the old context remains intact on the
right. Repeated let-introduction produces the natural right-associated context

```text
X₁ × (X₂ × (X₃ × ... × Xₙ))
```

rather than the undesirable left-associated context

```text
(((Xₙ × ... × X₃) × X₂) × X₁).
```

Preserving this bracketing avoids repeatedly reassociating large contexts and makes projection,
dependency tracking, and generated tangent tuples follow one stable convention.

## Preserve whole dual expressions

Rule statements must keep `xdx`, `ydy`, and `zdz` as whole expressions. A generated result may be
of the form

```lean
let a₁ := ...
let a₂ := ...
...
(y, dy)
```

where both `y` and `dy` use the same intermediate values. Splitting the theorem parameters into
separate `y` and `dy` arguments can destroy this representation and duplicate work.

Rules should instead consume an opaque pair and destructure it once in their generated output:

```lean
let (y, dy) := ydy
let (z, dz) := zdz
(y * z, y * dz + z * dy)
```

Composition is especially important: it threads `ydy` directly from the inner rule to the outer
rule without projecting or rebuilding it.

## One-shot projection rule

Detecting missing input variables is a crucial tactic step. If

```text
x = (x₁, ..., xₙ)
```

but the symbolic output uses only a small subset of these variables, the tactic should not remove
the unused inputs by repeatedly applying `fst`, `snd`, and pairing rules. For a large input where
the output uses only one variable, that approach creates a large proof term and performs work
proportional to the original tuple structure.

Instead, the tactic should construct one projection which compresses the domain in a single step:

```text
p₁ : X → X₁       selects all used variables
p₂ : X → X₂       selects all omitted variables
q  : X₁ → X₂ → X  reconstructs the original input
```

It then factors the mathematical function as

```text
f = g ∘ p₁
```

and differentiates `g` over the smaller space `X₁`. If only one out of many variables occurs in
the symbolic output, the recursive differentiation problem immediately becomes one-dimensional
rather than traversing the full input tuple.

For the torsor-based forward relation, the projection should carry its tangent derivative

```text
dp₁ : TX →L[𝕜] TX₁
```

and generate the compressed dual input as one whole expression:

```lean
let x₁ := p₁ xdx.1
let dx₁ := dp₁ xdx.2
(x₁, dx₁)
```

A schematic forward theorem is:

```lean
theorem hasFwdDeriv_proj
    {f : X → Y} {g : X₁ → Y}
    {p₁ : X → X₁} {dp₁ : TX →L[𝕜] TX₁}
    {x : X} {u : X₁} {e : Y}
    {xdx : X × TX} {ydy : Y × TY}
    (hp₁ : HasTDerivAt p₁ dp₁ xdx.1)
    (hg : HasFwdDeriv 𝕜 g u e
      (let x₁ := p₁ xdx.1
       let dx₁ := dp₁ xdx.2
       (x₁, dx₁)) ydy)
    (hu : u = p₁ x)
    (hf : f = fun x => g (p₁ x)) :
    HasFwdDeriv 𝕜 f x (g u) xdx ydy
```

This is mathematically a specialized composition rule, but it should be a dedicated tactic rule.
The tactic can construct the projection and its derivative directly, then invoke the recursive AD
procedure only once on the compressed expression. This avoids assembling a large chain of generic
projection and pairing rules.

The optimization is especially important for reverse mode. After differentiating on `X₁`, the
reverse pass injects the result back into the full tangent or cotangent space with zeros in omitted
positions:

```lean
let dx₁ := dg' dy
let dx := q dx₁ 0
dx
```

Without one-shot projection, zeros for unused inputs are propagated through the entire reverse
program. With projection, omitted variables disappear before recursive differentiation and are
restored only once at the end.

The reverse rule requires a genuine decomposition certificate, not only continuity or linearity
of `p₁`. A future `Decomposition p₁ p₂ q` should establish at least reconstruction

```text
q (p₁ x) (p₂ x) = x
```

and the tangent/cotangent compatibility needed to prove that `fun dx₁ => q dx₁ 0` is the pullback
of `p₁`. This is automatic for generated tuple projections but is not valid for an arbitrary
continuous linear map.

The dependency cache drives this rule. It should provide the exact subset of input variables used
by the symbolic output. From that subset, the tactic generates `X₁`, `X₂`, `p₁`, `p₂`, `q`, the
forward tangent projection, the reverse zero-injection, and their proof certificates in one step.

## Tactic invariants

At the tactic entry point, `x` and `xdx` are expected to resemble

```text
x   = (x₁, ..., xₙ)
xdx = ((x₁, ..., xₙ), (dx₁, ..., dxₙ))
```

This is an entry-point invariant, not a requirement of `HasFwdDeriv`. Internal rules must accept
arbitrary dual programs because an intermediate `ydy` can contain nested `let` bindings rather
than only free variables.

When decomposing a symbolic expression, cache its dependency set

```text
freeVariables(expression) ∩ {x₁, ..., xₙ}
```

rather than only a Boolean indicating whether all inputs occur. The set identifies constants,
partial dependencies, and reusable subexpressions. Input ordering and the association `xᵢ ↦ dxᵢ`
should come from the validated tuple structure of `x` and `xdx`, not from generic free-variable
traversal order.

The tactic should assign the output metavariable only after the selected rule and all generated
proof obligations succeed. This avoids leaving partial assignments when a candidate rule fails.

## Mathematical role of `f`

The symbolic expression is useful for efficient decomposition, but it is not a replacement for
the mathematical function. `f` remains necessary because `HasTDerivAt f f' xdx.1` is the semantic
justification for the generated tangent. The equality `y = f x` connects the symbolic expression
to that function, while the final pair equality connects the generated dual program to its value
and directional derivative.
