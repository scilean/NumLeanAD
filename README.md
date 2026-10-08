# NumLeanAD

## Lean 4.34.1 baseline

The active build is a minimal Mathlib-backed smoke test for the new SymM implementation.
The active Lean files use the module system. `NumLeanAD.lean` re-exports Mathlib with
`public import Mathlib`; `Main.lean` imports Mathlib directly; `Tests.lean` checks a small theorem.
Lake builds only the explicitly listed roots, so the older experimental submodules are outside
the active build. Mathlib is pinned directly to `v4.34.1`; NumLean integration is a later step.

Fetch the prebuilt dependencies and verify them before building:

```bash
lake exe cache get
lake build --no-build Mathlib
lake build
lake env lean Main.lean
```

If the no-build check fails, repair/fetch the matching cache rather than compiling Mathlib.

The implementation plan is [ai/notes/data_synth_fast_plan.md](ai/notes/data_synth_fast_plan.md) (its predecessor, `data_synth_symm_plan.md`, is archived at tag `archive/data-synth-arena-v1`).

## Historical symbolic forward derivatives (Lean 4.30)

The interface and measurements below describe the earlier experimental implementation, which has
not been migrated to 4.34.1 and is not part of the active build.

Import the independent full-proof interface:

```lean
import NumLeanAD.Tactic.FwdDerivSym

example (x dx : ℝ) :
    HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) ?_ := by
  fwd_deriv_sym

#fwd_deriv_sym
  HasFwdDeriv ℝ (fun z : ℝ => z * z) x (x * x) (x, dx) _
```

`fwd_deriv_sym` always realizes, checks, and transactionally commits a complete proof. The checked
command `#fwd_deriv_sym` accepts the same `HasFwdDeriv` type with a bare final `_`, fully realizes and
checks it, and then discards both proof and output assignments without modifying the environment.

The supported options are:

| Option | Default | Meaning |
|---|---:|---|
| `profile` | `false` | Emit separate S1-S5 phase data. No timings are collected or printed when false. |
| `maxDepth` | `100` | Maximum recursive child depth; the root is depth zero. |
| `maxSteps` | `10000` | Maximum search targets entered by one invocation. |

Legacy proof controls such as `proof`, `transparency`, and `productProjection` are rejected. There is
no synthetic or data-only mode in this interface.

### Current support

| Syntax/rule family | Status |
|---|---|
| identity and constant | Supported structurally |
| product construction, `fst`, `snd`, explicit product projection | Supported |
| `+`, `-`, `*`, `inner`, `norm_sq` | Supported |
| scalar multiplication via `smul_const`, `smul_search`, `smul_prod_search` | Supported |
| indexed/function evaluation through registered `hasFwdDeriv_apply` | Supported |
| arbitrary opaque function application | Unsupported unless a registered rule exposes its derivative |
| `neg`, captured-left `const_smul` | Unsupported: pattern mismatch |
| `norm` | Unsupported: derivative-map data binder is undetermined |
| `sum`, `sum_search` | Unsupported: forall-recursive premises are not implemented |
| `comp` | Unsupported: hidden intermediate data is undetermined |
| leading finite `forall`/Pi and `autoParam` rules | Legacy-only; Sym does not implement these premise forms |
| exact componentwise product torsors and heterogeneous/universe-polymorphic projections | Supported |

### Compatibility

Stage S7 differentially checks the legacy full-proof `fwd_deriv` tactic against `fwd_deriv_sym`.

| Capability | `fwd_deriv` | `fwd_deriv_sym` | S7 expectation |
|---|---|---|---|
| identity, constant, products, application, arithmetic, inner/norm-square, variable smul | Supported | Supported | Definitionally equal output and kernel-accepted proof |
| ProductProjection (one/contiguous/sparse/deep, homogeneous/heterogeneous, exact source/output torsors) | Supported | Supported | Definitionally equal output; legacy proof root is `hasFwdDeriv_productProjection`, Sym root is `hasFwdDeriv_productProjection_compatibleSource` |
| leading lets currently accepted by both | Supported | Supported | Definitionally equal output with closed exact root proof |
| `neg`, captured-left `const_smul`, finite sums, finite Pi, `autoParam` | Supported | Unsupported | Precise, deterministic Sym rejection; no fallback |
| `norm`, composition | Supported when their required derivative premises/side conditions are available | Unsupported | Precise, deterministic Sym rejection; no fallback |
| Deep exact-instance and heterogeneous exact-output projection cases | Supported | Supported | Shared; no current Sym-only capability divergence |

The aggregate default test target imports the S7 suite. It has 26 static shared fixtures and a
deterministic Meta-generated corpus defined by an explicit grammar: exhaustive scalar trees through
depth one, 32 fixed-seed depth-three trees, four product trees, and eight generated right-spine
projections. The generated corpus currently contains 62 cases: 59 shared successes and three precise
legacy-only cases. It also checks seven same-goal capability divergences, public-tactic rollback and
deterministic errors, direct no-fallback call paths, and four ordinary kernel declarations produced
through full arithmetic/projection synthesis.

Unsupported diagnostics report one deterministic primary reason, attempted rules, configured and
consumed limits, rejection counts, and exact product-coherence failures when applicable. Profiling
also reports a collision-prone diagnostic recipe fingerprint and a pointer-free selected recipe DAG:
the fingerprint is an equality hint, never a cache key, security identity, or substitute for exact
structural/output comparison. The DAG reports stable node indices, each node's
rule and structural kind, ordered child indices, root index, incoming-reference multiplicities, and
the total reused child references. Cache counts, proof DAG metrics, and commit status are also shown.
