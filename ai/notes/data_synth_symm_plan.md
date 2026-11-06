# NumLeanAD: clean-slate data synthesis with Lean 4.34.1 SymM

Workflow-archived: 2026-10-08, replaced by `data_synth_fast_plan.md`; its run (phases 1–5 done, phase 6 in progress) is tagged `archive/data-synth-arena-v1`. Kept as a record.

Created: 2026-10-02. Status: Phase 1 completed directly at Tomáš's request; Phase 2 is next. Bump commit: `2af0fe7cec443476d0892f8ebead7a5d54967deb` (`Bump to v4.34.1`). This note and the investigation/probes checkpoint the workflow inputs separately; no workflow gate or toolchain tag is claimed.

Workflow-allowed-paths: lean-toolchain, lakefile.lean, lake-manifest.json, NumLeanAD/, NumLeanAD.lean, Tests/, Tests.lean, Main.lean, README.md, .gitignore, .github/, ai/notes/, Benchmarks/, Benchmarks/scripts/

## Goal and decisions

Rebuild NumLeanAD around a generic theorem-guided `data_synth` engine using **Lean 4.34.1's actual `Lean.Meta.Sym.SymM`**, then instantiate it for NumLean forward and reverse differentiation.

Decisions from Tomáš on 2026-10-02:

- **The first phase is to bump NumLeanAD to Lean 4.34.1.** Work in this project, rather than beginning with a separately maintained experimental package or upgrading SciLean.
- A substantial clean slate is welcome. Earlier tactic attempts are not compatibility obligations; remove them if they obstruct the new architecture. Retain useful mathematics and independent examples selectively.
- Index rules by **function-property name and the distinguished function's body separately**. The full function does not need to be the matching pattern.
- Maximal expression sharing and progressive construction in one ever-increasing persistent local context are core requirements.
- Follow-up: a minimal Mathlib-only baseline is sufficient for the upgrade; the old code need not be recovered. Use Lean's module system in the active/new implementation files.

The reference investigation is `ai/data-synth-symm-4.34.1-investigation.md`; the version-specific executable probes are `ai/notes/DataSynthSymmProbe.lean`. This plan supersedes that report's initial recommendation to use a separate standalone package. Older `FwdDeriv*` plans are historical evidence, not competing implementation requirements.

## Workflow and launch prerequisites

Manager registration: `~/Documents/PersonalManager/workflows/projects/NumLeanAD.json`.
Manager project/launch note: `~/Documents/PersonalManager/projects/NumLeanAD.md`.

The existing runner reads `## Phase N:` sections from a note **inside the target repository** and marks a phase complete only after its gate. **Run this plan only: Phase 1 is done, so the next step is Phase 2, including the retention review and cleanup. There is no separate retention workflow or prerequisite plan.**

- Unit of work: a small compiling step within the next phase.
- Roles: existing planner, implementer, step reviewer, and independent gate reviewer.
- Flow: sequential phases, one phase per invocation by default; failed steps are replanned.
- Checks: scoped source diff, project/test build, proof integrity, then phase-specific evidence below.
- Isolation/results: AgentCall worktrees and accepted commits on the plan's core branch; no concurrent writers to one arena implementation/build workspace.
- Backends: inherit PersonalManager's configured defaults (worker `codex/gpt-5.6-terra`, gate `codex/gpt-5.6-sol`, high effort). No real run is authorized merely by writing this plan.

### Setup status before a real run

The toolchain upgrade was completed directly, so the runner no longer needs an upgrade mode to execute Phase 1. The active build is now green on 4.34.1 with cached Mathlib. The baseline is committed as `2af0fe7`, and the investigation/probes and initial plan as `545d0e2`. Commit subsequent plan edits before launching Phase 2 so its worktree sees them.

Normal runner restrictions still forbid lakefile/manifest/toolchain edits. Phase 2 can retain the established `NumLeanAD`/`NumLeanADTests` targets and extend their imports. If a later step actually needs a Lake configuration change or the eventual NumLean dependency pin, use a narrowly scoped setup step rather than contradicting the global prompt.

For any future dependency change: refresh the matching Mathlib cache and verify `lake build --no-build Mathlib` before ordinary builds. `copyPackages` creates one `.agentcall/packages` copy per target repository and `prepare` symlinks worktrees to it; use a private or toolchain/manifest-keyed package snapshot during an upgrade instead of mutating all worktrees' dependencies in place.

### Committed inputs and dependency pin

The runner forks the target's latest committed state, and dashboard discovery uses tracked Markdown files. Before a real run, checkpoint this plan, the investigation/probes, and any current changes that should be visible to agents. Inspect and preserve current uncommitted experiments and benchmark data deliberately; worktree creation does not include them automatically.

NumLean has a 4.34.1 bump at `5e852a68e0623a8631e565d59de871e76ca7d6a6`, visible locally on `forge/master` and `forge/agentcall/core/main` at investigation time. No `v4.34.1` tag was present. Prefer the stable toolchain tag when available, otherwise pin a verified immutable compatible revision from a reachable remote. Do not assume the existing GitHub URL already contains the forge-only work, and do not use a mutable local checkout as an unrecorded dependency.

NumLeanAD currently has no remote. Its workflow configuration initially leaves Forgejo publishing disabled; accepted work remains on the local core branch. Adding a NumLeanAD forge repository/PR publishing can be arranged separately.

The completed smoke baseline instead pins **Mathlib `v4.34.1` directly**, revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The active manifest contains no NumLean dependency. Resolve a compatible immutable NumLean pin when Phase 6 first needs its mathematics; the old on-disk package is not an active dependency or evidence of compatibility.

## Architecture contract

1. A long-lived `SymM` invocation owns one persistent sharing table and one append-only program arena. Re-enter the latest `MetaM` reader context after appending declarations.
2. Track physical context, lexical scope, and differentiation frame separately. Closing a child scope does not delete its physical declarations or make its assumptions visible to siblings.
3. Keep open bodies and environments during synthesis. Reconstruct lambdas/lets only at explicit, cached boundaries. Binder-environment traversal must avoid repeatedly instantiating the entire remaining let chain.
4. Use property name → body discrimination tree for candidate lookup. Record formal input positions, constant-capture independence, and function captures separately from theorem parameter slots.
5. Preserve raw output programs before pattern preprocessing. The stock compiler zeta-reduces arbitrary relation outputs; `shareCommon` is not let normalization.
6. Differentiate with respect to value-free formal declarations. Map them to evaluation values/let declarations explicitly; metadata alone cannot make a let-variable independent.
7. Normalize emitted lets and constructor projections incrementally, preserving nested pullback/callback scopes and dependent types.
8. Stable retained expressions contain no unresolved expression/universe metavariables. Scratch matching state must not escape or be rolled back across persistent arena appends.
9. Every public success returns the exact synthesized outputs and a complete certificate of the requested relation. Proof closure and kernel checking are part of the cost and correctness story.
10. Prove the mathematical rules actually used by new successes. A term accepted using inherited proof placeholders is not evidence of a verified AD implementation.
11. Use `module` in active/new Lean modules, with explicit public imports/sections where declarations must be exposed. Historical files are converted only if selected for retention.

Suggested new home: `NumLeanAD/Meta/Tactic/DataSynth/`, with tests under `Tests/DataSynth/`. This is a new implementation, not `FwdDeriv3` or another wrapper around the old recursive engine. Reuse small audited components where useful; do not import an entire old tactic tree to obtain one helper.

## Retention and cleanup policy

Tomáš explicitly permits removing most failed implementation attempts. There is no requirement to port or preserve the old `fwd_deriv`, `fwd_deriv_sym`, or `FwdDeriv2` interfaces.

During Phase 2, record a brief retain/extract/delete decision for each retired family in that phase's **Cleanup decisions** section below. Git history is the archive; do not copy entire old Lean trees into an `Archive/` directory that future builds then discover. This review is part of cleanup, not work to complete before running the plan.

Likely retirement candidates: `NumLeanAD/Meta/Tactic/FwdDeriv/`, `FwdDeriv2/`, `FwdDerivNew/`, `FwdDerivSym/`, their umbrella modules, implementation-specific tests, and obsolete benchmark runners. These are candidates, not an instruction to delete unread material blindly.

Evaluate for selective retention:

- `NumLeanAD/AD/` relation definitions and genuinely proved rules;
- `NumLeanAD/Mathlib/` calculus/torsor facts needed by those definitions;
- exact product/torsor descriptors and independent mathematical tests;
- semantic input/output examples and benchmark inputs that do not merely mirror an old implementation;
- the current investigation, 4.34.1 probes, and compact historical measurements.

Audit transitive proof dependencies of retained mathematics. Several existing AD rules have proof placeholders; track them explicitly and either prove, omit, or keep them outside the new verified active surface until needed. Cleanup is permission to retire experiments, not to relabel incomplete mathematics as proved.

Keep personal edits/autosave files and untracked benchmark results out of bulk cleanup until their contents have been inspected and useful work checkpointed. Do not use a repository-wide untracked-file purge. Never clear package/build directories as a substitute for a source-level cleanup.

## Phase 1: Bump NumLeanAD to Lean 4.34.1 [done]

Completed directly on 2026-10-02 at Tomáš's request, rather than by a workflow gate. He explicitly reduced the exit requirement to a cached Mathlib/module-system smoke build. The baseline record and verification evidence are included here.

### Baseline record

- Original HEAD: `156457c5df5b74300d760b5dd4968ca4651a399a`, Lean 4.30.0.
- Old direct dependency: NumLean `89d65bfb3e43ee290ba88ff915c961c798f440af` from `https://github.com/lecopivo/NumLean`; inherited Mathlib `v4.30.0`, revision `c5ea00351c28e24afc9f0f84379aa41082b1188f`.
- Old root imported `NumLeanAD.Basic`, `NumLeanAD.Meta.Tactic.FwdDeriv`, and NumLean, with unrestricted library globs. The default test root was `NumLeanAD.Meta.Tactic.FwdDerivSym.Test`; the `numleanad` executable used the NumLean array greeting in `Main.lean`.
- The old-toolchain baseline was deliberately not rebuilt: Tomáš requested the minimal upgrade instead of recovering those attempts.
- The new `NumLeanAD`/`NumLeanADTests` targets use explicit root-only globs. `Main.lean` is now a standalone smoke import, with no executable target.
- The old `Basic`, `AD`, `Mathlib`, and tactic subtrees, old tests, and benchmark runners remain on disk but disconnected from the active build. They have not been migrated or certified on 4.34.1; Phase 2 reviews and retires them selectively.
- Pre-existing normalization edits, the deleted benchmark autosave, other autosaves, and untracked benchmark directories remain as observed. They were not included in the bump/plan commits and have not been reviewed for bulk deletion.
- Initial non-module-system import attempts timed out; the subsequent module-system smoke build passed. Mathlib was not compiled during these attempts.

### Verification evidence

- Toolchain: `leanprover/lean4:v4.34.1`.
- Direct dependency: Mathlib `v4.34.1`, `d13f23b723b8a846827a245b89c10fc7d3f11612`; manifest regenerated with `lake update`.
- Mathlib's update hook decompressed 8,907 already-cached files; no download and no Mathlib module compilation were needed. It built only the cache utility and its support code.
- `lake build --no-build Mathlib`: all targets up to date (8,923 jobs).
- `lake build`: passed, compiling only the project roots `NumLeanAD` and `Tests` (8,927 total jobs).
- `lake env lean Main.lean`: passed.
- `lake build --no-build NumLeanAD NumLeanADTests`: all targets up to date (8,927 jobs).
- All 21 `DataSynthSymmProbe.lean` assertions passed under 4.34.1.
- `NumLeanAD.lean` uses `module` and `public import Mathlib`; `Main.lean` uses `module` and `import Mathlib`; `Tests.lean` contains one kernel-checked smoke theorem.
- No previous mathematical AD rule or tactic was ported or certified by this step. The bump is committed as `2af0fe7`; no tag was created.

### Work

1. Record the old toolchain/dependency pins, current active targets, baseline build result, and remaining uncommitted work in this phase's baseline record.
2. Set `lean-toolchain` to `leanprover/lean4:v4.34.1`, pin Mathlib `v4.34.1` directly for the smoke baseline, and regenerate the dependency manifest through Lake. Defer the compatible NumLean pin until the new mathematics requires it.
3. Establish a minimal honest active library/test surface on 4.34.1. It is permitted to disconnect obsolete tactic roots/tests in this step rather than port every failed attempt. Configure explicit Lake roots/globs as needed: dropping umbrella imports is insufficient if the library still builds every old submodule. Identify every disconnected family; full source retirement belongs to Phase 2.
4. Keep the Lake target names `NumLeanAD` and `NumLeanADTests` available. For this phase, Tomáš explicitly accepts a Mathlib import root and a small smoke theorem; a retained AD seed is not required.
5. Run the retained 4.34.1 API probes explicitly. If the installed Lean behavior differs, investigate the difference rather than changing assertions solely to obtain a pass.
6. Record the first accepted bump commit for the toolchain-tag policy. Agents do not commit/tag/push themselves; the workflow owns accepted commits, and tag publication follows the manager's policy.

### Exit criterion

`lean --version` reports 4.34.1 in the worktree; dependency revisions are reproducible and compatible; cached Mathlib is available without compiling it; `lake build NumLeanAD NumLeanADTests` succeeds on the selected active surface; the SymM probe command succeeds. The gate reviews changes to retained signatures, binders, typeclass instances, and definition semantics. The old-engine port has not consumed the phase under the guise of baseline repair.

## Phase 2: Retire failed attempts and establish the new project layout

### Work

1. Review the disconnected families listed in Phase 1, record retain/extract/delete decisions below, and remove obsolete tactic implementations, their dead imports, implementation-only tests, and redundant executable scaffolding.
2. Extract a small set of useful semantic fixtures and benchmark inputs before deleting their old runners. Preserve their mathematical expectations rather than obsolete internal APIs or exact generated variable names.
3. Establish the `NumLeanAD/Meta/Tactic/DataSynth/` core and `Tests/DataSynth/` test layout, a maintained test aggregation root, and a README naming the new scope and current capabilities.
4. Keep reusable mathematical definitions minimal; avoid retaining every experimental relation variant just because it exists. Document any deliberate retained-API redesign for gate review.
5. Wire all new regression tests into `NumLeanADTests`; remove the old default import of `NumLeanAD.Meta.Tactic.FwdDerivSym.Test`. Record active build/test commands and the retained-math proof status.

### Exit criterion

The active repository has one new synthesis architecture, not competing tactic generations. Every deletion has a retention/history entry; meaningful fixtures survive; old retired Lean trees are not relocated into the active build. Both standard targets build and the test root is nonempty. A user can identify the active implementation and its proof status from README and the inventory.

### Cleanup decisions

Pending Phase 2. Record short entries here as the cleanup runs: source family and original revision; useful mathematics/fixtures extracted and their new locations; retained or deleted code and the reason. No separate inventory file or preliminary workflow is required.

## Phase 3: Shared arena, lexical scopes, and mixed closure

### Work

Implement checked expression ingress, shared constructors, persistent declaration append, scope ownership, lexical-support analysis, and binder-environment import/emission. Add a mixed closer for lets, lambdas, and foralls with dependent types and cached closure boundaries.

Keep the original active-variable declarations independent from evaluation lets. Exercise the observed `mkLambdaFVarsS` dependent-domain limitation through a corrected local closer/restricted wrapper; do not treat the stock helper as a general mixed closer.

### Exit criterion

Kernel-checked round trips cover nested RHS lets, pair projections, nested output lambdas, dependent binder domains/types, and forbidden sibling capture. Persistent indices only increase, retained terms satisfy maximal-sharing checks, and no scratch metavariable escapes. A length-doubling let-chain test records traversal counts demonstrating that the importer/closer is not walking the entire suffix once per binding.

## Phase 4: Property-separated body indexing and compiled rules

### Work

1. Register generic relation schemas with known inputs, multiple output slots, and an optional distinguished function input.
2. Compile theorem binders, dependencies, recursive premises, priorities, level parameters, and original let-preserving output templates once.
3. Build a separate discrimination tree per property name over the function **body**, including useful operation/type/argument keys. Neither the full function nor the full relation is required to be the index pattern.
4. Distinguish theorem parameters, formal function inputs, independent constant captures, and allowed function captures. Begin with a useful first-order fragment and explicitly represented open closures.
5. Support a cached closed-function matching boundary only for rule shapes not yet compiled into the open-body path. Keep this path visible in profiling; it is not the default representation of every goal.
6. Establish isolated matching trials that export stable slot/obligation plans and do not append permanent declarations during a state snapshot interval.

### Exit criterion

A large collection of different lambda-body operations does not collapse into one attempted-candidate bucket. Two properties with identical bodies are separated. Constant-left multiplication cannot capture an active variable as a constant; supported function captures can depend on their allowed formals. Output lets survive compilation, instances/type constraints are checked, and candidate reconstruction uses the original theorem. Tests cover priority ordering and multiple outputs.

## Phase 5: Complete generic synthesis with incremental outputs and proofs

### Work

Implement the premise dependency worklist, recursive output-slot resolution, incremental output-program evaluation, stable result caches, and shared certificate construction. Cover simple toy relations with identity, constants, composition, products, and general lets before importing substantial AD machinery.

Use compiler-managed slots for unresolved candidate arguments; do not export temporary Lean metavariables. A failed parent can leave stable unreachable child results in the arena, but cannot rewind the persistent context or poison subsequent candidates. Finalization closes outputs and the witness into the caller's context.

### Exit criterion

Ordinary Lean declarations check full synthesized certificates for a let chain, a shared diamond, multiple outputs, and a nested output function capturing earlier values. Candidate failure followed by success works, failures restore caller assignments, missing instances remain explicit obligations, and resource limits/cycle detection are exercised. No whole-output normalization is repeated at every recursive return.

## Phase 6: Differentiation frames, proved seed rules, and forward AD

### Work

1. Implement independent formal frames, explicit evaluation environments, and AD dependency analysis through ANF definitions, separate from lexical support.
2. Record ordered product-domain layouts and exact scalar/tangent/point/torsor structures. Domain restriction is driven by dependency masks and certified projections.
3. Establish/prove the mathematical rule subset needed for identity, constants, products, arithmetic, composition, and the general let case in NumLean. Audit transitive proof dependencies of each registered rule.
4. Adapt those properties/rules to the generic engine. For `let y := g x; h y x`, differentiate the continuation in fresh independent `(y,x)` formals and evaluate the result at the actual values.

### Exit criterion

Full forward-AD certificates use proved rules and have the exact requested property type. Cases include indirect let dependencies, `let y := x*x; y*x`, fixed parameters, repeated subexpressions, sparse product inputs, heterogeneous types/universes, and exact instances. The engine does not call a retired tactic as its implementation. Kernel checking and proof-closure cost are included in the measurements.

## Phase 7: Reverse AD and hierarchical pullback lets

### Work

Prove the required reverse/adjoint rule subset and register it through the same generic interface. Build primal computations and nested pullback scopes incrementally. Handle general lets, captured primal values, cotangent accumulation for shared subexpressions, and update-style relations where useful.

Keep callback/cotangent binders distinct from the original differentiation frame. Split known products and reduce projections without duplicating an unknown pair-producing computation. Propositional algebraic simplification carries explicit equality evidence; definitional rearrangements do not need per-node transport wrappers.

### Exit criterion

Kernel-checked reverse examples cover composition, `let y := g x; h y x`, nested/shared primals, and a pullback whose body depends on its cotangent input. Generated lets remain under their legal binders; both direct and indirect contributions accumulate correctly. Output code retains computational sharing and full proof dependencies contain no placeholders.

## Phase 8: Higher-order premises, local hypotheses, and public interfaces

### Work

Add Pi/forall-recursive premises, indexed parameters, scope-filtered local and quantified local synthesis hypotheses, typeclass retries, user dischargers, and supported automatic-parameter premises. Support generic non-AD relations and relations with no distinguished function input.

Expose a documented generic synthesis tactic and useful NumLean AD wrappers. Choose and document the naming once; reproducing all former experimental interfaces is unnecessary. Provide conv/simproc hooks where they serve actual use cases. Maintain an explicit supported-schema/rule-shape matrix, including dependent-output restrictions.

### Exit criterion

Tests demonstrate that indexed parameters are not automatically differentiated, branch/sibling hypotheses and instances cannot leak, failure caches do not survive changed assumptions incorrectly, and quantified recursive premises close correctly. Public interfaces return complete certificates and precise unsupported diagnostics. Examples exercise the generic property-separated index, not only one hard-coded derivative relation.

## Phase 9: End-to-end scaling and a small NumLean workload

### Work

Measure chains, diamonds, nested lets/pullbacks, wide/sparse products, and large rule registries. Count matching attempts, unique shared nodes, declarations, template/environment visits, dependency operations, abstraction/instantiation visits, proof DAG size, closure, instance/discharger cost, kernel-check cost, and total tactic latency separately from imports.

Optimize the measured dominant costs. In particular, compile common higher-order captures if the generic matching boundary dominates, and reconsider theorem interfaces if repeated function-valued proof arguments dominate closure. Reuse a small NumLean primal example; GradBench primals in NumLean are a later source of realistic fixtures, not a requirement to implement the entire benchmark suite here.

### Exit criterion

Publish reproducible scaling results and active capability/proof-status documentation. The same semantic fixtures check both data and complete certificates. Improvements are visible end to end rather than hiding expensive proof work at finalization. The default build/test targets cover the supported active surface, and the README points to one maintained synthesis implementation.
