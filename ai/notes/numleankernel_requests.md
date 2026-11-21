# Requests to NumLeanKernel from the AD of work-group programs

Written 2026-11-22 from the NumLeanAD worktree `NumLeanAD-exp-kernel` (branch `exp/kernel-ad`, library
`NumLeanADKernel/`, file map in that worktree's `AGENTS.md`). It was written against NumLeanKernel local `main`
at `350de66`; the AD branch pins the pushed `main` at `41c60cb`.

Forward mode of a `WKernel` exists and is proved: `WKernel.fwd k (params := …) (bufs := …)` is a `WKernel` whose
outputs are the outputs of `k` **each followed by its tangent** (`[z]` becomes `[z, dz]`), and under a generated
proposition its tangent output is the derivative, in every model `R` with the lawful classes. What is missing is
on the launch side, in NumLeanKernel. One request is blocking (R1); the others are small.

## R1 (blocking). A launch that returns every output

**Done** in NumLeanKernel `e1a7af5` (`WKernel.runAll`, `IndependentAll`, `Outs`); the AD branch pins it and
forward mode of a launch is one `runAll` (`Fwd/Launch.lean`). The text below is the request as it was made.

**The problem.** A forward pass is one launch of `k.fwd` that produces two tensors, `z` and `dz`. Today a launch
returns one tensor, the output number `0`:

```lean
-- NumLeanKernel/Launch/WorkGroup/Tensor.lean
def WKernel.Independent k params bufs gdims (m : Nat) : Prop :=
  (∀ g, g < axesSize gdims → k.body.RaceFree …) ∧ Stores.Independent m (k.outStores params bufs gdims 0)
def WKernel.evalTensor k params ins gdims {m} (init : Tensor R (Fin m)) : Tensor R (Fin m)   -- outStores … 0
class WKernelOps … where run … (init : Tensor R (Fin m)) (h : k.Independent …) : Tensor R (Fin m)
```

and the device body hands the kernel one output buffer (`NumLeanKernelOpenCL/Internal/WorkGroup.lean`,
`WKernel.launchImpl`: `CLBuffer.launchRaw src … #[init.toObj] #[eb] …`, result `res[0]!`). The workaround on the
AD side is a second program with only the tangent output and a second launch, which computes everything twice.
That is not acceptable for forward mode.

**What already handles several outputs** (so the change is at the launch API and the launch bodies only):

* the IR: `Sig.outs : List Ty`, `Stmt.store (b : Var S.outs τ)`;
* the semantics: `WKernel.stores`, and `WKernel.outStores k params bufs gdims j` for any `j`;
* the OpenCL printer: `WKernel.toOpenCL` declares one `__global T* w{nl + j}` and one `I wn{nl + j}` per output
  (`Launch/WorkGroup/Device.lean`);
* the integer analysis: `WKernel.intWidth` takes `osizes : List Nat`, `WNums.osizes`.

**What is needed.** Names are suggestions; the properties are what the AD proofs use.

1. *Reference semantics for every output.* For each output `j` of reals, the tensor after the stores of the
   launch to that output, from its own initial contents:
   `Stores.run m_j (k.outStores params bufs gdims j) (contents of init_j)`. Outputs may have different sizes
   `m_j`. A tuple of tensors indexed like `k.sig.outs` (as `Ins R k.sig.bufs` is for the inputs) would fit the
   rest of the library; the AD side only needs **the entry lemma per output**:
   `(result j)[i] = Stores.run m_j (k.outStores params (Ins.views _ ins) gdims j) (fun i' => init_j[i'] or 0) i`.
   (`NumLeanADKernel/Fwd/Tensor.lean` has this for one output at a time as `WKernel.evalTensorAt`, with
   `evalTensorAt_zero : evalTensorAt … 0 init = evalTensor … init`; it can move.)
2. *Independence for every output*: the race-freedom of the shared arrays as today, and
   `Stores.Independent m_j (k.outStores params bufs gdims j)` **for every output `j`**, as a conjunction over
   `j` (so that it can be proved, and transferred, one output at a time). The single-output `Independent` is the
   case of one output.
3. *The class*: a method of `WKernelOps` (for instance `runAll`) with the law that every instance computes the
   reference of item 1; the default instance is the interpreter. `run` stays, as the first output of `runAll`,
   or is defined from it: either is fine for AD, as long as `run k … = (runAll k …).1` is a theorem.
4. *OpenCL*: `launchImpl` passes one buffer per output and returns all of them; `runW32Impl`/`runW64Impl`
   follow. Each output buffer is the buffer of its `init`, as now (in place when not shared).
5. *C on the CPU* (`kernel_extern`, branch `cpu-c`): the same.

Only outputs of `real` are needed for now. Outputs of small arrays (`Ty.arr s`) would need `Write.realAt`
generalised; not requested.

**What must not change underneath, or must be announced.** The AD proofs are inductions over the IR and its
semantics; these are their contract:

* `WKernel.stores`, `WKernel.evalGroup`, `WKernel.outStores`, `Write.realAt`, `Write.toOuts`,
  `Write.applyShared`, `Write.valueAt`, `Stores.run`, `Stores.Independent`, `WStmt.eval`, `WStmt.RaceFree`,
  `Stmt.eval`, `Stmt.writes`, `Expr.eval` and the lemmas `out_eval_step`, `pv_eval_step`, `get_sh_step`,
  `size_sh_eval`, `foldl_applyShared`, `get_freeze`, `eval_letMut`, `forLoop_succ`, `forLoop_map`,
  `writes_loop_fst` (statements, not proofs);
* **a new constructor of `Expr`, `Stmt`, `WStmt` or `Ty` breaks about ten inductions** in `NumLeanADKernel/Fwd/`
  (each lists all cases). That is expected; please say so in the commit message so that the AD branch is bumped
  on purpose.

## R2. `kernel_extern` on a program that is computed

The derivative program is a closed term that is not a literal: `(axpy 64).fwd [true] [true, true] fwd_rules%`,
whose value is found by evaluating `WKernel.fwd` (structural recursions over the program, and the analysis
`WKernel.activity`, a bounded iteration over lists of numbers). `@[kernel_extern]` must be able to evaluate such
a term to a program (it will not be syntactically a `workgroup%` term), and to take a launch with several
outputs (R1). If it needs the program by name, a `def foo.fwdKernel : WKernel := …` will be generated on the AD
side.

## R3. The token `out`

`out` is a reserved word after `import NumLeanKernel` (it is printed as `«out»`). It cannot be used as a field
name in structure-instance notation, which is how `WState.out` would be written: `{ sh := …, pv := …, out := … }`
is a parse error, and so is a binder or an output of `workgroup%` called `out` in user code. If the notation can
do with a non-reserved keyword (`&"out"`), please make it so.

## R4. Lemmas proved on the AD side that belong in NumLeanKernel

All about the IR and its semantics, none about derivatives; stated over `[ROps R]` or without it. They can move
as they are (files given relative to `NumLeanADKernel/Fwd/`).

* Variables and environments (`StmtCorrect.lean`, `Shared.lean`): `Var.eq_of_idx` (the same index is the same
  variable), `Env.get_set_self`, `Env.get_set_ne`, `Var.inl`, `Var.inr` (`Map.lean`), `Var.split_inl_eq`,
  `Var.split_inr_eq`, `Var.split_spec`, `Var.castTo?_self`, `Var.castTo?_ne`, `Bufs.get_append_inl`,
  `Bufs.get_append_inr`, `Bufs.sizeAt_idx` (`Independent.lean`).
* Stores (`Shared.lean`, `WStmtCorrect.lean`, `KernelCorrect.lean`, `Independent.lean`, `Tensor.lean`):
  `Write.at?_eq`, `Write.valueAt_cons`, `Write.toOuts_cons_inl`, `Write.toOuts_cons_inr`,
  `Write.Lemmas.sharedKeysAll_cons_inl/_inr`, `Write.Lemmas.sharedKeys_flatMap`, `Write.realAt_real`,
  `Write.realAt_of_ne`, `Stores.run_cons`, `Stores.run_congr`, `Stores.Lemmas.independent_of_map_fst`.
* The extents of shared arrays (`WStmtCorrect.lean`): `Bufs.dims_set_write`, `Bufs.dims_applyShared`,
  `Bufs.dims_freeze`, `WStmt.Lemmas.dims_sh_step` (the counterparts of `size_…`, which exist).
* Small arrays (`Tangent.lean`, `ExprCorrect.lean`): `getFlat` of `0` and of `SmallTensor.const`.
* `WKernel.selectOut` (`SelectOut.lean`: the program with one of its outputs, with its stores, race-freedom and
  independence) is general too, but it exists only because of R1 and can be dropped with it.

## R5. For information, nothing to do

* **Primitives.** The derivative of a primitive is given on the AD side by a rule found by the primitive's
  `FnSpec.name` (`@[kernel_fwd_rule]`), with the proposition "this primitive's `spec` is that function" as a
  side condition proved by `rfl`. So nothing is needed in `Prim`/`FnSpec`; names should stay meaningful (two
  different primitives with the name `"fma"` would both be offered the rule of `fma`, and the wrong one would
  fail its side condition, not be differentiated wrongly).
* **`==` on reals.** `BEq` on a scalar has no law, so `Cmp.eq`/`Cmp.ne` of differentiated reals is rejected by
  the proposition of forward mode. Agreed with the owner that this is right.
* **Independence of the derivative program** is proved on the AD side from the independence of the program, in
  every model (floats included), for every input, without smoothness (`Fwd/Shape.lean`, `Fwd/Independent.lean`:
  `WKernel.Lemmas.fwd_raceFree`, `fwd_outStores_independent` for the output and its tangent output). Nothing
  needed, except that the multi-output `Independent` of R1 is a conjunction over the outputs, so that these two
  facts assemble into it.
* **Per-element `Kernel`** is not differentiated; only `WKernel`.
