import NumLeanADKernelDevice.Backend
import NumLeanADKernelDevice.Launch
import NumLeanADKernelDevice.Pattern
import NumLeanADKernelDevice.Mesh
import NumLeanADKernelDevice.Diffusion

/-!
# The derivative launches of `NumLeanADKernel` on an OpenCL device

Not a default target: it imports NumLeanOpenCL and runs its checks on an OpenCL device with `cl_khr_fp64` at build
time (`lake build NumLeanADKernelDevice`; `NUMLEAN_OPENCL_DEVICE` chooses the device). Each check is a
`#guard_msgs` of the device against the host (NumLean's interpreter of the kernel language).

* `Backend.lean` — the model bundle `RealModelOps` of `CL Float64` and `CL Float32`, the class `Backend` that
  moves the test data, the comparisons and the launch counter;
* `Launch.lean` — the launches of `Fwd/`: `axpyR.fwd`, the lanes of the dot product, the tiled matrix product,
  `rsqrtD.revDeriv`;
* `Pattern.lean` — the stencils of `Rev/PatternExample.lean` forward and reverse, on host `Float64`, host
  `Float32`, `CL Float64`, `CL Float32`: device = host bit for bit, `Float32` against `Float64` within `2e-6`, the
  dot-product test on the device;
* `Mesh.lean` — the same for the kernels through tables: the P1 mesh energy, the ELL product in the vector and the
  values;
* `Diffusion.lean` — the step of nonlinear diffusion with a parameter (`autodiff` over the broadcast), two steps
  through the engine, the three adjoints against each other, and the launches of one pullback.

The timings of the forward run and of the pullbacks against the host: `lake exe kernelDeviceBench`
(`Benchmarks/KernelDeviceBench.lean`).
-/
