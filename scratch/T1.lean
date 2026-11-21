import NumLeanADKernel.Rev.PatternCommand
import NumLeanADKernel.Rev.Example

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel

namespace NumLeanADKernel.Scratch

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] {n : Nat}

def quadFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  return v[1] * v[1] + v[0] * v[2]

def quadK : PatternKernel := .ofReal [.int] []
  [AccessPattern.shiftN (d := 1) (fun _ {_} => .param .here) (fun _ {_} => .param .here) 3
    (fun q _ {_} => .litInt ((q.val : Int) - 1))] quadFn.body

def quad1 (x : R^[n]) : R^[n] := quadK.run ((n : Int), ()) () (↑x, ()) (Fin n) (Fin n)

#eval quad1 (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4])

kernel_fwd quad1 in x

#print quad1.fwdDeriv
#check quad1.arg_x.HasFwdFDeriv_rule
#eval quad1.fwdDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4]) (⊞ i => (1 : Float) : Float64^[4])
end NumLeanADKernel.Scratch
