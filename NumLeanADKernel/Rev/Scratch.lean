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


kernel_rev quad1 in x
  (computes := fun _ _ => AccessPattern.Lemmas.shift1D_computes _ _ 3 _ n n (fun k => (k : Int) - 1) _
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

#print quad1.revDeriv
#check quad1.arg_x.HasRevFDeriv_uncurried
#check quad1.arg_x.HasRevFDerivUpdate_inPlace
#check quad1.arg_x.HasRevFDeriv_rule
#eval
  let r := quad1.revDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4])
  (r.1, r.2 (⊞ _ => (1 : Float)))

/-- A row of the product: the three values of the row and the three entries of the vector at its columns. -/
def ellFn : ElemKernel .real := kernel% (xv : real[3]) (av : real[3]) (m n : int) [col : int, ptr : int, items : int] =>
  return av[0] * xv[0] + av[1] * xv[1] + av[2] * xv[2]

def ellK : PatternKernel := .ofReal [.int, .int] [.int, .int, .int]
  [AccessPattern.table 3 (fun {_} => .param .here) (fun {_} => .param (.there .here)) .here
    (.there .here) (.there (.there .here)), AccessPattern.block _ 3] ellFn.body

def ellMul (t : Table) (colB ptrB itemsB : AnyBuf R .int) (x : R^[t.n]) (val : R^[t.m * 3]) : R^[t.m] :=
  ellK.run ((t.m : Int), (t.n : Int), ()) (colB, ptrB, itemsB, ()) (↑x, ↑val, ()) (Fin t.m) (Fin t.m)

kernel_rev ellMul in x val
  (computes := fun _ _ => AccessPattern.Lemmas.table_computes_of_slots t ht 3 hs hc hp hi _ _ _ _ _ _
    (fun _ => rfl) (fun _ => rfl) rfl rfl rfl, fun _ _ => AccessPattern.Lemmas.block_computes t.m 3 _)
  (assuming := (ht : t.check = true) (hs : t.s = 3) (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB)
    (hi : t.itemsBuf? = some itemsB))

#print ellMul.revDeriv
#check ellMul.arg_xval.HasRevFDeriv_uncurried
#check ellMul.arg_xval.HasRevFDerivUpdate_inPlace
#check ellMul.arg_xval.HasRevFDeriv_rule

end NumLeanADKernel.Scratch
