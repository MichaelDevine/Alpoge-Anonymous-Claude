import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix14
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MvpolyPolyNs49

def auxDef_9227 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)),
  AuxNs.finsetDef_150 {n | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n] (x i)) A = 0}

def AuxStruct11 : Prop := ∀ (k : Type) [Field k] [CharZero k], auxDef_9227 k

end MvpolyPolyNs49
