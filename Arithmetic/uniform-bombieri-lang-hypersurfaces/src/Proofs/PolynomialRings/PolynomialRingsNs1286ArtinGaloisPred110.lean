import Proofs.ArtinGalois.PolynomialRingsNsArtinGaloisStruct462
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1286

def IsArtinGaloisPropPred110 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)),
  PolynomialRingsNs.IsAbsExistsPred122 {n | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n] (x i)) A = 0}

def MatrixLinearNs30 : Prop := ∀ (k : Type) [Field k] [CharZero k], IsArtinGaloisPropPred110 k

end PolynomialRingsNs1286
