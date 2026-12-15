import Proofs.PolynomialRings.ArtinGaloisNs2408Cone2
set_option autoImplicit false
namespace ArtinGaloisNs2408

def MvpolyPolyNatDegStruct6 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)), (∀ i, 2 ≤ (f i).natDegree) →
  (∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (f i).natDegree ^ a = (f j).natDegree ^ b) →
  IsTensorLiouvilleEqPred68 {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n i] (x i)) A = 0}

def IsPolynomialRingsEqPred282 : Prop := MvpolyPolyNatDegStruct6 (AlgebraicClosure ℚ)

end ArtinGaloisNs2408
