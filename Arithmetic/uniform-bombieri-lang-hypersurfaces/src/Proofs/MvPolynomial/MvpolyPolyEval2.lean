import Proofs.MvPolynomial.MvpolyPolyFinset17
set_option autoImplicit false
namespace AuxNs5292

def mvpolyPolyEvalDef_9 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)), (∀ i, 2 ≤ (f i).natDegree) →
  (∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (f i).natDegree ^ a = (f j).natDegree ^ b) →
  auxDef_11902 {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n i] (x i)) A = 0}

def auxDef_2976 : Prop := mvpolyPolyEvalDef_9 (AlgebraicClosure ℚ)

end AuxNs5292
