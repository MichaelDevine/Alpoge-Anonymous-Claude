import Proofs.PolynomialRings.ArtinGaloisNs2408Cone2
import Proofs.ArtinGalois.PolynomialRingsNsArtinGaloisStruct462
set_option autoImplicit false

namespace TensorLiouvilleNs102
open PolynomialRingsNs

def CoreArithmeticNs12 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (f : ∀ i, PolynomialRingsNs582 1 (d i))
  (x : ι → Fin 2 → ArtinGaloisStruct462) (W : Set (MvPolynomial (ι × Fin 2) ArtinGaloisStruct462)), (∀ i, 2 ≤ d i) → (∀ i, x i ≠ 0) →
  (∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m) →
  ArtinGaloisNs2408.IsTensorLiouvilleEqPred68 {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun p => (f p.1).zmodZmodDef_10 (x p.1) (n p.1) p.2) A = 0}

end TensorLiouvilleNs102
