import Proofs.ArtinGalois.DMatrixLinearEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs1976
open MvPolynomial IntermediateField Filter PolynomialRingsNs
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : ArtinGaloisNs1976 k) {Ω : Type} [Field Ω] [Algebra k Ω]

def matrix_linear_le_lem_12 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ℕ := sSup {N | ∃ (m : ℕ) (u : Fin m → Ω), mvpoly_poly_eq_lem_4 Ψ (Set.range y) = m ∧
  (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
    N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y)}
