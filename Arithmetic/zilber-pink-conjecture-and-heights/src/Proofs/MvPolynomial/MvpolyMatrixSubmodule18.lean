import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def submoduleDef_53 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (𝔥 𝔫 : Lie g) τ N, aux_sym_5787 𝔥 τ → aux_sym_5787 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, AuxNs313 (𝔫 : Set (AuxNs196 g ℚ)) N'

end aux_sym_9078
