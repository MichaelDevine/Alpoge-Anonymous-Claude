import Proofs.Convex.ConvexMvpolyMatrix3

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_sym_9774 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ aux_sym_5808 g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖aux_sym_9136 M τ‖ ^ 4 ^ g ≤ ‖aux_sym_4076 M T τ‖ → ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ) ∧
    sumDef_219 (aux_sym_47 γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |aux_sym_822 (aux_sym_47 γ.1 τ) i j| ≤ C * (1 + Y)
def complexDistNormDef : Prop := ∀ g (τ : ℂ → aux_sym_3628 g), aux_sym_8435 (aux_sym_6188 τ) → (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_5808 g) →
  ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → ((3 : ℝ) • aux_sym_9137 (τ 0) - aux_sym_9137 (τ t)).PosSemidef ∧ ((3 : ℝ) • aux_sym_9137 (τ t) - aux_sym_9137 (τ 0)).PosSemidef
def auxDef_9569 : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔥 𝔫 : Lie g) τ N, aux_sym_5787 𝔥 τ → aux_sym_5787 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, AuxNs313 (𝔫 : Set (AuxNs196 g ℚ)) N'

end aux_sym_9078
