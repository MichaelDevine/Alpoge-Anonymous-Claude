module
public import Proofs.WittSubspace.AbelianHeightsCone

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_1468 (P : Cone → ℕ → ℕ → ℕ → Prop)
    (hcone : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.CoreArithmeticNs218 g M ∧ P 𝒞 g (g * abelianHeightsDef_282 g - 2) b)
    (h_step_hyp_7254 : ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → P 𝒞 g e b → 𝒞.IsWeightedHomogPrimeTotDegExistsPred g e b) : IsWittSubspaceExistsPred146 := by
  intro g hg
  obtain ⟨M₀, h_step_hyp_8892, h⟩ := hcone g hg
  refine ⟨M₀, h_step_hyp_8892, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, b, hθ, hP⟩ := h M hM hdvd
  exact ⟨𝒞, b, hθ, h_step_hyp_7254 𝒞 g _ b (by omega) hP⟩

end Arithmetic2.AbelianHeights
