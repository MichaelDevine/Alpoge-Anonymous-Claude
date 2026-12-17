module
public import Proofs.WittVector.WittNumberFieldMvpoly11

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_12304 (P : Cone → ℕ → ℕ → ℕ → Prop)
    (hcone : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.AuxNs431 g M ∧ P 𝒞 g (g * auxDef_4242 g - 2) b)
    (h_step_6366 : ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → P 𝒞 g e b → 𝒞.auxDef_208 g e b) : auxDef_7227 := by
  intro g hg
  obtain ⟨M₀, h_step_7816, h⟩ := hcone g hg
  refine ⟨M₀, h_step_7816, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, b, hθ, hP⟩ := h M hM hdvd
  exact ⟨𝒞, b, hθ, h_step_6366 𝒞 g _ b (by omega) hP⟩

end aux_sym_5167.aux_sym_6953
