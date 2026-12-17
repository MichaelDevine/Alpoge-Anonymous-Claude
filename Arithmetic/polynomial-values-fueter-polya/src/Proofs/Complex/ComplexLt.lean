module
public import Proofs.Weierstrass.WeierstrassMatrixZmod3
public import Proofs.Complex.LinIndepComplexLt
public import Proofs.Weierstrass.WeierstrassLinIndepComplex

@[expose] public section

namespace AuxNs3019

theorem complex_lt_lem_32 {L₁ L₂ : PeriodPair} {ω : ℂ}
    (hω : ∀ γ ∈ aux_decl_480 L₁ L₁, ∃ a b : ℤ, γ = a + b * ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ aux_decl_480 L₁ L₂) (h_step_31154 : β₀ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ β ∈ aux_decl_480 L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀ := by
  obtain ⟨L', hL', -⟩ := weierstrass_iff_of_complex_lem_2 L₂ h_step_31154
  obtain ⟨N, hN, h_step_10567⟩ := complex_lt_lem_19 (L := L₁) (L' := L') fun z hz ↦
    (hL' z).mpr (hβ₀ z hz)
  refine ⟨N, hN, fun β hβ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hω (N * β / β₀) fun z hz ↦ by
    have hmem : β * z / β₀ ∈ L'.lattice := (hL' _).mpr (by
      rw [mul_div_cancel₀ _ h_step_31154]; exact hβ z hz)
    have := h_step_10567 _ hmem
    rwa [show (N : ℂ) * β / β₀ * z = N * (β * z / β₀) by ring]
  refine ⟨a, b, ?_⟩
  rw [← hab]
  field_simp

end AuxNs3019
