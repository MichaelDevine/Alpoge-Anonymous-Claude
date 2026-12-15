module
public import Proofs.AbelianHeights.CorollariesConvexMeasure76
public import Proofs.MatrixLinear.CorollariesMatrixLinearLt
public import Proofs.AbelianHeights.CorollariesAbelianHeights346

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_25114 {L₁ L₂ : PeriodPair} {ω : ℂ}
    (hω : ∀ γ ∈ convexMeasureDef_76 L₁ L₁, ∃ a b : ℤ, γ = a + b * ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ convexMeasureDef_76 L₁ L₂) (h_ne_zero_hyp_1132 : β₀ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ β ∈ convexMeasureDef_76 L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀ := by
  obtain ⟨L', hL', -⟩ := deriv_iff_lem_18 L₂ h_ne_zero_hyp_1132
  obtain ⟨N, hN, h_ne_zero_hyp_354⟩ := matrix_linear_lt_lem_300 (L := L₁) (L' := L') fun z hz ↦
    (hL' z).mpr (hβ₀ z hz)
  refine ⟨N, hN, fun β hβ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hω (N * β / β₀) fun z hz ↦ by
    have hmem : β * z / β₀ ∈ L'.lattice := (hL' _).mpr (by
      rw [mul_div_cancel₀ _ h_ne_zero_hyp_1132]; exact hβ z hz)
    have := h_ne_zero_hyp_354 _ hmem
    rwa [show (N : ℂ) * β / β₀ * z = N * (β * z / β₀) by ring]
  refine ⟨a, b, ?_⟩
  rw [← hab]
  field_simp

end Corollaries
