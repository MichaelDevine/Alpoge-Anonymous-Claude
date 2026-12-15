module
public import Proofs.AbelianHeights.CorollariesHelpersAbelianHeightsEqPart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart23
public import Proofs.AbelianHeights.CorollariesAbelianHeights308

@[expose] public section

namespace Corollaries

open Module

theorem core_arithmetic_prop_lem_2538 (h_step_hyp_12104 : IsMatrixDetEqPred2) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) :
    IsAbelianHeightsEqPred284 := by
  intro hU hF hS F _ _ W₁ W₂ p hΔ₁ h_ne_zero_hyp_408 hp h_eq_hyp_6426 hcong h_step_hyp_61474 h_eq_hyp_6070
  simp only [IsAbelianHeightsEqZeroPred6, not_forall] at h_step_hyp_61474
  obtain ⟨σ, L₁, L₂, hL₁, hL₂, α, hα, hα0⟩ := h_step_hyp_61474
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have prop_fld_1748 : 5 ≤ p := by omega
  by_cases abs_eq_lem_1044 : IsAbelianHeightsExistsPred54 W₁ σ
  · exact abelian_heights_prop_of_prime_lem_12 hU hF W₁ W₂ hΔ₁ h_ne_zero_hyp_408 hp prop_fld_1748 hcong σ hL₁ hL₂ hα hα0 abs_eq_lem_1044
      (h_eq_hyp_6070 (abelian_heights_prop_lem_308 hU hF W₁ hΔ₁ σ abs_eq_lem_1044))
  · exact abelian_heights_prop_of_finrank_prime_lem hU hF hS h_step_hyp_12104 matrix_eq_zero_lem_168 W₁ W₂ hΔ₁ h_ne_zero_hyp_408 hp h_eq_hyp_6426 hcong σ hL₁ hL₂ hα hα0 abs_eq_lem_1044

end Corollaries
