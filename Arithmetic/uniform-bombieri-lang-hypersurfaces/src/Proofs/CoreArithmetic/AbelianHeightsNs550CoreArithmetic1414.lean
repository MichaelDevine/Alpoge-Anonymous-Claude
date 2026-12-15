module
public import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeights798

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550

theorem core_arithmetic_prop_lem_1414 (h₁ : WittSubspaceNs690) (h₂ : MvpolyPolyLogHeightStruct34)
    (h₃ : WittSubspaceNs216) (h₄ : AbelianHeightsNs188) (h₅ : IsAbelianHeightsEqPred312)
    (h₆ : AbelianHeightsNs576) (h₇ : WittSubspaceNs550) (h₈ : AbelianHeightsNs142)
    (h₉ : IsAbelianHeightsEqPred576) (h₁₀ : IsAbelianHeightsEqPred534) : IsAbelianHeightsEqPred356 := by
  intro h_subset_hyp_140 hSP h_eq_hyp_6388 h_step_hyp_51326 h_step_hyp_39702
  have hW := h₅ h_subset_hyp_140
  exact h₁₀ h₁ h₂ h₃ (h₇ (h₆ hW) (h₄ h_step_hyp_51326) h_step_hyp_39702) (h₉ hSP h_eq_hyp_6388 h_step_hyp_39702 hW (h₈ h_subset_hyp_140))

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550
