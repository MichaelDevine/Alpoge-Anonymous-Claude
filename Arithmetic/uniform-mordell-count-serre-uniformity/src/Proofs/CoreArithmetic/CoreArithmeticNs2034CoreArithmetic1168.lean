module
public import Proofs.AbelianHeights.CoreArithmeticNs2034LinIndepMatrix

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034

theorem core_arithmetic_prop_lem_1168 (hS : AbelianHeightsNs574) (hT : IsAbelianHeightsEqPred12)
    (hI : IsAbelianHeightsEqPred1086) (hF : IsZmodEqPred24) (hB : CoreArithmeticNs2494) (hC : IsMatrixPrimeNcardExistsPred)
    (hBD : IsAbelianHeightsEqPred308) (hCD : IsAbelianHeightsEqPred486) (hBC : IsAbelianHeightsEqPred888) (h_step_hyp_31332 : IsAbelianHeightsEqPred694) :
    IsAbelianHeightsEqPred60 := by
  intro h_step_hyp_62882 h_finrank_le_hyp_28 p _ Λ A hp h_step_hyp_26672 h_step_hyp_47216 h_step_hyp_61588
  have h_step_hyp_51402 := hF (hI h_step_hyp_62882) (hT h_finrank_le_hyp_28 hS)
  rcases h_step_hyp_47216 with ⟨ν, hν, rfl⟩ | ⟨J, matrix_eq_zero_lem_168, rfl⟩
  · exact hBC h_step_hyp_51402 hB (hBD h_finrank_le_hyp_28 hS) p Λ ν hp h_step_hyp_26672 hν fun μ hμ h => h_step_hyp_61588 μ hμ h
  · exact h_step_hyp_31332 h_step_hyp_51402 hC (hCD h_finrank_le_hyp_28 hS) p Λ J hp h_step_hyp_26672 matrix_eq_zero_lem_168

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034
