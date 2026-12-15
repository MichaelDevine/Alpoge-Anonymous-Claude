module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

theorem core_arithmetic_prop_lem_1046 (h_step_hyp_60956 : IsAbelianHeightsEqPred1108) (h_step_hyp_21286 : AbelianHeightsNs568)
    (h_step_hyp_15110 : IsDerivExistsPred20) (hAdd : AbelianHeightsNs404) (h_step_hyp_16858 : ArtinGaloisNs2672)
    (h_step_hyp_30620 : AbelianHeightsNs452) (h_step_hyp_12804 : IsAbelianHeightsEqPred950) (h_step_hyp_9902 : ArtinGaloisNs1904)
    (h_step_hyp_56666 : IsAbelianHeightsEqPred172) : IsAbelianHeightsEqPred936 := by
  intro hU h_subset_hyp_140 h_step_hyp_44922 hSA
  exact h_step_hyp_56666 hU h_step_hyp_21286 h_step_hyp_15110 (h_step_hyp_12804 hSA) h_step_hyp_9902
    (h_step_hyp_30620 (h_step_hyp_60956 h_subset_hyp_140) (h_step_hyp_16858 hU h_subset_hyp_140 h_step_hyp_44922) hAdd)

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
