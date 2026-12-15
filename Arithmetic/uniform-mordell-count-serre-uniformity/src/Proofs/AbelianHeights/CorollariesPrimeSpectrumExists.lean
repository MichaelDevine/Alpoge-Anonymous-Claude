module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumFinrank

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField

theorem prime_spectrum_val_exists_lem_2 : IsAbelianHeightsEqPred1196 := by
  intro h_sum_hyp_356 h_step_hyp_55074 F _ _ W p K hΔ hp h_le_hyp_11598 hK h_mem_hyp_3948
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (jInv W)
  · exact h_sum_hyp_356 F W p K hΔ hp h_le_hyp_11598 hK h h_mem_hyp_3948
  · push Not at h
    exact h_step_hyp_55074 F W p K hΔ hp h_le_hyp_11598 hK h h_mem_hyp_3948

end Corollaries
