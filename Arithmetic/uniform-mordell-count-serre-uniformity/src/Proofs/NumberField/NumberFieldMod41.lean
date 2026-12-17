module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField21

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField

theorem aux_lem_17393 : auxDef_14195 := by
  intro h_step_54536 h_step_48755 F _ _ W p K hΔ hp h_step_41701 hK h_step_50883
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (aux_sym_4971 W)
  · exact h_step_54536 F W p K hΔ hp h_step_41701 hK h h_step_50883
  · push Not at h
    exact h_step_48755 F W p K hΔ hp h_step_41701 hK h h_step_50883

end AuxNs3019
