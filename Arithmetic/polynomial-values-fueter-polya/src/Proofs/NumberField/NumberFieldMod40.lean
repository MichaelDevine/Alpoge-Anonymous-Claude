module
public import Proofs.NumberField.NumberFieldPlaceFinrank9

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain Real Module aux_sym_4157 Height

theorem aux_lem_6220 : ∀ (_ : numberFieldSumDef_10) (_ : numberFieldDef_121), numberFieldSumDef_13 := by
  intro h₁ h₂ F _ _ x
  have h := h₁ F x⁻¹
  simpa only [h₂ F, Int.cast_neg, neg_neg, logHeight₁_inv] using h

end aux_sym_5167.AuxNs1866
