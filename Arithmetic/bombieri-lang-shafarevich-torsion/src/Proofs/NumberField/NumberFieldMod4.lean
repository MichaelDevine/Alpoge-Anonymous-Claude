import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open NumberField aux_sym_5167.V.AuxNs1303

theorem aux_lem_18988 : numberFieldMatrixDef_4 := by
  intro F _ _ s ι N Λ Λ' x Z hΛ aux_sym_5944
  exact ⟨fun w a l => (aux_sym_5944.1 w a l).trans (Real.exp_le_exp.mpr hΛ), aux_sym_5944.2⟩

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
