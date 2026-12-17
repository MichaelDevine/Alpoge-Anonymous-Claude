module
public import Proofs.NumberField.NumberFieldFinrankRingHomNeZero2
public import Proofs.NumberField.NumberFieldComputableCoeff

public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

theorem aux_lem_668 (h_step_26297 : computableDef_29) (h_step_35789 : computableListDef_3) :
    computableListDef_7 := by
  intro hA C h_step_10688 hC
  obtain ⟨_, N', _, hN', _, hfin⟩ := h_step_26297 hA C h_step_10688 hC
  exact h_step_35789 N' hN' hfin

end aux_sym_5167.AuxNs191.AuxNs380
