import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Measure.MeasureNumberFieldPlaceLe6
import Proofs.NumberField.NumberFieldPlaceSubmoduleNeZero
import Proofs.NumberField.NumberFieldPlaceFinrankLe94
import Proofs.NumberField.NumberFieldPlaceComplexEq

namespace AuxNs288

theorem aux_lem_5202 : CompletedCharacterGrowth := by
  intro K _ _ c ξ hξ h_step_23702
  obtain ⟨h_step_30717, h_step_17685, h_step_53459, -, -, ⟨C, hC⟩, -⟩ := aux_sym_9369.complex_deriv_lem_98 c
  have h : ξ = h_step_30717 := aux_sym_9369.eq_of_complex_deriv_lem_6 hξ h_step_17685 fun s hs ↦ by rw [h_step_23702 s hs, h_step_53459 s hs]
  exact ⟨C, fun s ↦ h ▸ hC s⟩

end AuxNs288
