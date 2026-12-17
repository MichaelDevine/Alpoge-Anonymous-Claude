import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Measure.MeasureNumberFieldPlaceLe6
import Proofs.NumberField.NumberFieldPlaceSubmoduleNeZero
import Proofs.NumberField.NumberFieldPlaceFinrankLe94
import Proofs.NumberField.NumberFieldPlaceFinrank75

namespace AuxNs288

theorem aux_lem_31251 : numberFieldComplexDerivDef_4 := by
  intro K _ _ c
  obtain ⟨ξ, hξ, h_step_23702, hnp, -⟩ := aux_sym_9369.complex_deriv_lem_98 c
  exact ⟨⟨ξ, hξ, h_step_23702, hnp⟩, aux_sym_9369.complex_deriv_le_lem_14 c⟩

end AuxNs288
