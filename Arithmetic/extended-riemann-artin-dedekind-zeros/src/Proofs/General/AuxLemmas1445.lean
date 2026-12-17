import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdealExists
import Proofs.NumberField.NumberFieldPlaceComplex8

namespace AuxNs288

theorem aux_lem_9351 : numberFieldComplexDerivDef_5 → numberFieldDef_175 := by
  intro h_step_37933 K _ _ c
  obtain ⟨M, _, _, h⟩ := AuxNs288.AuxNs3937.number_field_exists_lem_4 c
  exact AuxNs288.AuxNs3937.of_number_field_lem_55 h_step_37933 h

end AuxNs288
