module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly106

@[expose] public section

namespace AuxNs3019

theorem aux_lem_2153 : numberFieldDef_232 := fun _ _ _ x =>
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end AuxNs3019
