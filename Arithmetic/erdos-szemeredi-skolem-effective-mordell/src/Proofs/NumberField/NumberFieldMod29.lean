module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly3
public import Proofs.NumberField.NumberFieldPlacePoly34

@[expose] public section

namespace aux_sym_5167.AuxNs1607

open NumberField Module

theorem aux_sym_4360 : numberFieldDef_3 := by
  intro d J
  obtain ⟨k, hk⟩ := aux_sym_5167.V.aux_sym_388.aux_lem_20724 d J
  refine ⟨k, fun F _ _ hF => ?_⟩
  obtain ⟨hfin, hcard⟩ := hk F hF
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hcard

end aux_sym_5167.AuxNs1607
