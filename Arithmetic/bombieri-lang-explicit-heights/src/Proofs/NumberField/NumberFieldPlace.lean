module
public import Proofs.NumberField.NumberFieldPlacePoly12
public import Proofs.NumberField.NumberFieldPlaceFinrankEq15

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620.Frame.AuxNs1028

open NumberField

theorem aux_lem_31663 : numberFieldPlaceFinrankDef_79 := fun F L _ _ _ _ _ _ _ x hx => by
  simpa only [FinitePlace.coe_apply] using
    aux_sym_5167.AuxNs1607.AuxNs4366.place_finrank_lem_10 (K := F) (L := L) x hx

end aux_sym_5167.AuxNs4620.Frame.AuxNs1028
