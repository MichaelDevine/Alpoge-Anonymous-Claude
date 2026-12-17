module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly106

@[expose] public section

namespace AuxNs3019

open Polynomial

theorem aux_lem_1452 : polyDef_52 := fun J =>
  ⟨separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => Nat.cast_injective h, by
    rw [polyFinsetProdDef_9, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]⟩

end AuxNs3019
