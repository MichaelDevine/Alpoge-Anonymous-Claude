module
public import Proofs.NumberField.NumberFieldDerivationMatrix
public import Proofs.NumberField.NumberFieldPlaceNormLe2
public import Proofs.NumberField.NumberFieldPlaceIdealLe2
public import Proofs.NumberField.NumberFieldPlaceFinrankLt
public import Proofs.NumberField.NumberFieldPlaceNormEq2

@[expose] public section

namespace aux_sym_5167.AuxNs416

theorem aux_lem_18416 : AuxNs1230 := by
  intro F _ _
  exact ⟨fun w x y => ⟨AuxNs1230.aux_lem_467 w x y, AuxNs1230.norm_eq_lem_10 w x, AuxNs1230.norm_le_lem_4 w x,
      AuxNs1230.norm_iff_lem w x, AuxNs1230.norm_le_lem_8 w x y⟩,
    fun w N N' => ⟨AuxNs1230.aux_le_lem_7521 w N, AuxNs1230.aux_lem_30146 w N N', AuxNs1230.aux_le_lem_7951 w,
      AuxNs1230.log_le_lem_344 w N⟩,
    fun _ hx => ⟨AuxNs1230.norm_ne_lem hx, AuxNs1230.norm_log_eq_zero_lem hx⟩, AuxNs1230.finrank_log_eq_lem_7,
    fun _ _ _ hx => AuxNs1230.norm_log_eq_lem_12 hx⟩

end aux_sym_5167.AuxNs416
