import Proofs.Computability.Computable60
import Proofs.General.AuxLemmas800
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero13
import Proofs.NumberField.NumberFieldMvpolyFinrankLe27
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly85
import Proofs.NumberField.NumberFieldDerivationMvpoly41
import Proofs.NumberField.NumberFieldMvpolyCard7
import Proofs.NumberField.NumberFieldMvpolyFinrankLt2
import Proofs.NumberField.NumberFieldMvpolyFinrankEq14
import Proofs.NumberField.NumberFieldMvpolyFinrankLe35

namespace aux_sym_5167.AuxNs2305.AuxNs3294

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294

theorem aux_lem_10153 : mvpolyFinrankAlgHomDef (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal) :=
  aux_lem_18433 (aux_lem_33435 (aux_lem_21198 aux_lem_30973) aux_decl_599 aux_lem_10315) _ _ _ (aux_sym_9103 2 3)
    (aux_sym_9103 3 4) (aux_sym_6476 2) (aux_lem_918 _ _ (aux_sym_9103 2 3).1 (aux_sym_6476 2) (aux_lem_14081 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2)))
    (aux_lem_4454 _ _ (aux_sym_9103 1 2) (aux_sym_6476 1))

theorem cosetsUniform_four_jumps : CosetsUniformInternal (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal) (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal)) :=
  aux_lem_13443 _ aux_lem_10153

end aux_sym_5167.AuxNs2305.AuxNs3294

namespace AuxNs4536

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294 aux_sym_5167.AuxNs2305.AuxNs3294

theorem offCosets : OffCosetsWithInternal (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[5] vojtaConstInternal) (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[5] vojtaConstInternal)) :=
  aux_lem_28955 aux_lem_7870 (aux_lem_17972 aux_lem_6969 aux_lem_10235 aux_lem_27542) _ _ (aux_sym_9103 4 5)
    (aux_lem_13251 _ _ (aux_sym_9103 1 4) (aux_lem_23943 _ _ (aux_lem_22510 1))) aux_lem_10153

theorem additionLawsExist : AdditionLawsExistInternal :=
  aux_lem_5950 aux_lem_7870 aux_lem_7287 (aux_lem_17972 aux_lem_6969 aux_lem_10235 aux_lem_27542)

end AuxNs4536
