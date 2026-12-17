import Proofs.General.AuxLemmas704
import Proofs.General.AuxDefs48
import Proofs.NumberField.NumberFieldDerivationMvpoly54
import Proofs.NumberField.NumberFieldNormLogEq
import Proofs.NumberField.NumberFieldMvpolyFinrank118
import Proofs.General.LogLe26
import Proofs.NumberField.NumberFieldLog10
import Proofs.NumberField.NumberFieldFinrankLog37

namespace aux_sym_5167.AuxNs2703
open aux_sym_5167.AuxNs416.AuxNs4368

theorem aux_sym_7389 : AuxNs5867 :=
  ⟨AuxNs5494.aux_sym_7389, aux_lem_31766, aux_lem_10408, aux_lem_29325, aux_lem_16492,
    aux_lem_11322, aux_lem_5367⟩

theorem aux_lem_18685 : auxDef_2893 := (aux_lem_13400 aux_sym_7389).1

theorem aux_lem_26185 : auxDef_7810 auxDef_14213 := (aux_lem_13400 aux_sym_7389).2

theorem aux_sym_5415 : sheafNumberFieldFinrankDef_6 ∧ sheafNumberFieldFinrankDef_4 := ⟨(aux_lem_8423 aux_sym_7389).1, (aux_lem_8423 aux_sym_7389).2.1⟩

end aux_sym_5167.AuxNs2703
