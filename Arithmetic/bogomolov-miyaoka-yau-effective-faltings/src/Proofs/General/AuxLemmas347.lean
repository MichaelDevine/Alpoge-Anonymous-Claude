import Proofs.WittVector.WittNumberFieldPlace8
import Proofs.General.AuxLemmas116
import Proofs.General.AuxLemmas638
import Proofs.General.AuxLemmas416
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe12
import Proofs.General.AuxLemmas63
import Proofs.General.AuxLemmas425
import Proofs.General.AuxLemmas337
import Proofs.General.AuxLemmas419
import Proofs.General.AuxLemmas503
import Proofs.General.AuxLemmas285
import Proofs.NumberField.NumberFieldMvpolyPolyNeZero3
import Proofs.NumberField.NumberFieldMvpolyRingHomEq5

namespace aux_sym_5167.V
open aux_sym_4157

theorem aux_lem_22363 : auxDef_13219 := AuxStruct12.aux_lem_24625 aux_sym_7546 aux_sym_10514.aux_lem_5447 aux_lem_2367

variable (aux_sym_1762 : auxDef_13418) (model : auxDef_4106)
include aux_sym_1762 model

theorem aux_lem_1721 : AuxNs207 Set.univ := aux_lem_8905 aux_sym_1762 aux_sym_280.aux_sym_811 model AuxNs6735.aux_lem_25096 aux_lem_22363

theorem aux_lem_9424 : auxDef_9005 :=
  aux_lem_30102 aux_lem_22363 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_609 (fun _ => aux_lem_1721 aux_sym_1762 model) AuxNs296.aux_lem_4351
    AuxNs6103.aux_sym_11021

theorem aux_lem_2707 : auxDef_7018 := aux_lem_8379 (aux_lem_9424 aux_sym_1762 model)

theorem aux_sym_10924 : auxDef_8874 := aux_lem_14753 (aux_lem_2707 aux_sym_1762 model)

theorem aux_lem_19294 : mvpolyFinsetEvalDef_7 := aux_lem_8058 (aux_lem_2707 aux_sym_1762 model)

theorem aux_lem_1502 : numberFieldMvpolyAevalDef_3 := AuxNs6103.aux_lem_9378 (aux_sym_10924 aux_sym_1762 model)

end aux_sym_5167.V
