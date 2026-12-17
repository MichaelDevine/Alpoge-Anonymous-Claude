import Proofs.General.AuxLeLemmas21
import Proofs.General.AuxLemmas1211
import Proofs.General.AuxLemmas1225
import Proofs.General.AuxLemmas1236
import Proofs.NumberField.NumberFieldLogFinset6
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq14
import Proofs.NumberField.NumberFieldMvpolyFinrank119
import Proofs.NumberField.NumberFieldMvpolyFinrankLe60
import Proofs.Computability.ComputableFinsetSumEq2
import Proofs.Computability.Computable114
import Proofs.NumberField.NumberFieldMvpolyRingHom15
import Proofs.MvPolynomial.MvpolyMatrixDet107
import Proofs.NumberField.NumberFieldMvpolyFinrank123
import Proofs.Computability.Computable44

namespace aux_sym_5167.AuxNs105.AuxNs2938.Core
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.Field aux_sym_5167.AuxNs105.AuxNs2938.aux_sym_8946

theorem aux_lem_10882 : auxDef_11361 := AuxNs279.aux_lem_21512 AuxNs279.aux_sym_23

theorem aux_lem_10605 : auxDef_12397 := AuxNs279.aux_lem_25772 aux_lem_6251 AuxNs279.aux_decl_928 AuxNs279.aux_lem_24406

theorem aux_lem_18659 (gate : auxDef_499) : AuxNs6293 (auxDef_3659 E.aux_sym_9577 aux_sym_10515) :=
  aux_lem_11105 aux_lem_6251 aux_decl_698 aux_lem_10882 aux_lem_22941 gate (aux_lem_14079 aux_lem_5177 aux_lem_30135) aux_lem_10605
    (aux_lem_28975 aux_lem_5177 aux_lem_30135) aux_lem_1948 aux_lem_2367

theorem aux_lem_17643 (gate : auxDef_499) : AuxNs2565.computableDef_110 :=
  (aux_lem_10148 aux_sym_1529 E.aux_sym_9577 aux_sym_10515 D.computable_lem_474 (E.AuxNs377.aux_lem_6262 E.AuxNs377.aux_lem_13508 E.AuxNs377.aux_lem_6421)
    (aux_lem_18659 gate)).2

end aux_sym_5167.AuxNs105.AuxNs2938.Core
