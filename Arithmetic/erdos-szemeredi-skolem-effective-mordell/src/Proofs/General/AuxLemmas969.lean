import Proofs.General.AuxLemmas972
import Proofs.Finset.ExpLogSqrtLe
import Proofs.Finset.FinsetSumLe18
import Proofs.NumberField.NumberFieldPlaceFinrank38
import Proofs.NumberField.NumberFieldValuationLogEq
import Proofs.NumberField.NumberFieldExpLog3
import Proofs.NumberField.NumberFieldFinrankLogLt4
import Proofs.NumberField.NumberFieldPlacePolyLe19
import Proofs.MvPolynomial.MvpolyFinsetCoeff22
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace83
import Proofs.NumberField.NumberFieldMvpolyFinrankLe51
import Proofs.NumberField.NumberFieldPlaceFinrankLe59
import Proofs.NumberField.NumberFieldFinrankFinsetSubset
import Proofs.General.AuxEqLemmas18

namespace AuxNs3019.AuxNs6261.AuxNs2861

theorem aux_sym_112 : AuxNs220 fun g => aux_sym_4157.aux_sym_8097 5 (10 ^ 8 * (g + 1) ^ 3) := aux_lem_30264 aux_lem_2510 _ aux_lem_3623

theorem aux_sym_1114 : ThreeSetsInternal ∧ ManyTermsInternal :=
  aux_lem_28438 (aux_lem_10287 aux_lem_13417 aux_lem_7453 aux_lem_857 aux_lem_23547 aux_lem_20609) aux_lem_25259
    aux_lem_30279 (aux_lem_28583 aux_lem_6921 aux_lem_23271 _ aux_sym_112)

theorem sumProduct_threeSets : ThreeSetsInternal := aux_sym_1114.1

theorem sumProduct_manyTerms : ManyTermsInternal := aux_sym_1114.2

end AuxNs3019.AuxNs6261.AuxNs2861
