import Proofs.General.AuxLemmas534
import Proofs.General.AuxLemmas87
import Proofs.General.AuxLemmas392
import Proofs.NumberField.NumberFieldPlaceMatrix13
import Proofs.MvPolynomial.MvpolyLogFinsetLe2
import Proofs.MvPolynomial.MvpolyAlgHomFinset2
import Proofs.MvPolynomial.MvpolyPolyMatrixLe5
import Proofs.NumberField.NumberFieldPlaceDerivationLe3
import Proofs.Derivation.DerivationMvpolyMatrixEq16
import Proofs.General.AuxLemmas260
import Proofs.NumberField.NumberFieldMvpolyMatrixNeZero4
import Proofs.NumberField.NumberFieldFinrankFinsetLe
import Proofs.NumberField.NumberFieldDerivationMvpolyEq
import Proofs.General.LogEq
import Proofs.NumberField.NumberFieldMvpolyMatrixEqZero2
import Proofs.NumberField.NumberFieldMvpolyFinrank36
import Proofs.NumberField.NumberFieldPlaceMvpolyEq5
import Proofs.NumberField.NumberFieldDerivationMvpolyEq2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem2
import Proofs.MvPolynomial.MvpolyPolyRingHom22
import Proofs.Derivation.DerivationMvpolyMatrix14
import Proofs.NumberField.NumberFieldPlaceMvpolyLe31
import Proofs.NumberField.NumberFieldNorm
import Proofs.NumberField.NumberFieldPlaceDerivationLe2
import Proofs.NumberField.NumberFieldDerivationMvpolyLe2
import Proofs.General.RingHomAlgHomSubfield
import Proofs.NumberField.NumberFieldDerivationMatrixLe
import Proofs.General.AuxLemmas324
import Proofs.NumberField.NumberFieldMvpolyAlgHom2
import Proofs.NumberField.NumberFieldLog4

namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.AuxNs416 (numberFieldFinrankFinsetDef_19 numberFieldFinrankFinsetDef_30 numberFieldFinrankFinsetDef_11)

theorem aux_lem_30121 : AuxStruct204 :=
  ⟨aux_lem_495, aux_sym_5680, aux_sym_7503, aux_sym_10969,
    aux_sym_585, aux_sym_10147, aux_sym_9808, aux_sym_5350, aux_sym_5545, aux_sym_11032, aux_sym_7576, aux_sym_6225,
    aux_sym_4715, AuxNs2192, aux_sym_7226⟩

theorem aux_lem_1791 : AuxStruct104 :=
  ⟨aux_sym_7088, aux_sym_8882, aux_sym_9085, aux_sym_8138, aux_sym_3279, aux_sym_4431, aux_sym_10404,
    aux_sym_1887, aux_sym_4338, aux_sym_6843, aux_sym_5323, aux_sym_8457, aux_sym_7936⟩

theorem aux_lem_30205 : auxDef_2698 := aux_lem_4434 aux_sym_6476 aux_lem_22141 aux_lem_30121

theorem aux_lem_10243 : auxDef_12403 := aux_lem_12362 aux_sym_6476 aux_lem_22141 aux_lem_30121

theorem aux_lem_18685 : auxDef_2893 := (aux_lem_14246 aux_sym_6476 aux_lem_22141 aux_lem_13822 aux_lem_1791 aux_lem_30205).1

theorem aux_lem_10129 : auxDef_10577 := (aux_lem_14246 aux_sym_6476 aux_lem_22141 aux_lem_13822 aux_lem_1791 aux_lem_30205).2

theorem aux_sym_5415 : numberFieldFinrankFinsetDef_19 ∧ numberFieldFinrankFinsetDef_30 ∧ numberFieldFinrankFinsetDef_11 := aux_lem_21144 aux_lem_10129

end aux_sym_5167.V.AuxNs1303
