import Statements.PolynomialValues
import Proofs.General.AuxLemmas1240

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialValuesProofA

theorem aux_eq_lem_6765 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.ev := rfl
theorem aux_eq_lem_1524 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.val := rfl
theorem aux_eq_lem_457 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.LandauFewInternal := rfl
theorem aux_eq_lem_8537 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.FewIfBelowInternal := rfl

theorem aux_sym_1626 : PolynomialValues.FewValues = (_root_.aux_sym_5167.AuxNs288.AuxNs4518.FewIfBelowInternal) := rfl

theorem aux_sym_8590 : PolynomialValues.FewValues := Eq.mpr aux_sym_1626 _root_.aux_sym_5167.AuxNs288.AuxNs4518.fewIfBelow

end PolynomialValuesProofA
