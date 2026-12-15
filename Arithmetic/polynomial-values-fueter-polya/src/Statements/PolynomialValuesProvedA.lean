import Statements.PolynomialValues
import Proofs.CoreArithmetic.BinaryValuesCoreArithmeticEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace CoreArithmeticNs1684

theorem core_arithmetic_eq_lem_10518 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.Arithmetic2.Deduction.BinaryValues.ev := rfl
theorem core_arithmetic_eq_lem_2162 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.Arithmetic2.Deduction.BinaryValues.val := rfl
theorem core_arithmetic_eq_lem_560 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew = @_root_.Arithmetic2.Deduction.BinaryValues.LandauFew := rfl
theorem core_arithmetic_eq_lem_13312 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow = @_root_.Arithmetic2.Deduction.BinaryValues.FewIfBelow := rfl

theorem statement_type_bridge : PolynomialValues.FewValues = (_root_.Arithmetic2.Deduction.BinaryValues.FewIfBelow) := rfl

theorem conjecture_proved_entry : PolynomialValues.FewValues := Eq.mpr statement_type_bridge _root_.Arithmetic2.Deduction.BinaryValues.core_arithmetic_eq_lem_16524

end CoreArithmeticNs1684
