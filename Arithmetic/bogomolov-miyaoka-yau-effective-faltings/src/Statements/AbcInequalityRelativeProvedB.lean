import Statements.AbcInequalityRelative
import Proofs.CoreArithmetic.FlatCoreArithmeticEqPart2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace CoreArithmeticNs546

theorem core_arithmetic_eq_lem_10518 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht := rfl
theorem core_arithmetic_eq_lem_2162 : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.AbcStatement.logarithmicRadical := rfl
theorem core_arithmetic_eq_lem_560 : @AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt = @_root_.Arithmetic2.Flat.AllFieldsAt := rfl
theorem core_arithmetic_eq_lem_13312 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith = @_root_.Arithmetic2.Flat.SlopeTwoWith := rfl
theorem core_arithmetic_eq_lem_11688 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneWith = @_root_.Arithmetic2.Flat.SlopeOneWith := rfl
theorem core_arithmetic_eq_lem_23426 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit = @_root_.Arithmetic2.Flat.SlopeTwoExplicit := rfl
theorem core_arithmetic_eq_lem_7358 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit = @_root_.Arithmetic2.Flat.SlopeOneExplicit := rfl

theorem statement_type_bridge : AbcInequalityRelative.AllDegrees = (_root_.Arithmetic2.Flat.SlopeTwoExplicit ∧ _root_.Arithmetic2.Flat.SlopeOneExplicit) := rfl

theorem conjecture_proved_entry : AbcInequalityRelative.AllDegrees := Eq.mpr statement_type_bridge (⟨_root_.Arithmetic2.Flat.core_arithmetic_eq_lem_9952, _root_.Arithmetic2.Flat.core_arithmetic_eq_lem_4608⟩ : _root_.Arithmetic2.Flat.SlopeTwoExplicit ∧ _root_.Arithmetic2.Flat.SlopeOneExplicit)

end CoreArithmeticNs546
