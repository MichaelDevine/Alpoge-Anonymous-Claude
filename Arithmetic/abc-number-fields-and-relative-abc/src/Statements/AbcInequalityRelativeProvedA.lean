import Statements.AbcInequalityRelative
import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2590Part2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace CoreArithmeticNs252

theorem core_arithmetic_eq_lem_10518 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht := rfl
theorem core_arithmetic_eq_lem_2162 : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.AbcStatement.logarithmicRadical := rfl
theorem core_arithmetic_eq_lem_560 : @AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt = @_root_.Arithmetic2.RelativeForm.RelativeAt := rfl
theorem core_arithmetic_eq_lem_13312 : @AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree = @_root_.Arithmetic2.FixedDegree.AbcRelativeFixedDegree := rfl

theorem statement_type_bridge : AbcInequalityRelative.RelativeForm = (_root_.Arithmetic2.FixedDegree.AbcRelativeFixedDegree) := rfl

theorem conjecture_proved_entry : AbcInequalityRelative.RelativeForm := Eq.mpr statement_type_bridge _root_.Arithmetic2.FixedDegree.core_arithmetic_eq_lem_9250

end CoreArithmeticNs252
