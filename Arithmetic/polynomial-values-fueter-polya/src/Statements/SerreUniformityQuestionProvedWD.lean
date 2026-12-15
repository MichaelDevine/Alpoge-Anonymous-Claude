import Statements.SerreUniformityQuestion
import Proofs.CoreArithmetic.CoreArithmetic3060

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem CoreArithmeticNs408.definitions_rfl_bridge : @SerreUniformityQuestion.SerreUniformityRatAbove = @_root_.SerreUniformityRatAbove := rfl

theorem CoreArithmeticNs408.statement_type_bridge : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) = (type_of% @core_arithmetic_eq_lem_11616) :=
  congrFun CoreArithmeticNs408.definitions_rfl_bridge (2 ^ 2 ^ 161)

theorem CoreArithmeticNs408.conjecture_proved_entry : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) := CoreArithmeticNs408.statement_type_bridge.mpr @core_arithmetic_eq_lem_11616
