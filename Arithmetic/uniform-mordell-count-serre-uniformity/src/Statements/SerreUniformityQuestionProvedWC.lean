import Statements.SerreUniformityQuestion
import Proofs.CoreArithmetic.CoreArithmeticEqPart50

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem CoreArithmeticNs1178.definitions_rfl_bridge : @SerreUniformityQuestion.SerreUniformity = @_root_.SerreUniformity := rfl

theorem CoreArithmeticNs1178.statement_type_bridge : SerreUniformityQuestion.SerreUniformity = (type_of% @core_arithmetic_eq_lem_22200) :=
  CoreArithmeticNs1178.definitions_rfl_bridge

theorem CoreArithmeticNs1178.conjecture_proved_entry : SerreUniformityQuestion.SerreUniformity := CoreArithmeticNs1178.statement_type_bridge.mpr @core_arithmetic_eq_lem_22200
