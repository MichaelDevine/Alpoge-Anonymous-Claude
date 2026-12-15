import Statements.SerreUniformityQuestion
import Proofs.AbelianHeights.CoreArithmeticNs122AbelianHeightsLePart2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem CoreArithmeticNs3156.definitions_rfl_bridge : @SerreUniformityQuestion.StrongUniformity = @_root_.StrongUniformity := rfl

theorem CoreArithmeticNs3156.statement_type_bridge : SerreUniformityQuestion.StrongUniformity = (type_of% @abelian_heights_eq_lem_2764) :=
  CoreArithmeticNs3156.definitions_rfl_bridge

theorem CoreArithmeticNs3156.conjecture_proved_entry : SerreUniformityQuestion.StrongUniformity := CoreArithmeticNs3156.statement_type_bridge.mpr @abelian_heights_eq_lem_2764
