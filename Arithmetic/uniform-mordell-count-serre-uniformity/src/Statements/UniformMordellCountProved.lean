import Statements.UniformMordellCountDefinitions
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart19

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CoreArithmeticNs3864

theorem bound : @UniformMordellCount.Arithmetic.CurveBounds.degreeBound = @_root_.Arithmetic2.CurveBounds.degreeBound := rfl

theorem statement_type_bridge : UniformMordellCount.Statement ↔ (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_3902) := by
  unfold UniformMordellCount.Statement
  rw [bound]
  exact CoreArithmeticNs1332.points _

theorem conjecture_proved_entry : UniformMordellCount.Statement := statement_type_bridge.mpr _root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_3902

end CoreArithmeticNs3864

end
