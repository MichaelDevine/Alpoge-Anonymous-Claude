import Statements.FourTermEquation
import Proofs.CoreArithmetic.PlaneOcticCoreArithmeticEqPart2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace CoreArithmeticNs2286

theorem core_arithmetic_eq_lem_10518 : @FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count = @_root_.Arithmetic2.LevelSeven.Field.count_2 := rfl
theorem core_arithmetic_eq_lem_2162 : @FourTermEquation.Arithmetic.PlaneOctic.HeightLe = @_root_.Arithmetic2.PlaneOctic.HeightLe := rfl
theorem core_arithmetic_eq_lem_560 : @FourTermEquation.Arithmetic.PlaneOctic.OffLines = @_root_.Arithmetic2.PlaneOctic.OffLines := rfl

theorem statement_type_bridge : FourTermEquation.Bound = (_root_.Arithmetic2.PlaneOctic.OffLines) := rfl

theorem conjecture_proved_entry : FourTermEquation.Bound := Eq.mpr statement_type_bridge _root_.Arithmetic2.PlaneOctic.core_arithmetic_eq_lem_16990

end CoreArithmeticNs2286
