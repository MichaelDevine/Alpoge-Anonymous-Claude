import Proofs.CoreArithmetic.CoreArithmeticNs228AbsExists
import Proofs.MatrixLinear.ConvexMeasureNs1594ComplexAnalytic6
import Proofs.MatrixLinear.MatrixLinearNs1328MatrixInjEq
import Proofs.MatrixLinear.MatrixLinearNs986MatrixInjEq
import Proofs.PolynomialRings.CoreArithmeticNs1006MvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs698PolynomialRingsNs2228
import Proofs.MatrixLinear.MatrixLinearNs672CoeffAbsEq
import Proofs.MatrixLinear.MatrixLinearNs2598CardExists116
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart12

set_option autoImplicit false
namespace CoreArithmeticNs192.CoreArithmeticNs116
open CoreArithmeticNs2720

theorem arithmeticAction : IsPolynomialRingsExistsPred286 := ConvexMeasureNs1594.core_arithmetic_eq_lem_24658 (core_arithmetic_eq_lem_24544 ⟨⟩)
theorem matrix_linear_le_of_mvpoly_poly_lem_2 : MatrixLinearNs698 := MatrixLinearNs698.matrix_linear_eq_lem_5520 ⟨core_arithmetic_eq_lem_24544 ⟨⟩, core_arithmetic_eq_lem_3062 ⟨⟩, core_arithmetic_eq_lem_7694 ⟨⟩, core_arithmetic_eq_lem_20924 ⟨⟩, core_arithmetic_eq_lem_13628 ⟨⟩, core_arithmetic_eq_lem_6464 ⟨⟩, core_arithmetic_eq_lem_12026 ⟨⟩,
  MatrixLinearNs2372.matrix_linear_mem_lem_1972, arithmeticAction⟩
theorem matrix_linear_eq_lem_692 : MatrixLinearNs672 := MatrixLinearNs672.matrix_linear_eq_lem_692 arithmeticAction (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_6464 ⟨⟩) (core_arithmetic_eq_lem_12026 ⟨⟩) (core_arithmetic_eq_lem_4004 ⟨⟩) (core_arithmetic_eq_lem_16212 ⟨⟩)
theorem ideal_exists_of_prime_lem : Quantitative := CoreArithmeticNs228.core_arithmetic_prop_lem_3326 (CoreArithmeticNs1006.separable_eq_lem_16 (core_arithmetic_eq_lem_20280 ⟨⟩)) matrix_linear_le_of_mvpoly_poly_lem_2 matrix_linear_eq_lem_692 MatrixLinearNs2598.norm_integral_eq_of_measurable_lem
theorem log_le_lem : IsCoreArithmeticExistsPred230 := MatrixLinearNs986.conjecture_proved_entry (core_arithmetic_eq_lem_24544 ⟨⟩) arithmeticAction (MatrixLinearNs1328.conjecture_proved_entry (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_22148 ⟨⟩))
theorem core_arithmetic_eq_lem_11114 : ZilberPink := ⟨ideal_exists_of_prime_lem, log_le_lem⟩

end CoreArithmeticNs192.CoreArithmeticNs116
