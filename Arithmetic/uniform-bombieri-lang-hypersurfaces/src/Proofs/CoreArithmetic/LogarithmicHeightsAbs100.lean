import Proofs.CoreArithmetic.LogarithmicHeightsMatrixLinear2180
import Proofs.CoreArithmetic.PolynomialRingsNs2042CoreArithmeticEq

namespace Arithmetic2.LogarithmicHeights

theorem absDef_100 : ConvexMeasureNs564 fun n => 2 ^ 2 ^ (n + 12) := fun n k K _ _ _ _ z D a b c d μ T e f =>
  (PolynomialRingsNs2042.core_arithmetic_eq_lem_15650 : UniformPoints2.PolynomialRingsNs2042.ConvexMeasureNs564) n k K z D a b c d μ T e f _ le_rfl

theorem core_arithmetic_eq_lem_6186 : General := (matrix_linear_prop_lem_2180 absDef_100).1

theorem mvpolyPolyDef_276 : WittSubspaceNs904 := (matrix_linear_prop_lem_2180 absDef_100).2.1

theorem core_arithmetic_eq_lem_24464 : Hyperbolic := (matrix_linear_prop_lem_2180 absDef_100).2.2

end Arithmetic2.LogarithmicHeights
