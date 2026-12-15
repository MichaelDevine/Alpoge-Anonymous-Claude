import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open PureShimura PureShimura.PolynomialRingsNs280 K K.P
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)

theorem core_arithmetic_eq_lem_10368 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsCardExistsPred114 (IsCombinatoricsGraphLePred60 F) := by
  intro D R b h l
  have := MatrixLinearNs502.coreArithmeticDef_1832 CoreArithmeticNs186.core_arithmetic_eq_lem_4836 g h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_1832 g h.1) D 0 := ⟨h⟩
  have k : (coreArithmeticDef_1832 g h.1).convex_measure_le_lem_54 95 ≤ b := artin_galois_le_lem_1132 g l
  refine ⟨matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g h.1) 95) k, matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g h.1) 95) k, matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g h.1) 95) k,
    matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g h.1) 95) k, matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g h.1) 95) k, matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g h.1) 95) k, matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g h.1) 95) k⟩

end PureShimuraBounds.PolynomialRingsNs736
