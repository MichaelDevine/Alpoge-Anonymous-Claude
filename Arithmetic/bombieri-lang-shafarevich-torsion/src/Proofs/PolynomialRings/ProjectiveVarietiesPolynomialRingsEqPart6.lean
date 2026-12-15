import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.MatrixLinear.TensorLiouvilleNs194Split
set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties
theorem polynomial_rings_eq_lem_634 : IsCoeffEqPred10 → IsMatrixExistsPred6 := fun coreArithmeticDef_2492 s N _ k _ _ F Y _ hY => by
  obtain ⟨g, y, Z, IsConvexMeasureExistsPred82, cm, e⟩ := TensorLiouvilleNs194.split Y
  have h0 : derivSumMatrixDef (Matrix.diagonal y + Z) (matrixSumMatrixDef_20 g.val F) = 0 := by
    rw [(coreArithmeticDef_2492 s N k F).2.2.2.2.2.2.2.1, ← e, hY, matrixSumMatrixDef_20, map_zero]
  have := TensorLiouvilleNs194.both y Z IsConvexMeasureExistsPred82 cm (matrixSumMatrixDef_20 g.val F) h0
  exact ⟨g, y, Z, IsConvexMeasureExistsPred82, e, this⟩
end ProjectiveVarieties
