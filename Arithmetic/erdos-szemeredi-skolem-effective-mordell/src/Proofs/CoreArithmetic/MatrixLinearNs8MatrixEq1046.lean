module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MatrixLinearNs2248

theorem matrix_eq_lem_1046 : PolynomialRingsStruct78 := by
  intro ι B _ _ C j
  refine ⟨fun c => ?_, fun c => ?_, fun c c' => ?_⟩
  · funext J
    simp only [matrixLinearDef_1014, IsCardSumLtPred, Matrix.mulVec_sum, Matrix.mulVec_smul]
  · funext J
    rw [matrixLinearDef_1014, matrixLinearDef_1014, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.diff_mul_diff,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
    rfl
  · funext J
    simp only [matrixLinearDef_1014, Pi.add_apply, Matrix.mulVec_add]

end Arithmetic2.AbelianHeights.MatrixLinearNs8
