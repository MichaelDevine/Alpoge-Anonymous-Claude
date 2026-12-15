import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart6

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2 Arithmetic2.E Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_eq_lem_9188 : IsCoreArithmeticEqPred2856 := by
  have hC := computable_eq_lem_360 core_arithmetic_eq_lem_10444 core_arithmetic_eq_lem_4956
  refine ⟨(computable_eq_lem (computable_eq_lem_58 2) (computable_eq_lem (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100000) Computable.id) (computable_eq_lem_58 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have matrix_linear_iff_lem_194 : Computable (constantM D P) :=
    (hP.comp (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) Computable.id) (hD.comp (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 20) (computable_eq_lem Computable.id (computable_eq_lem_58 4)))))).of_eq
      fun k => rfl
  have h_le_hyp_2628 : Computable (constantC (constantM D P)) := (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_linear_iff_lem_194.comp hC) (computable_eq_lem_58 1)) hC).of_eq fun k => rfl
  exact (computable_eq_lem (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 (10 ^ 4)) (computable_eq_lem Computable.id (computable_eq_lem_58 8)))
    (mvpoly_poly_deriv_exists_lem_52 (h_le_hyp_2628.comp (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 1000) (computable_eq_lem Computable.id (computable_eq_lem_58 8)))) (computable_eq_lem_58 1))) (computable_eq_lem_58 2)).of_eq fun k => rfl

end Arithmetic2.E.CoreArithmeticNs190
