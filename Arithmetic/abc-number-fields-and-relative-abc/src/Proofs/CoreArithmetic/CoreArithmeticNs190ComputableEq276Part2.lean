import Proofs.CoreArithmetic.CoreArithmeticNs190ComputableEqPred56Part2
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDerivPart2

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2 Arithmetic2.WittSubspaceNs70

theorem computable_eq_lem_276 : IsComputableEqPred56 := fun _ _ =>
  matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 32) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 1)) (computable_eq_lem_58 2)))
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 128) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 2)) (computable_eq_lem_58 2)))
      (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 2)) (computable_eq_lem_58 5)))
          (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 2)) (computable_eq_lem_58 5))))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 1)) (computable_eq_lem_58 3))))

end Arithmetic2.E.CoreArithmeticNs190
