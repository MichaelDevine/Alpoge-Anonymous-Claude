import Proofs.CoreArithmetic.CoreArithmeticNs190ComputableEqPred148
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDeriv

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2 Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_eq_lem_12138 : IsComputableEqPred148 := fun _ _ s _ _ hm hk =>
  have cl := computable_eq_lem_800 s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computable_eq_lem_136 s Computable.fst (computable_eq_lem_1102 Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)

theorem computable_eq_lem_564 : IsComputableEqPred20 := fun _ _ _ _ _ hc matrix_eq_zero_lem_168 hQ => computable_eq_lem_372 hc Computable.fst Computable.snd matrix_eq_zero_lem_168 hQ

theorem computable_eq_lem_276 : IsComputableEqPred56 := fun _ _ =>
  matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 32) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 1)) (computable_eq_lem_58 2)))
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 128) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 2)) (computable_eq_lem_58 2)))
      (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 2)) (computable_eq_lem_58 5))) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 2)) (computable_eq_lem_58 5))))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 1)) (computable_eq_lem_58 3))))

theorem computable_eq_lem_360 : IsComputableEqPred82 := fun _ _ =>
  computable_eq_lem (computable_eq_lem_58 2) (computable_eq_lem (computable_eq_lem_58 2) (computable_eq_lem (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 4))))

theorem computable_eq_lem_868 : IsComputableEqPred136 := fun _ _ =>
  matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (computable_eq_lem_58 3)))
    (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (computable_eq_lem Computable.snd (computable_eq_lem_58 4))))

end Arithmetic2.E.CoreArithmeticNs190
