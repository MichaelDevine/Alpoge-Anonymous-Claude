import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart3

namespace Arithmetic2.E.CoreArithmeticNs156
open Arithmetic2 Arithmetic2.E.CoreArithmeticNs190

theorem computable_eq_lem_580 (b : ℕ) : Computable (coreArithmeticDef_2210 b) := by
  have log_height_le_lem_26 : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 b)) (computable_eq_lem_58 1)) (computable_eq_lem_58 2)
  exact (core_arithmetic_eq_lem_4956 ℕ _ _ (computable_eq_lem (computable_eq_lem_58 4) log_height_le_lem_26) (computable_eq_lem_58 1)).2.2.2.2

theorem computable_eq_lem_1198 : Computable mvpolyPolyDef_420 := matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 1)) Computable.id

theorem computable_eq_lem_634 : Computable coreArithmeticDef_260 := computable_eq_lem_580 coreArithmeticDef_2754

theorem computable_eq_lem_442 : Computable coreArithmeticDef_2392 := by
  have hm := computable_eq_lem_634
  have h1 : Computable fun l => 2 * coreArithmeticDef_260 l := matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hm
  have h2 : Computable fun l => 2 * (8 * (coreArithmeticDef_260 l + 1) ^ 2 * (l + (coreArithmeticDef_2748 + 2))) :=
    matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hm (computable_eq_lem_58 1)) (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 (coreArithmeticDef_2748 + 2))))
  exact core_arithmetic_eq_lem_6266 ℕ mvpolyPolyDef_420 _ _ computable_eq_lem_1198 h1 h2

theorem core_arithmetic_le_lem_1564 (N : ℕ) : N ≤ mvpolyPolyDef_420 N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)

theorem abs_le_lem_112 (S N : ℕ) : N ≤ coreArithmeticDef_220 S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [coreArithmeticDef_220, Function.iterate_succ_apply]
    exact (core_arithmetic_le_lem_1564 N).trans (ih _)

theorem core_arithmetic_eq_lem_22532 (S N : ℕ) : coreArithmeticDef_220 (S + 1) N = max N (coreArithmeticDef_220 S (mvpolyPolyDef_420 N)) := by
  rw [max_eq_right ((core_arithmetic_le_lem_1564 N).trans (abs_le_lem_112 _ _)), coreArithmeticDef_220, coreArithmeticDef_220, Function.iterate_succ_apply]

end Arithmetic2.E.CoreArithmeticNs156
