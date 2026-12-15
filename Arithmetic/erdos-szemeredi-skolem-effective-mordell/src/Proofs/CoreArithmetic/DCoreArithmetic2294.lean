import Proofs.CoreArithmetic.DCoreArithmeticEqPart8
import Proofs.AbelianHeights.DAbelianHeightsLePart2
import Proofs.CoreArithmetic.DComputableEq108
import Proofs.PolynomialRings.DNatDegEq

namespace Arithmetic2.D

def coreArithmeticDef_2294 : ℕ → ℕ → ℕ → ℕ := coreArithmeticDef_2164 IsAbelianHeightsLePred40

theorem core_arithmetic_eq_lem_4364 : IsPolynomialRingsEqPred228 coreArithmeticDef_2294 := core_arithmetic_eq_lem_24122 finrank_le_lem_106

theorem polynomialRingsDef_430 : IsPolynomialRingsExistsPred120 := computable_eq_lem_1172 finrank_le_lem_106

private theorem core_arithmetic_eq_of_computable_lem_38 :
    Computable fun q : ℕ × ℕ × ℕ => IsAbelianHeightsLePred40 q.1 q.2.1 q.2.2 := by
  unfold IsAbelianHeightsLePred40
  exact matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)) (computable_eq_lem_58 2)) (computable_eq_lem_58 3))

theorem core_arithmetic_eq_lem_6462 : IsComputableExistsPred124 :=
  core_arithmetic_prop_of_computable_lem_30 finrank_le_lem_106 core_arithmetic_eq_lem_19726 core_arithmetic_eq_of_computable_lem_38

theorem core_arithmetic_eq_lem_7404 : PolynomialRingsNs1256.IsPolynomialRingsExistsPred278 := computable_eq_lem_896 finrank_le_lem_106

theorem core_arithmetic_eq_lem_20500 : PolynomialRingsNs1256.IsComputableExistsPred184 :=
  core_arithmetic_prop_of_computable_lem_24 finrank_le_lem_106 core_arithmetic_eq_lem_19726 core_arithmetic_eq_of_computable_lem_38

end Arithmetic2.D
