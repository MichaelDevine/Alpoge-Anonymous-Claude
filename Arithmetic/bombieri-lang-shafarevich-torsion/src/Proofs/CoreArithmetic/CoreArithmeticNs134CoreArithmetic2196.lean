import Proofs.CoreArithmetic.CoreArithmeticNs134LogLePred24
import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeEqPred42
import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs134MatrixLinearNs2770

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_prop_lem_2196 (sums : IsLogLePred24) (h_step_hyp_10356 : CoreArithmeticNs846) (step : ConvexMeasureNs602) (extension : ConvexMeasureNs330)
    (invariant : IsPrimeEqPred42) (lipschitz : CoreArithmeticNs3478) (indicator : ConvexMeasureNs220) (h_step_hyp_33682 : IsLogPrimeEqZeroPred4)
    (matrix_linear_le_of_matrix_lem_70 : IsPrimeLePred122) (contNormDef : IsPrimeEqZeroPred8) (convex_measure_eq_lem_4730 : IsPrimeLePred64) (cross : IsPrimeLePred14)
    (h_step_hyp_29836 : IsPrimeNeZeroPred24) (triangle : IsPrimeNeZeroPred40) (index : IsPrimeNeZeroPred42)
    (card_exists_fld : MatrixLinearNs2770) (height : MatrixLinearNs1704) (reduction : WittSubspaceNs1020) (wittSubspaceDef_534 : IsLogSumLePred4)
    (h_step_hyp_23854 : IsPrimeSumExistsPred4) (level : IsPrimeSumExistsPred) : IsCoreArithmeticEqPred1044 := fun A =>
  { nonneg := by norm_num
    box := ⟨sums A, h_step_hyp_10356 A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, h_step_hyp_33682 A, matrix_linear_le_of_matrix_lem_70 A, contNormDef A, convex_measure_eq_lem_4730 A, cross A⟩
    len := ⟨h_step_hyp_29836 A, triangle A, index A⟩
    polynomial_rings_mem_of_has_deriv_deriv_lem := ⟨card_exists_fld A, @height A, @reduction A, @wittSubspaceDef_534 A, @h_step_hyp_23854 A, @level A⟩ }

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
