import Mathlib
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart10
import Proofs.WittSubspace.DeductionWittSubspaceEqPart11
import Proofs.ZetaLSeries.AnalyticZeroFreeRightHalfZero

namespace Deduction

theorem witt_subspace_eq_lem_522 (h : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) : Statement2 :=
  SchemeSetting.witt_subspace_eq_lem_522 core_arithmetic_eq_lem_20824 h

theorem core_arithmetic_eq_lem_21642 (h : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) : MatrixLinearNs104 :=
  core_arithmetic_eq_lem_16314 (witt_subspace_eq_lem_522 h)

end Deduction
