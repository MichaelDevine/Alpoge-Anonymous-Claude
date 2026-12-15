import Mathlib
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart13
import Proofs.ZetaLSeries.DeductionCoreArithmeticEq

namespace Deduction

theorem core_arithmetic_eq_lem_3440 (h : Statement2) : IsZetaLseriesEqZeroPred :=
  SchemeSetting.core_arithmetic_eq_lem_3440 h

theorem core_arithmetic_eq_lem_16314 (h : Statement2) : MatrixLinearNs104 :=
  core_arithmetic_eq_lem_8374 (core_arithmetic_eq_lem_3440 h) h

end Deduction
