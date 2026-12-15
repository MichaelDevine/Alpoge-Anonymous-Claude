import Proofs.CoreArithmetic.CoreArithmeticNs1558CoreArithmeticEq
import Proofs.CoreArithmetic.TowerBoundsDiscrLogAbs
import Proofs.LinearRecurrence.TowerBoundsLinearRecurrenceEqPart2
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart17

namespace Arithmetic2.TowerBounds
open Arithmetic2.V Arithmetic2.PolynomialRingsNs1842

theorem core_arithmetic_eq_lem_4834 : IsLogEqPred16 := core_arithmetic_eq_lem_20410.2 core_arithmetic_eq_lem_21794

theorem core_arithmetic_eq_lem_10894 : IsArtinGaloisEqPred2054 := by
  have lang := core_arithmetic_eq_lem_10408
  unfold IsArtinGaloisEqPred1860 at lang
  have h := linear_recurrence_eq_lem_168 lang
  beta_reduce at h
  exact h

theorem core_arithmetic_eq_lem_9666 : IsLogEqPred18 :=
  core_arithmetic_eq_lem_20270 CoreArithmeticNs1558.core_arithmetic_le_lem_1546 SharpForm.core_arithmetic_eq_lem_13606

theorem core_arithmetic_eq_lem_18824 : IsLogEqPred6 := core_arithmetic_le_lem_4630 core_arithmetic_eq_lem_136.card_le_lem_860 _ _ core_arithmetic_eq_lem_9666

end Arithmetic2.TowerBounds
