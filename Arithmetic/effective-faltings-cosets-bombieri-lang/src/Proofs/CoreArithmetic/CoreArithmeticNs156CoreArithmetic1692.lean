import Proofs.CoreArithmetic.CoreArithmeticNs156ComputableEq776
import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmeticExists
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3
import Proofs.CoreArithmetic.Arithmetic2CoreArithmetic326
import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceEq

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

theorem core_arithmetic_prop_lem_1692 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    MvpolyPolyFinrankStruct38 d q (1 / (t + 1))
      (coreArithmeticDef_1474 wittSubspaceDef_410 E.constantZero blockSize (wittSubspaceDef_768 q) (wittSubspaceDef_748 q) (mvpolyPolyDef_960 q) d q t) :=
  core_arithmetic_prop_lem_3658 core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326 (computable_eq_lem_776 q) hq d t

theorem core_arithmetic_eq_lem_8032 : LinearRecurrenceNs154.IsLinearRecurrenceExistsPred26 := fun _ t hq =>
  ⟨_, Nat.cast_nonneg _, core_arithmetic_prop_lem_1692 hq 1 t⟩

theorem core_arithmetic_eq_lem_15972 : Corollaries.PolynomialRingsNs910.IsCoprimeSeparableCoeffExistsPred4 := LinearRecurrenceNs154.core_arithmetic_eq_lem_23314 core_arithmetic_eq_lem_8032

theorem core_arithmetic_eq_lem_19018 : Corollaries.IsCoprimeSeparableNatDegExistsPred := LinearRecurrenceNs154.abelian_heights_eq_lem_2666 core_arithmetic_eq_lem_8032

theorem core_arithmetic_eq_lem_6250 : Corollaries.PolynomialRingsNs910.IsPrimeSeparableAbsEqPred :=
  LinearRecurrenceNs154.linear_recurrence_eq_lem_812 core_arithmetic_eq_lem_8032

theorem core_arithmetic_eq_lem_18364 : Corollaries.PolynomialRingsNs910.IsSeparableAbsExistsPred2 :=
  LinearRecurrenceNs154.linear_recurrence_eq_lem_800 core_arithmetic_eq_lem_8032

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
