import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart15
import Proofs.CoreArithmetic.GCoreArithmeticEqPart2
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart18
import Proofs.LinearRecurrence.AllDegreesFormLinearRecurrenceEq
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart2
import Proofs.CoreArithmetic.AllDegreesFormMatrixPrime4
import Proofs.CoreArithmetic.CoreArithmeticNs134Exp50
import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart4
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmetic3294
import Proofs.MatrixLinear.AllDegreesFormNormLe1156
import Proofs.CoreArithmetic.Bounded2DiscrFinrankLog
import Proofs.CoreArithmetic.Bounded2InequalityFixedDegree
import Proofs.CoreArithmetic.Bounded2CoreArithmetic2950
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart4
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmetic1242
import Proofs.CoreArithmetic.Bounded2MatrixLinearEq

namespace Arithmetic2.AllDegreesForm.Bounded2
open PlacedTensorLiouville WittSubspaceNs82

theorem coreArithmeticDef_1488 : CoreArithmeticNs6.CoreArithmeticNs910 := fun F _ _ T s m J hyp one matrix_eq_zero_lem_168 =>
  CoreArithmeticNs2854.Bounded2.core_arithmetic_prop_lem_122 (core_arithmetic_eq_lem_12924 (G.core_arithmetic_eq_lem_4178.elim convex_measure_eq_lem_6288)) CoreArithmeticNs2854.Bounded2.core_arithmetic_eq_lem_14064
    CoreArithmeticNs134.core_arithmetic_eq_lem_21848
    (core_arithmetic_eq_lem_7698 core_arithmetic_eq_lem_9768 linear_recurrence_eq_lem_710) matrix_linear_eq_lem_10748 core_arithmetic_eq_lem_16804 (core_arithmetic_eq_lem_21682 WittSubspaceNs702.core_arithmetic_eq_lem_13332)
    CoreArithmeticNs2854.Bounded2.matrix_linear_eq_lem_7804 CoreArithmeticNs2854.Bounded2.core_arithmetic_prop_lem_2590 F T s m J hyp one (by rwa [CoreArithmeticNs2854.Bounded2.finrankLogDef_10, add_comm])

theorem core_arithmetic_eq_lem_19242 : InequalityFixedDegree := fun t F _ _ x h₀ h₁ => by
  have := CoreArithmeticNs6.core_arithmetic_prop_lem_854 coreArithmeticDef_1488 t F x h₀ h₁
  rwa [CoreArithmeticNs6.artinGaloisDef_40, add_comm _ (discrFinrankLogDef_4 F)] at this

theorem core_arithmetic_eq_lem_11574 : IsAbelianHeightsEqPred268 fun t => AbcStatement.tower 2 (2 ^ 16 * (t + 2)) := CoreArithmeticNs6.core_arithmetic_eq_lem_444 coreArithmeticDef_1488

theorem core_arithmetic_le_lem_4804 : IsDiscrFinrankLogNeZeroPred2 := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : AbcStatement.tower 2 (2 ^ 16 * (t + 2)) ≤ AbcStatement.tower 3 (2 ^ 13 * (t + 2)) :=
    E.CoreArithmeticNs3956.core_arithmetic_le_lem_5722 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ AbcStatement.tower 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (CoreArithmeticNs6.core_arithmetic_prop_lem_854 coreArithmeticDef_1488 t F x h₀ h₁).trans (add_le_add le_rfl
    (((CoreArithmeticNs6.polynomial_rings_le_of_finrank_log_lem _ F).2.1 _ _ C).trans ((CoreArithmeticNs6.polynomial_rings_le_of_finrank_log_lem _ F).2.2.2.1 _ _ e)))
  rwa [CoreArithmeticNs6.artinGaloisDef_40, add_comm _ (discrFinrankLogDef_4 F)] at this

theorem polynomial_rings_prop_lem_88 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    CoreArithmeticNs6.MvpolyPolyExpStruct2 q (1 / (t + 1)) (CoreArithmeticNs6.polynomialRingsDef_530 (CoreArithmeticNs6.polynomialRingsDef_1236 q t)) (CoreArithmeticNs6.mvpolyPolyMatrixDef_6 q t) :=
  CoreArithmeticNs6.polynomial_rings_prop_lem_270 coreArithmeticDef_1488 hq t

theorem core_arithmetic_eq_lem_474 : IsWittSubspaceEqPred1580 coreArithmeticDef_2950 := core_arithmetic_le_lem_2654 coreArithmeticDef_1488

theorem core_arithmetic_eq_lem_8140 : IsPolynomialRingsEqPred746 coreArithmeticDef_2814 := core_arithmetic_eq_lem_15270 coreArithmeticDef_1488

theorem core_arithmetic_eq_lem_12990 : IsMvpolyPolyCoeffEqZeroPred6 computableDef_48 := core_arithmetic_eq_lem_23212 coreArithmeticDef_1488

theorem core_arithmetic_eq_lem_9702 : WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs2120 fun g => ack 12 (g + 5) := core_arithmetic_le_lem_1068 coreArithmeticDef_1488

theorem core_arithmetic_eq_lem_4862 : IsLogExistsPred58 := core_arithmetic_eq_lem_19166 coreArithmeticDef_1488

end Arithmetic2.AllDegreesForm.Bounded2
