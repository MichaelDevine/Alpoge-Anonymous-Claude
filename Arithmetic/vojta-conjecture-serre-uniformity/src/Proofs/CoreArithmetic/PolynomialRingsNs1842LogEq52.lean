import Proofs.CoreArithmetic.PolynomialRingsNs1842CoreArithmetic2590
import Proofs.CoreArithmetic.PointBoundsCoreArithmeticEqPart3
import Proofs.AbelianHeights.SharpFormLogHeightFinrankPart2

namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement Arithmetic2.V Arithmetic2.V.SharpForm

theorem log_eq_lem_52 :
    LogHeightDiscrFinrankStruct12 (fun n β _ => tower 3 (10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] n β + 1) ^ 5)) fun n β d L =>
      tower 3 (10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] n β + 1) ^ 5) *
        (d * (1 + Real.log d) ^ tower 3 (10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] n β + 1) ^ 5) + L) + d := by
  have frames := PointBounds.core_arithmetic_eq_lem_7970
  unfold PointBounds.IsWittSubspaceEqPred1382 at frames
  have h := abelian_heights_eq_lem_2066 core_arithmetic_eq_lem_10670.card_le_lem_860 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.linear core_arithmetic_eq_lem_14920.dependent _ _
    (log_eq_lem_164 core_arithmetic_eq_lem_17088.bounded core_arithmetic_eq_lem_136.root frames)
  beta_reduce at h
  exact h

theorem core_arithmetic_eq_lem_21400 : IsCoreArithmeticExistsPred522 ∧ IsArtinGaloisEqPred1860 ∧ IsArtinGaloisEqPred1256 :=
  linear_recurrence_prop_of_log_lem core_arithmetic_eq_lem_136 core_arithmetic_prop_lem_2590 (fun n β => tower 3 (10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] n β + 1) ^ 5))
    (fun g => by rw [polynomialRingsDef_674]) log_eq_lem_52

theorem core_arithmetic_eq_lem_21794 : IsCoreArithmeticExistsPred522 := core_arithmetic_eq_lem_21400.1

theorem core_arithmetic_eq_lem_10408 : IsArtinGaloisEqPred1860 := core_arithmetic_eq_lem_21400.2.1

theorem core_arithmetic_eq_lem_17672 : IsArtinGaloisEqPred1256 := core_arithmetic_eq_lem_21400.2.2

theorem core_arithmetic_eq_lem_15902 : SchemeSetting.BombieriLang := core_arithmetic_prop_lem_1768 core_arithmetic_eq_lem_17672

end Arithmetic2.PolynomialRingsNs1842
