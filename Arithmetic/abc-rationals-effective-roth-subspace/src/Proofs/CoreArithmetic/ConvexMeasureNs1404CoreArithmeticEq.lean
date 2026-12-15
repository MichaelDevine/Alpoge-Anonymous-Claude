import Proofs.CoreArithmetic.ConvexMeasureNs1404CoreArithmetic1256
import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpEqIntegrable

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
open PlacedTensorLiouville

theorem core_arithmetic_eq_lem_9686 : IsAbsIntegralLePred = 3 := by
  have h := PlacedTensorLiouville.integral_eq_lem_214 2
  norm_num [Nat.doubleFactorial] at h
  simpa [PlacedTensorLiouville.IsAbsIntegralLePred] using h

theorem core_arithmetic_le_lem_2808 : (3 + 4 * √IsAbsIntegralLePred) * Real.pi ≤ 2000 := by
  rw [core_arithmetic_eq_lem_9686]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

theorem core_arithmetic_eq_lem_5412 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) : d.IsLogLePred30 2000 :=
  core_arithmetic_prop_lem_1256 d core_arithmetic_le_lem_2808 (by norm_num)

end ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
