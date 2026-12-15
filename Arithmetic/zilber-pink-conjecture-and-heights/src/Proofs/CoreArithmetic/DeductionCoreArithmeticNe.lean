import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart3
import Proofs.ConvexMeasure.DeductionNeZero114
import Proofs.ConvexMeasure.DeductionNormLe326
import Proofs.ConvexMeasure.DeductionSumMem340

namespace Deduction
namespace Core

open Complex

theorem core_arithmetic_ne_zero_lem_386 (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : IsCoreArithmeticLePred88 x n = x - n := by
  exact ConvexMeasureNs42.convex_measure_le_lem_2006 x n hn hnx

theorem core_arithmetic_eq_lem_21262 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    integralDef_8 x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  exact ConvexMeasureNs42.convex_measure_eq_lem_2766 x hx s h₀ h₁

theorem log_le_lem_800 (x : ℝ) (hx : 2 ≤ x) : integralDef_8 x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  exact ConvexMeasureNs42.convex_measure_eq_lem_5412 x hx

theorem log_eq_lem_156 (x : ℝ) (hx : 2 ≤ x) :
    integralDef_8 x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  exact ConvexMeasureNs42.log_eq_lem_186 x hx

theorem norm_le_lem_1122 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖integralDef_8 x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  exact ConvexMeasureNs42.norm_le_lem_40 x hx ρ hρ

theorem log_norm_le_of_sum_lem_4 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, integralDef_8 x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  exact ConvexMeasureNs42.log_norm_le_of_sum_lem_2 x hx

theorem norm_le_of_sum_lem_42 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, integralDef_8 x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  exact ConvexMeasureNs42.norm_le_of_sum_lem_54 x hx

end Core
end Deduction
