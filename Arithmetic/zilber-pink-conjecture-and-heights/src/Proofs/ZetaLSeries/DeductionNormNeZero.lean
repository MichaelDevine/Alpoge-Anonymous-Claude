import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.CoreArithmetic.DeductionAnalyticOrderNormPart2
import Proofs.ZetaLSeries.DeductionSumEq26
import Proofs.CoreArithmetic.DeductionNormEqZero
import Proofs.ZetaLSeries.DeductionLseriesSumMem
import Proofs.ZetaLSeries.DeductionZetaLseriesLePart2

namespace Deduction
namespace Core

open Complex

theorem norm_ne_zero_of_diff_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : IsExpNormExistsPred18 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + analyticOrderSumDef_2 F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  exact ZetaLSeriesNs40.norm_ne_zero_of_diff_lem F hF hG hz

theorem lseries_sum_mem_of_prod_lem {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, IsLseriesDiffExpExistsPred (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : GaloisCardValStruct (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, analyticOrderSumDef_2 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (logDef_58 (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  exact ZetaLSeriesNs40.lseries_sum_mem_of_prod_lem S F c m a b Q hF hsym σ t hσ

theorem log_abs_le_of_prod_lem {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, IsLseriesDiffExpExistsPred (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : GaloisCardValStruct (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, analyticOrderSumDef_2 (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  exact ZetaLSeriesNs40.log_abs_le_of_prod_lem S F c m a b Q hF hsym t

end Core
end Deduction
