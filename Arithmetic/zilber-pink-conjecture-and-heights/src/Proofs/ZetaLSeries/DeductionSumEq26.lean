import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ConvexMeasure.DeductionTendstoEq378
import Proofs.ConvexMeasure.DeductionConvexMeasureEq


namespace Deduction
namespace Core

open Complex

theorem has_sum_eq_lem_26 (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (digamma z + (Real.eulerMascheroniConstant : ℂ)) := by
  exact ConvexMeasureNs46.has_sum_eq_lem_4 z hz

theorem log_abs_le_lem_50 (σ t : ℝ) (h₂ : 2 ≤ σ) (h₃ : σ ≤ 3) :
    (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re ≤ Real.log (|t| + 2) / 2 := by
  exact ConvexMeasureNs46.log_abs_le_lem_48 σ t h₂ h₃

end Core
end Deduction
