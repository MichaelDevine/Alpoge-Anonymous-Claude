import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.WittSubspace.DeductionWittSubspaceMemPart2
import Proofs.WittSubspace.DeductionIdealNormSum
import Proofs.WittSubspace.DeductionExpLe44
import Proofs.ZetaLSeries.DeductionPolynomialRingsNs712

namespace Deduction

theorem core_arithmetic_eq_lem_24156 : DiffNormStruct := by
  intro K _ _ c
  obtain ⟨ξ, hξ, h_step_hyp_26808, hnp, -⟩ := ZetaLSeriesNs44.diff_exp_norm_exists_lem c
  exact ⟨⟨ξ, hξ, h_step_hyp_26808, hnp⟩, ZetaLSeriesNs44.norm_le_of_diff_lem_14 c⟩

end Deduction
