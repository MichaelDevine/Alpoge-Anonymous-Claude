import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.WittSubspace.DeductionWittSubspaceMemPart2
import Proofs.WittSubspace.DeductionIdealNormSum
import Proofs.WittSubspace.DeductionExpLe44
import Proofs.WittSubspace.DeductionWittSubspaceEqPart2

namespace Deduction

theorem core_arithmetic_eq_lem_4012 : DiffExpNormStruct := by
  intro K _ _ c ξ hξ h_step_hyp_26808
  obtain ⟨h_poly_hyp_58, h_step_hyp_19986, h_step_hyp_60398, -, -, ⟨C, hC⟩, -⟩ := ZetaLSeriesNs44.diff_exp_norm_exists_lem c
  have h : ξ = h_poly_hyp_58 := ZetaLSeriesNs44.witt_subspace_eq_of_diff_lem hξ h_step_hyp_19986 fun s hs ↦ by rw [h_step_hyp_26808 s hs, h_step_hyp_60398 s hs]
  exact ⟨C, fun s ↦ h ▸ hC s⟩

end Deduction
