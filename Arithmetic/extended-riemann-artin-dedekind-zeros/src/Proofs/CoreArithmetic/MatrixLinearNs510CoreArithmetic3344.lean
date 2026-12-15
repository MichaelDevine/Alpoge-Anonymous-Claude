module

public import Proofs.ZetaLSeries.AnalyticZeroFreeZetaLseriesNe
public import Proofs.ZetaLSeries.MatrixLinearNs510ZetaLseriesNe
public import Proofs.ZetaLSeries.MatrixLinearNs510ZetaLseriesNePart2

@[expose] public section

namespace AnalyticZeroFree.MatrixLinearNs510

theorem core_arithmetic_prop_lem_3344 (hB : GaloisStruct8) (h_step_hyp_3308 : RiemannHypothesis) :
    IsZetaLseriesNeZeroPred := by
  intro N _ χ s hs h
  by_cases hχ : χ = 1
  · subst hχ
    exact zeta_lseries_ne_zero_lem_10 h_step_hyp_3308 N hs (h.resolve_left fun h' => h' rfl)
  · exact zeta_lseries_ne_zero_lem_8 hB hχ hs

end AnalyticZeroFree.MatrixLinearNs510
