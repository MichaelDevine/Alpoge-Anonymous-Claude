module

public import Proofs.ZetaLSeries.MatrixLinearNs510ZetaLseriesEq
public import Proofs.ZetaLSeries.MatrixLinearNs510ZetaLseriesEqPart2
public import Proofs.ZetaLSeries.MatrixLinearNs510ZetaLseriesNePart2

@[expose] public section

namespace AnalyticZeroFree.MatrixLinearNs510

theorem zeta_lseries_prop_lem_4 (hH : IsZetaLseriesNeZeroPred) (h_step_hyp_3308 : RiemannHypothesis) :
    IsZetaLseriesEqZeroPred := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at h1
  have hz' : χ.primitiveCharacter.LFunction s = 0 :=
    zeta_lseries_eq_zero_lem_4 χ h0 hs1 hz
  by_cases hc : χ.conductor = 1
  · have matrix_linear_le_lem_796 : χ.primitiveCharacter = 1 := DirichletCharacter.level_one' _ hc
    rw [matrix_linear_le_lem_796] at hz'
    exact zeta_lseries_eq_lem_88 h_step_hyp_3308 χ.conductor h0 h1 hz'
  · exact zeta_lseries_eq_lem_86 hH (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc
      h0 h1 hz'

end AnalyticZeroFree.MatrixLinearNs510
