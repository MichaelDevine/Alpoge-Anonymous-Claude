module
public import Proofs.AbelianHeights.CorollariesMatrixZmodZmod
public import Proofs.ZetaLSeries.CombinatoricsGraphNs40MatrixMatrixIff

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane

theorem core_arithmetic_eq_lem_15050 : IsAbelianHeightsNeZeroPred12 := by
  intro τ μ L hμ h₁ h₂
  have hL : L = ZetaLSeriesNs34.CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ := by
    obtain ⟨ω₁, ω₂, h⟩ := L
    simp only at h₁ h₂
    subst h₁ h₂
    simp only [ZetaLSeriesNs34.CombinatoricsGraphNs40.IsMatrixMatrixIffPred, PeriodPair.mk.injEq, and_true]
    ring
  subst hL
  exact ⟨ZetaLSeriesNs34.CombinatoricsGraphNs40.zeta_lseries_eq_lem_62 τ μ hμ,
    ZetaLSeriesNs34.CombinatoricsGraphNs40.zeta_lseries_eq_lem_48 τ μ hμ⟩

end Corollaries
