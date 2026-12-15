module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3496

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ]

theorem core_arithmetic_le_lem_4434 {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} (hR : 0 ≤ R) (ho : 0 ≤ o) (h : WittSubspaceNs42 y R D o) :
    coreArithmeticDef_414 y ≤ R + o := by
  classical
  by_cases hX : ∃ X : towerBound → Γ, MatrixLinearNs1134 X
  · obtain ⟨X, h_det_hyp_82⟩ := hX
    obtain ⟨y', hy', hd⟩ := h X h_det_hyp_82
    have hn : norm_integral_eq_of_measurable_lem y' ≤ R := core_arithmetic_le_lem_4690 w hR hy'
    have ht : norm_integral_eq_of_measurable_lem (y.Y X) ≤ dist (y.Y X) y' + norm_integral_eq_of_measurable_lem y' := dist_triangle _ _ _
    rw [matrix_linear_exists_lem_1344 y X h_det_hyp_82]
    rw [dist_comm] at hd
    linarith
  · have h0 : coreArithmeticDef_414 y = 0 := by
      unfold coreArithmeticDef_414
      exact dite_eq_right_iff.mpr fun h' => absurd h' hX
    rw [h0]
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3496
