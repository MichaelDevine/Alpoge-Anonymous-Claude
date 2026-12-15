module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs20Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.ConvexMeasureNs110LatticeConvexMeasureLatticePart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs3924

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_prop_lem_2512 {Γ : Type} [Fintype Γ] (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) {t : ℝ≥0} (ht : 0 < t)
    (R₀ : ℕ) :
    ∃ c : ConvexMeasureNs2026.ConvexMeasureNs20 w.A.M, c.z = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ (t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ∧
      ∀ y : w.A.M.F, ConvexMeasureConeNs2 X y → ∀ R : ℕ, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) := by
  obtain ⟨B, hB⟩ := MatrixLinearNs1134.matrix_linear_eq_lem_10900 hX
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    have := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.toConvexMeasureNs210) B
    rwa [hB.top] at this
  have h_step_hyp_8450 : (t⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero ht.ne'
  obtain ⟨c, -, hcz, h_witt_le_hyp⟩ := ConvexMeasureNs2026.convex_measure_eq_lem_7418 h_eq_hyp_3362 h_step_hyp_8450 0 R₀
  refine ⟨c, ?_, ?_⟩
  · rw [hcz, inv_inv, FilteredRingGrading.convex_measure_eq_lem_2798]
  · intro y hy R
    have h_step_hyp_17542 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) y := by
      have := WittSubspaceNs122.convex_measure_eq_lem_4804 (W := w.A.toConvexMeasureNs210) (ConvexMeasureConeNs2.on hy (B := B) hB.ge)
      rwa [hB.top] at this
    have hyc : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' y := fun a => h_witt_le_hyp _ (h_step_hyp_17542 a)
    have h_step_hyp_46168 : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (t • y) := c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 hyc t
    have hst : ConvexMeasureNs110.ConvexMeasureLatticeNs2 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) (t • y) := by
      intro a
      simp only [ConvexMeasureNs2026.convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    exact hst.polynomial_rings_prop_lem_2038 c.matrix_linear_eq_lem_3368 h_step_hyp_46168

end ArtinDedekindLSeries.CoreArithmeticNs3924
