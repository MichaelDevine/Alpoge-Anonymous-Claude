module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticNs3832
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs464
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}
  (S : ConvexMeasureIncNs h c p)

theorem core_arithmetic_eq_lem_19906 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, Quantitative.CoreArithmeticNs3832 h u' ∧ FilteredRingGrading.ConvexMeasureShiftNs (t • IsMvpolyPolyIdealEqZeroPred12 h.W Z) u' ∧
      (∀ y : h.W.M.F, ConvexMeasureConeNs2 Z y → FilteredRingGrading.WittSubspacePointsNs4 (t • IsMvpolyPolyIdealEqZeroPred12 h.W Z) u' y) ∧
      ∀ y : h.W.M.F, ConvexMeasureConeNs14 y → ConvexMeasureConeNs2 Z' y → FilteredRingGrading.WittSubspacePointsNs4 (t • IsMvpolyPolyIdealEqZeroPred12 h.W Z) u' y := by
  haveI : h.W.IsDense := h.artin_galois_eq_lem_1964
  obtain ⟨MatrixLinearNs2220, hIs, zmodZmodDef_144⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 IsConvexMeasureExistsPred82.computable_eq_lem_10 IsConvexMeasureExistsPred82.mvpoly_poly_val_le_lem
  have htop : MatrixLinearNs2220.top h.W = IsMvpolyPolyIdealEqZeroPred12 h.W Z := WittSubspaceNs122.Is.top (W := h.W) hIs
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 h.W Z) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 h.W) := by
    rw [← htop]
    exact WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := h.W) MatrixLinearNs2220
  refine ⟨t • MatrixLinearNs2220.mvpoly_poly_eq_lem_14 h.W, (AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_6630 MatrixLinearNs2220).smul t, h_eq_hyp_3362.smul t, ?_, ?_⟩
  · intro y hy
    have hk : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 h.W Z) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 h.W) y := by
      rw [← htop]
      exact WittSubspaceNs122.convex_measure_eq_lem_4804 (W := h.W) (ConvexMeasureConeNs2.on hy (le_of_eq hIs.symm))
    exact h_eq_hyp_3362.convex_measure_eq_lem_2440 hk t
  · intro y _ hy
    have hk : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 h.W Z) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 h.W) y := by
      rw [← htop]
      exact WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (W := h.W) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (W := h.W) hy zmodZmodDef_144)
    exact h_eq_hyp_3362.convex_measure_eq_lem_2440 hk t

end ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs464
