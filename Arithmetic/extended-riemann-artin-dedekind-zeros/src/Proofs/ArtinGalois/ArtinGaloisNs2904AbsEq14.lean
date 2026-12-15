module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986.ArtinGaloisNs2904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_eq_lem_14 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
    ∀ u' : E.w.W.M.F, Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs u' → FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, ConvexMeasureConeNs2 F.X.V y → FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, ConvexMeasureConeNs14 y → ConvexMeasureConeNs2 F.X.IsAbsLePred26 y → FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' y) →
      E.S.b (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.nu_2 F.polyMatrixProdDef) + E.S.b u' (E.S.nu_2 F.polyMatrixProdDef) ≤
        E.S.b F.IsCoreArithmeticPropPred2 (E.S.nu_2 F.polyMatrixProdDef) + E.g.β * (E.Z ^ k)⁻¹ / 2 := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _ u' hu' hO _ h_le_hyp_14208
  have := E.w.artin_galois_eq_lem_1964
  have h_step_hyp_12344 : Loc F.X.V := F.X.deriv_norm_eventually_lem.1.comp (fun t => t.2.1)
  have h_step_hyp_47076 : Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) := ⟨_, convex_measure_eq_lem_3392 h_step_hyp_12344, rfl⟩
  have h_step_hyp_49612 : MatrixLinearNs1134 F.X.IsAbsLePred26 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 F.X.deriv_norm_eventually_lem
  have h_step_hyp_23190 := F.val_fld_4708
  have h_step_hyp_36928 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨h_step_hyp_23190.1, h_step_hyp_23190.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_step_hyp_23190.2.2.2.1⟩
  have h_step_hyp_1302 : ConvexMeasureConeNs14 F.IsCoreArithmeticPropPred2 := E.ℛ.coreArithmeticDef_824 F.X.IsAbsLePred26 h_step_hyp_36928 h_step_hyp_23190.2.2.2.2 h_step_hyp_49612
  have h_step_hyp_43794 : ConvexMeasureConeNs2 F.X.IsAbsLePred26 F.IsCoreArithmeticPropPred2 := E.ℛ.fix F.X.IsAbsLePred26 h_step_hyp_36928 h_step_hyp_23190.2.2.2.2 h_step_hyp_49612
  have h_zmod_hyp_30 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' F.IsCoreArithmeticPropPred2 := h_le_hyp_14208 _ h_step_hyp_1302 h_step_hyp_43794
  have h_mem_hyp_1920 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) := hO.convex_measure_eq_lem_3640
  have h_mvpoly_poly_hyp_4 : FilteredRingGrading.WittSubspacePointsNs4 u' (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) := (hO.convex_measure_eq_lem_6714 h_zmod_hyp_30 h_mem_hyp_1920).symm
  have h_eq_hyp_8354 : (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_1302.integrable_integral_eq_of_tendsto_lem, (convex_measure_eq_lem_3042 h_step_hyp_12344).integrable_integral_eq_of_tendsto_lem, add_zero]
  have hvol : E.S.convex_measure_eq_lem_7024 (E.S.nu_2 F.polyMatrixProdDef) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 F.polyMatrixProdDef F.polyMatrixProdDef).2.1
  have hs := ConvexMeasureIncNs.artin_galois_le_lem_2398 E.S hu' h_step_hyp_47076 hO.symm h_mvpoly_poly_hyp_4 h_eq_hyp_8354 _ hvol
  rw [hO.convex_measure_eq_lem_4070 h_zmod_hyp_30] at hs
  have IsConvexMeasureExistsPred82 : 0 < E.Z := by linarith [E.prop_fld_1142]
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    have := E.g.val_fld_5168
    positivity
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986.ArtinGaloisNs2904

end
