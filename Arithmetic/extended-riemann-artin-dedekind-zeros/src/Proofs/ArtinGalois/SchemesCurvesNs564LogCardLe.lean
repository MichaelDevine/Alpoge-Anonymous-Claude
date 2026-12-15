module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564LogHeightLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs318AbsMem8
public import Proofs.ArtinGalois.ArtinGaloisNs816ArtinGalois2154
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962CombinatoricsGraphIff
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_card_le_lem_266 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : towerBound → Γ) (s : ℝ≥0),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → Real.log (Fintype.card Γ) ≤ E.Z ^ κ → s ≤ 1 →
      (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q i)) → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → MatrixLinearNs1134 (fun ω => ((fun i => X i ω), V ω)) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) ≤
        ∑ i, sumDef_566 m (c i) + s * Real.log (Fintype.card Γ) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hmono⟩ := card_le_lem_710 (L := L) κ k
  refine ⟨k', c, ?_⟩
  intro E hE ι _ _ m r b c' q _ X Γ _ V s hι hr h_step_hyp_57636 _hs hb hc h_mem_hyp_2456 h_step_hyp_57970 htop hU
  classical
  set MatrixLinearNs312 : towerBound → ∀ i, convexMeasureDef_696 E.w.D (q i) := fun o i => X i o with h_step_hyp_11428
  set A := E.artinGaloisDef_332 b q X with hA
  set C := E.artinGaloisDef_332 c' q X with hC
  set F := IsMvpolyPolyIdealEqZeroPred12 E.w.W V with hF
  have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU
  have h_eq_hyp_1326 := hmono E hE m r b c' q X hι hr hb hc h_mem_hyp_2456 h_step_hyp_57970 htop matrix_eq_zero_lem_168
  have h_step_hyp_10226 := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_4472 hU
  have h_step_hyp_26658 := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.mvpoly_poly_val_le_lem hU
  have h_step_hyp_12344 : PlacedTensorLiouville.MatrixLinearNs370.Loc V := (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU).1
  have h_step_hyp_38152 : ∀ i, MatrixLinearNs1134 (X i) := fun i => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X)).1 matrix_eq_zero_lem_168).1 i
  have h_step_hyp_36928 : ∀ {a : ConvexMeasureNs884 L} {qq : ℕ}, E.ArtinGaloisNs1154 m a qq → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hf.2.2.2.1⟩
  have h_step_hyp_17556 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 MatrixLinearNs312 A := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (h_step_hyp_36928 (hb i)) (hb i).2.2.2.2 (h_step_hyp_38152 i)).mono (fun o o' h => congrFun h i)
  have h_eq_hyp_664 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 MatrixLinearNs312 C := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (h_step_hyp_36928 (hc i)) (hc i).2.2.2.2 (h_step_hyp_38152 i)).mono (fun o o' h => congrFun h i)
  have h_mem_hyp_2742 : ConvexMeasureConeNs14 A := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun i _ =>
    E.ℛ.coreArithmeticDef_824 (X i) (h_step_hyp_36928 (hb i)) (hb i).2.2.2.2 (h_step_hyp_38152 i)
  have h_ne_zero_hyp_828 : ConvexMeasureConeNs14 C := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun i _ =>
    E.ℛ.coreArithmeticDef_824 (X i) (h_step_hyp_36928 (hc i)) (hc i).2.2.2.2 (h_step_hyp_38152 i)
  have h_step_hyp_12098 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 V F := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_6708 h_step_hyp_12344
  have h_step_hyp_16914 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs F := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 h_step_hyp_12344
  have h_eq_hyp_7876 : ConvexMeasureConeNs14 F := h_step_hyp_16914.coreArithmeticDef_824
  have h_step_hyp_30198 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (s • F) := h_step_hyp_16914.smul s
  obtain ⟨u1, hu1, h_le_hyp_1830, h_step_hyp_18532, h_step_hyp_41250⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_10226 (1 : ℝ≥0)
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, h_step_hyp_43854, h_step_hyp_33506, h_step_hyp_23986⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_10226 s
  simp only [one_smul] at h_le_hyp_1830 h_step_hyp_18532 h_step_hyp_41250
  have h_step_hyp_33974 : FilteredRingGrading.WittSubspacePointsNs4 F u1 A := h_step_hyp_41250 A h_mem_hyp_2742 h_step_hyp_17556
  have h_step_hyp_33346 : FilteredRingGrading.WittSubspacePointsNs4 F u1 C := h_step_hyp_41250 C h_ne_zero_hyp_828 h_eq_hyp_664
  have h_step_hyp_8562 : FilteredRingGrading.WittSubspacePointsNs4 F u1 (s • F) := h_le_hyp_1830.convex_measure_eq_lem_3316 h_le_hyp_1830.convex_measure_eq_lem_3640 s
  have h_step_hyp_32632 : FilteredRingGrading.WittSubspacePointsNs4 (s • F) core_arithmetic_eq_lem_20322 A := h_step_hyp_23986 A h_mem_hyp_2742 h_step_hyp_17556
  have h_step_hyp_57282 : FilteredRingGrading.WittSubspacePointsNs4 (s • F) core_arithmetic_eq_lem_20322 C := h_step_hyp_23986 C h_ne_zero_hyp_828 h_eq_hyp_664
  have h_step_hyp_17500 : FilteredRingGrading.WittSubspacePointsNs4 (s • F) core_arithmetic_eq_lem_20322 F := h_step_hyp_33506 F h_step_hyp_12098
  have h_eq_hyp_1690 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 E.S h_step_hyp_16914 hu1 h_le_hyp_1830 h_step_hyp_33974
  have h_eq_hyp_8318 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 E.S h_step_hyp_16914 hu1 h_le_hyp_1830 h_step_hyp_33346
  have h_eq_hyp_7998 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 E.S h_step_hyp_16914 hu1 h_le_hyp_1830 h_step_hyp_8562
  have h_eq_hyp_3766 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 E.S h_step_hyp_30198 hu2 h_step_hyp_43854 h_step_hyp_32632
  have h_eq_hyp_5478 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 E.S h_step_hyp_30198 hu2 h_step_hyp_43854 h_step_hyp_57282
  have h_eq_hyp_4260 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 E.S h_step_hyp_30198 hu2 h_step_hyp_43854 h_step_hyp_17500
  have h_step_hyp_37896 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_prop_lem_1314 E.S h_step_hyp_16914 hu1 h_le_hyp_1830
  have h_step_hyp_5546 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_prop_lem_1314 E.S h_step_hyp_30198 hu2 h_step_hyp_43854
  have hz : ∀ {Y : E.w.W.M.F}, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 MatrixLinearNs312 Y → ConvexMeasureConeNs14 Y → tensorLiouvilleDef_126 Y F = 0 := by
    intro Y hY h_eq_zero_hyp_34
    have h2 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.artin_galois_eq_lem_8884 E.w.toConvexMeasureReductionNs h_step_hyp_26658 (a := Y) (a' := 0) (b := 0) (b' := F)
      ⟨hY, h_eq_zero_hyp_34⟩ (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs MatrixLinearNs312)
      (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs V) ⟨h_step_hyp_12098, h_eq_hyp_7876⟩
    simpa using h2
  have hH : norm_integral_eq_of_measurable_lem F ^ 2 = Real.log (Fintype.card Γ) := by
    rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5852 h_step_hyp_12344, PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.H (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU)]
  have coreArithmeticDef_2748 : tensorLiouvilleDef_126 (E.S.zmodZmodDef C) (E.S.zmodZmodDef F) = 0 := by rw [h_eq_hyp_8318.2.1]; exact hz h_eq_hyp_664 h_ne_zero_hyp_828
  have artinGaloisDef_92 : tensorLiouvilleDef_126 (E.S.zmodZmodDef A) (E.S.zmodZmodDef (s • F)) = 0 := by
    rw [h_eq_hyp_3766.2.1, CoreArithmeticNs3666.convex_measure_eq_lem_5064, hz h_step_hyp_17556 h_mem_hyp_2742, mul_zero]
  have cont_deriv_norm_eq_lem_4 : tensorLiouvilleDef_126 (E.S.zmodZmodDef F) (E.S.zmodZmodDef (s • F)) = s * Real.log (Fintype.card Γ) := by
    rw [h_eq_hyp_4260.2.1, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, hH]
  have e1 : tensorLiouvilleDef_126 (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef F) (E.S.zmodZmodDef C ⊞₂ E.S.zmodZmodDef (s • F)) =
      tensorLiouvilleDef_126 (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef F) (E.S.zmodZmodDef C) + tensorLiouvilleDef_126 (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef F) (E.S.zmodZmodDef (s • F)) :=
    h_step_hyp_5546.convex_measure_le_lem_3684 h_eq_hyp_5478.1 (h_step_hyp_5546.convex_measure_eq_lem_6714 h_eq_hyp_3766.1 h_eq_hyp_4260.1)
  have e2 : tensorLiouvilleDef_126 (E.S.zmodZmodDef C) (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef F) = tensorLiouvilleDef_126 (E.S.zmodZmodDef C) (E.S.zmodZmodDef A) + tensorLiouvilleDef_126 (E.S.zmodZmodDef C) (E.S.zmodZmodDef F) :=
    h_step_hyp_37896.convex_measure_le_lem_3684 h_eq_hyp_1690.1 h_eq_hyp_8318.1
  have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (s • F)) (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef F) =
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (s • F)) (E.S.zmodZmodDef A) + tensorLiouvilleDef_126 (E.S.zmodZmodDef (s • F)) (E.S.zmodZmodDef F) :=
    h_step_hyp_37896.convex_measure_le_lem_3684 h_eq_hyp_1690.1 h_eq_hyp_7998.1
  rw [h_eq_hyp_1690.2.2, h_eq_hyp_5478.2.2, e1, CoreArithmeticNs3666.convex_measure_eq_lem_500 (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef F) (E.S.zmodZmodDef C), e2,
    CoreArithmeticNs3666.convex_measure_eq_lem_500 (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef F) (E.S.zmodZmodDef (s • F)), matrix_linear_eq_lem_9940, CoreArithmeticNs3666.convex_measure_eq_lem_500 (E.S.zmodZmodDef C) (E.S.zmodZmodDef A),
    CoreArithmeticNs3666.convex_measure_eq_lem_500 (E.S.zmodZmodDef (s • F)) (E.S.zmodZmodDef A), CoreArithmeticNs3666.convex_measure_eq_lem_500 (E.S.zmodZmodDef (s • F)) (E.S.zmodZmodDef F), coreArithmeticDef_2748, artinGaloisDef_92, cont_deriv_norm_eq_lem_4]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
