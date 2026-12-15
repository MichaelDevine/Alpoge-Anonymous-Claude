module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ConvexMeasure.FieldIntegrableLe2
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq
public import Proofs.ArtinGalois.QuantitativeArtinGalois740
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772

theorem log_le_lem_478 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {y z h_step_hyp_38408 h_step_hyp_50582 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : ConvexMeasureConeNs14 (h_step_hyp_38408 ⊞₂ h_step_hyp_50582))
    (hd₁ : dist y h_step_hyp_38408 ≤ ε₁) (hd₂ : dist z h_step_hyp_50582 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.artinGaloisDef_1328 * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.artinGaloisDef_1328 * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ δ ∧ dist u (h_step_hyp_38408 ⊞₂ h_step_hyp_50582) ≤ 4 * (w.artinGaloisDef_1328 + 1) * (ε₁ + ε₂ + 5 * δ) := by
  classical
  have hm := AnalyticZeroFree.Field.ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 w.toExt
  have h_step_hyp_14068 : 0 ≤ R₁ + R₂ := by linarith
  set R : ℝ := R₁ + R₂ with h_eq_hyp_7114
  have h_lt_hyp_346 : 0 < R := by linarith
  have hq : 0 ≤ 4 * δ / R := by positivity
  have hc0 : 0 ≤ 1 - 4 * δ / R := by
    rw [sub_nonneg, div_le_one h_lt_hyp_346]; linarith
  set c : ℝ≥0 := ⟨1 - 4 * δ / R, hc0⟩ with h_step_hyp_53444
  have h_exp_le_hyp_16 : (c : ℝ) = 1 - 4 * δ / R := rfl
  have hc1 : (c : ℝ) ≤ 1 := by rw [h_exp_le_hyp_16]; linarith
  have hcR : (c : ℝ) * R₁ + c * R₂ = R - 4 * δ := by
    rw [← mul_add, h_exp_le_hyp_16, ← h_eq_hyp_7114]; field_simp
  have hB₁ : 0 ≤ B₁ := (AnalyticZeroFree.Field.Ext.sum_le_lem_770 w.toExt hy.fin).trans hy.ht
  have hB₂ : 0 ≤ B₂ := (AnalyticZeroFree.Field.Ext.sum_le_lem_770 w.toExt hz.fin).trans hz.ht
  have habs : |(c : ℝ) - ((1 : ℝ≥0) : ℝ)| = 4 * δ / R := by
    rw [h_exp_le_hyp_16, NNReal.coe_one, show 1 - 4 * δ / R - 1 = -(4 * δ / R) by ring, abs_neg, abs_of_nonneg hq]
  have hdy : dist (c • y) y ≤ 4 * δ / R * R₁ := by
    have e := CoreArithmeticNs3666.abs_eq_fld c 1 y
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist y 0 ≤ R₁ := (hy.range.abs_le_lem_2132 hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have h_norm_lt_hyp_44 : dist (c • z) z ≤ 4 * δ / R * R₂ := by
    have e := CoreArithmeticNs3666.abs_eq_fld c 1 z
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist z 0 ≤ R₂ := (hz.range.abs_le_lem_2132 hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hsum : 4 * δ / R * R₁ + 4 * δ / R * R₂ = 4 * δ := by
    rw [← mul_add, ← h_eq_hyp_7114]; field_simp
  have hy₁ := hy.smul c
  have hz₁ := hz.smul c
  have h_lt_hyp_2020 : (c : ℝ) * R₁ ≤ R₁ := mul_le_of_le_one_left (by linarith) hc1
  have h_le_hyp_12288 : (c : ℝ) * R₂ ≤ R₂ := mul_le_of_le_one_left (by linarith) hc1
  have hS1 : (c : ℝ) * R₁ + 2 * δ ≤ R + 1 := by linarith
  have hS2 : (c : ℝ) * R₂ + 2 * δ ≤ R + 1 := by linarith
  obtain ⟨y', z', f, h1, h2, h3, h4, h5, -⟩ :=
    AnalyticZeroFree.Field.ConvexMeasureReductionNs.log_prime_sum_exists_lem w.toConvexMeasureReductionNs w.val_fld_6436.box hy₁ hz₁ hδ hS1 hS2
  set x : w.W.M.F := y' ⊞₂ z' with h_step_hyp_6264
  have h_step_hyp_32508 : |y'.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
    have e := PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_2170 hm y' (c • y)
    rw [PlacedTensorLiouville.FilteredRingGrading.integral_le_lem_12, hy.mean, mul_zero, sub_zero] at e
    exact e.trans h1
  have h_norm_le_hyp_160 : |z'.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
    have e := PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_2170 hm z' (c • z)
    rw [PlacedTensorLiouville.FilteredRingGrading.integral_le_lem_12, hz.mean, mul_zero, sub_zero] at e
    exact e.trans h2
  have h_step_hyp_62116 : |x.integrable_integral_eq_of_tendsto_lem| ≤ 4 * δ := by
    rw [h_step_hyp_6264, PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_lem_1062]
    exact (abs_add_le _ _).trans (by linarith)
  have hu := AnalyticZeroFree.Field.Ext.IsRat.matrix_linear_eq_lem_3254 h3 h4
  have h_eq_hyp_5226 : (c : ℝ) * B₁ + c * B₂ ≤ B₁ + B₂ := by
    have := mul_le_of_le_one_left hB₁ hc1
    have := mul_le_of_le_one_left hB₂ hc1
    linarith
  have hu' : w.IsRat x.matrix_linear_eq_lem_3254 (R + 1) (B₁ + B₂ + w.artinGaloisDef_1328 * (R + 1) * Real.log (2 * (R + 1) / δ)) :=
    hu.mono (by linarith) (h5.trans (by linarith))
  have h_le_hyp_992 : dist x.matrix_linear_eq_lem_3254 x ≤ 4 * δ := by
    have e := PlacedTensorLiouville.FilteredRingGrading.convex_measure_le_lem_2794 hm x.matrix_linear_eq_lem_3254 x
    rw [PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_zero_lem_670 hm, dist_self, PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_zero_lem_532 hm] at e
    have hsq : dist x.matrix_linear_eq_lem_3254 x ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [e]
      have := abs_le.mp h_step_hyp_62116
      nlinarith
    nlinarith [dist_nonneg (x := x.matrix_linear_eq_lem_3254) (y := x)]
  have hdx : dist x (h_step_hyp_38408 ⊞₂ h_step_hyp_50582) ≤ ε₁ + ε₂ + 8 * δ := by
    have hb := PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_7224 y' z' h_step_hyp_38408 h_step_hyp_50582
    have t1 := dist_triangle y' (c • y) h_step_hyp_38408
    have t2 := dist_triangle (c • y) y h_step_hyp_38408
    have matrix_linear_le_lem_2088 := dist_triangle z' (c • z) h_step_hyp_50582
    have matrix_linear_lt_lem_352 := dist_triangle (c • z) z h_step_hyp_50582
    linarith
  have hε' : dist x.matrix_linear_eq_lem_3254 (h_step_hyp_38408 ⊞₂ h_step_hyp_50582) ≤ ε₁ + ε₂ + 12 * δ :=
    (dist_triangle _ x _).trans (by linarith)
  obtain ⟨u, h_mem_hyp_98, hud, mvpoly_poly_ideal_exists_lem_42⟩ :=
    AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs224.log_exists_lem_30 w hN ⟨x.matrix_linear_eq_lem_3254, hu', hε'⟩ (by linarith) hδ (by linarith)
  refine ⟨u, h_mem_hyp_98.mono le_rfl (le_of_eq (by ring)), mvpoly_poly_ideal_exists_lem_42, hud.trans ?_⟩
  have prop_fld_2202 : (1 : ℝ) ≤ w.artinGaloisDef_1328 + 1 := by linarith [w.val_fld_6436.hundred]
  have hε₁ : 0 ≤ ε₁ := (dist_nonneg).trans hd₁
  have hε₂ : 0 ≤ ε₂ := (dist_nonneg).trans hd₂
  have k := mul_le_mul_of_nonneg_right prop_fld_2202 (show 0 ≤ 3 * ε₁ + 3 * ε₂ + 8 * δ by linarith)
  nlinarith

end ArtinGaloisNs1772

end ArtinDedekindLSeries
