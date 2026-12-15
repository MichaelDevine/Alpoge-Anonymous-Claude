module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart69

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.ConvexMeasureNs1684

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs3666

theorem convex_measure_le_lem_938 {A : MatrixLinearNs110} {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) :
    ConvexMeasureNs826.matrixLinearDef_900 (z.step 1) + 1 - ConvexMeasureNs826.matrixLinearDef_900 (z.step 0) ≤ norm_integral_eq_of_measurable_lem z ^ 2 := by
  classical
  obtain ⟨hc, -, -⟩ := hz
  have zmodDef_48 : ∀ S : A.M.Sub Unit, PlacedTensorLiouville.val S = ConvexMeasureNs826.matrixLinearDef_900 S := fun S => ConvexMeasureNs826.convex_measure_eq_lem_1920 S
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := by
    rw [PlacedTensorLiouville.mass_2, zmodDef_48, ConvexMeasureNs328.card_eq_lem_38 A Unit]
    simp
  have h1 : ConvexMeasureNs826.matrixLinearDef_900 (z.step 1) = z.schemes_curves_eq_lem_2.real (Set.Ici 1) := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1800, zmodDef_48]
  have h0 : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - ConvexMeasureNs826.matrixLinearDef_900 (z.step 0) = z.schemes_curves_eq_lem_2.real (Set.Iio (-1 + ε)) := by
    intro ε hε hε'
    have hce : ⌈(-1 + ε : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [FilteredRingGrading.integrable_integral_lt_lem_4, h_sum_hyp_258, hc (-1 + ε), hce, Int.cast_zero, zmodDef_48]
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.schemes_curves_eq_lem_2 := (FilteredRingGrading.measurable_prod_mem_lem z).integrable_sq
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      z.schemes_curves_eq_lem_2.real (Set.Ici 1) + (1 - ε) ^ 2 * z.schemes_curves_eq_lem_2.real (Set.Iio (-1 + ε)) ≤ norm_integral_eq_of_measurable_lem z ^ 2 := by
    intro ε hε hε'
    rw [FilteredRingGrading.integral_eq_lem_364]
    have hI1 : MeasureTheory.Integrable ((Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)) z.schemes_curves_eq_lem_2 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (-1 + ε)).indicator (1 : ℝ → ℝ)) z.schemes_curves_eq_lem_2 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [← MeasureTheory.integral_indicator_one measurableSet_Ici,
      ← MeasureTheory.integral_indicator_one measurableSet_Iio, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hI1 (hI2.const_mul _)]
    refine MeasureTheory.integral_mono (hI1.add (hI2.const_mul _)) hsq fun a => ?_
    simp only [Set.indicator, Pi.one_apply, Set.mem_Ici, Set.mem_Iio]
    split_ifs with ha hb hb
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg a]
  have hB : 0 ≤ 1 - ConvexMeasureNs826.matrixLinearDef_900 (z.step 0) := by
    rw [h0 (1 / 2) (by norm_num) (by norm_num)]
    exact MeasureTheory.measureReal_nonneg
  rw [h1]
  set B := 1 - ConvexMeasureNs826.matrixLinearDef_900 (z.step 0) with h_step_hyp_21066
  by_contra hlt
  push Not at hlt
  set δ := z.schemes_curves_eq_lem_2.real (Set.Ici 1) + B - norm_integral_eq_of_measurable_lem z ^ 2 with hδ
  have prop_fld_1244 : 0 < δ := by
    rw [hδ]
    linarith
  set ε := min (1 / 2 : ℝ) (δ / (4 * (B + 1))) with h_step_hyp_16728
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos prop_fld_1244 (by linarith))
  have prop_fld_734 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h_le_hyp_13180 : ε * (B + 1) ≤ δ / 4 := by
    have := min_le_right (1 / 2 : ℝ) (δ / (4 * (B + 1)))
    rw [← h_step_hyp_16728] at this
    calc ε * (B + 1) ≤ δ / (4 * (B + 1)) * (B + 1) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = δ / 4 := by field_simp
  have hk := key ε hε0 prop_fld_734
  rw [← h0 ε hε0 prop_fld_734] at hk
  have h_eq_hyp_5644 : (1 - 2 * ε) * B ≤ (1 - ε) ^ 2 * B := by nlinarith [mul_nonneg (sq_nonneg ε) hB]
  nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.ConvexMeasureNs1684
