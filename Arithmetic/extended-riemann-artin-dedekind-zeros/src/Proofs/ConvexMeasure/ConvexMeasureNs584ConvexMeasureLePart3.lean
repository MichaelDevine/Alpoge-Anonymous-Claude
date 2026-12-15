module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_le_lem_1722 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {M t : ℝ} (hM₁ : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (ht : sc.T ≤ t) :
    2 / t + 2 * AnalyticZeroFree.artinGaloisDef_72 (M * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 8 := by
  set T := sc.T with h_step_hyp_60652
  have h_le_hyp_13692 : (100 : ℝ) ≤ T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h_step_hyp_29554 : M ≤ T ^ (1 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_le_hyp_8702 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg prop_fld_1538 (Real.rpow_nonneg val_fld_2864.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_hyp_29554 (Real.rpow_nonneg val_fld_2864.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
  have complex_analytic_lt_lem_12 : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul val_fld_2864.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hh : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_cont_hyp_180 : M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-9 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul hτ hh (Real.rpow_nonneg val_fld_2864.le _) (Real.rpow_nonneg val_fld_2864.le _)
      _ = T ^ (-8 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul val_fld_2864.le]; norm_num
  have hk : AnalyticZeroFree.artinGaloisDef_72 (M * T ^ (-10 : ℝ)) (T ^ (1 / 2000 : ℝ)) ≤ 2 * T ^ (-3 : ℝ) := by
    unfold AnalyticZeroFree.artinGaloisDef_72
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4)
          + M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ))
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have htT : 2 / t ≤ 2 / T := div_le_div_of_nonneg_left (by norm_num) val_fld_2864 ht
  have hs : (3 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; rw [Real.le_sqrt (by norm_num) val_fld_2864.le]; linarith
  have hfin : 3 * T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := by
    calc 3 * T ^ (-1 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg val_fld_2864.le _)
      _ = T ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 8 = T ^ (-((1 / 3 : ℝ) ^ 8)) := rfl
  rw [h_sum_hyp_8]
  have : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  nlinarith [hk, h3, htT, hfin, this]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584
