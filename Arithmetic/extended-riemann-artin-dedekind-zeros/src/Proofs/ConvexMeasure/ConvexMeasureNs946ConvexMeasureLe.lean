module

public import Proofs.ConvexMeasure.ConvexMeasureNs212SumLePred24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_3842 {m k d : ℕ} (abs_exists_lem_270 : k + (d + 1) = m) :
    convexMeasureDef_508 m k ≤ 1 ∧ ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * convexMeasureDef_508 m k ∧
      ((4 * m + k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * (1 - convexMeasureDef_508 m k) := by
  have hm : (0 : ℝ≥0) < 5 * m := mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < m))
  have h2 : ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * convexMeasureDef_508 m k := by
    unfold convexMeasureDef_508
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hm.ne'])
    | (field_simp)
    | (rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨?_, h2, ?_⟩
  · unfold convexMeasureDef_508
    rw [div_le_one hm]
    exact_mod_cast (by omega : m - k ≤ 5 * m)
  · rw [mul_tsub, mul_one, ← h2]
    refine eq_tsub_of_add_eq ?_
    have h4 : 4 * m + k + (m - k) = 5 * m := by omega
    exact_mod_cast h4

theorem convex_measure_le_lem_2384 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ∧ 2 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 ∧ 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
  obtain ⟨val_fld_5458, -, -⟩ := hT
  have val_fld_1524 : (4 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) val_fld_5458
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) val_fld_1524
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  unfold ConvexMeasureNs1482.tendstoDef
  refine ⟨Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num), ?_, Real.rpow_nonneg val_fld_2864.le _⟩
  have hs : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith only [val_fld_1524])).2 (by linarith only [val_fld_1524])
  have h1 : (2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
    le_trans hs (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h2 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) / sc.T := by
    rw [← Real.rpow_sub_one val_fld_2864.ne']
    congr 1
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 val_fld_2864.le

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946
