module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs702

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

private lemma core_arithmetic_le_lem_5906 {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hab : b + 1 / 1000 ≤ a) :
    T ^ (-a) ≤ T ^ (-b) / 10 ^ 5 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have h_eq_hyp_6070 : (10 : ℝ) ^ 5 ≤ T ^ (a - b) := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) ^ 5 = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by linarith)
  have hsplit : T ^ (-a) = T ^ (-b) * (T ^ (a - b))⁻¹ := by
    rw [← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864]
    ring_nf
  rw [hsplit, div_eq_mul_inv]
  gcongr

theorem sum_le_lem_506 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {M P : ℕ} (hM : 1 ≤ M) (hP : 2 * P ≤ M)
    (h_step_hyp_29554 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {t : ℝ≥0} (ht : sc.T ^ 10 ≤ (t : ℝ)) {δ o' x : ℝ} (ho' : 0 ≤ o')
    (hx : 0 ≤ x) :
    (δ * Real.sqrt M + ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt M + 20 * max o' (M * sc.e) + 100 / t +
        2 * (Real.sqrt P * (x / 2 + o₁ sc + 30 / t) + M * (ConvexMeasureNs1482.tendstoDef sc 1 + 30 / t)) +
        ConvexMeasureNs1482.tendstoDef sc 3 * Real.sqrt M + 10 / t) / Real.sqrt M + 2 * ConvexMeasureNs1482.tendstoDef sc 1 ≤
      δ + 100 * o' + 2 * o₁ sc + 100 / t + x := by
  obtain ⟨val_fld_5458, -, he⟩ := hT
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_5458
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  set o := o₁ sc with h_step_hyp_18830
  set s := Real.sqrt (M : ℝ) with h_step_hyp_2560
  set p := Real.sqrt (P : ℝ) with h_step_hyp_13888
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : 1 ≤ s := by rw [h_step_hyp_2560]; exact Real.one_le_sqrt.mpr hM1
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hss : s * s = M := Real.mul_self_sqrt (by positivity)
  have hpp : p * p = P := Real.mul_self_sqrt (by positivity)
  have h_eq_hyp_5400 : 2 * (P : ℝ) ≤ M := by exact_mod_cast hP
  have h_step_hyp_40234 : s ≤ M := by nlinarith
  have hp2 : 2 * p ≤ 1.42 * s := by nlinarith
  have hps : p ≤ s := by linarith
  have h_le_hyp_1724 : 0 < o := by rw [h_step_hyp_18830, o₁, ConvexMeasureNs1482.tendstoDef]; exact Real.rpow_pos_of_pos val_fld_2864 _
  have h_ne_zero_hyp_2010 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := lt_of_lt_of_le h_ne_zero_hyp_2010 ht
  have ho : o = sc.T ^ (-(1 / 243 : ℝ)) := by rw [h_step_hyp_18830, o₁, ConvexMeasureNs1482.tendstoDef]; norm_num
  have val_fld_2826 : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [ConvexMeasureNs1482.tendstoDef]; norm_num
  have val_fld_1674 : ConvexMeasureNs1482.tendstoDef sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [ConvexMeasureNs1482.tendstoDef]; norm_num
  have val_fld_2138 : ConvexMeasureNs1482.tendstoDef sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [ConvexMeasureNs1482.tendstoDef]; norm_num
  have linear_recurrence_eq_lem_486 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ o / 10 ^ 5 := by rw [val_fld_2826, ho]; exact core_arithmetic_le_lem_5906 val_fld_5458 (by norm_num)
  have linear_recurrence_eq_lem_500 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ o / 10 ^ 5 := by rw [val_fld_1674, ho]; exact core_arithmetic_le_lem_5906 val_fld_5458 (by norm_num)
  have linear_recurrence_eq_lem_320 : ConvexMeasureNs1482.tendstoDef sc 3 ≤ o / 10 ^ 5 := by rw [val_fld_2138, ho]; exact core_arithmetic_le_lem_5906 val_fld_5458 (by norm_num)
  have h_le_hyp_3758 : M * ConvexMeasureNs1482.tendstoDef sc 1 ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
          rw [val_fld_2826]; gcongr
      _ = sc.T ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add val_fld_2864]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact core_arithmetic_le_lem_5906 val_fld_5458 (by norm_num)
  have h_le_hyp_8108 : M * sc.e ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) :=
          (mul_le_mul_of_nonneg_left he (by positivity)).trans
            (mul_le_mul_of_nonneg_right h_step_hyp_29554 (Real.rpow_nonneg val_fld_2864.le _))
      _ = sc.T ^ (-(20 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add val_fld_2864]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact core_arithmetic_le_lem_5906 val_fld_5458 (by norm_num)
  have h_step_hyp_138 : M / (t : ℝ) ≤ o / 10 ^ 5 := by
    have hti : (1 : ℝ) / t ≤ sc.T ^ (-(10 : ℝ)) := by
      have h_step_hyp_48100 : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
      rw [Real.rpow_neg val_fld_2864.le, h_step_hyp_48100, one_div]
      exact inv_anti₀ h_ne_zero_hyp_2010 ht
    calc (M : ℝ) / t = M * (1 / t) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(10 : ℝ)) := by gcongr
      _ = sc.T ^ (-(10 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add val_fld_2864]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact core_arithmetic_le_lem_5906 val_fld_5458 (by norm_num)
  have hu : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr matrix_linear_exists_lem_1318.le
  have h_le_hyp_14314 : (M : ℝ) * (t : ℝ)⁻¹ ≤ o / 10 ^ 5 := by rw [← div_eq_mul_inv]; exact h_step_hyp_138
  have f1 : (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hM1
  have f2 : p * (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hps.trans h_step_hyp_40234) hu
  have linear_recurrence_eq_lem_228 : (t : ℝ)⁻¹ ≤ s * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hs1
  have linear_recurrence_eq_lem_836 : p * x ≤ s * x := mul_le_mul_of_nonneg_right hps hx
  have linear_recurrence_eq_lem_360 : 2 * p * o ≤ 1.42 * s * o := mul_le_mul_of_nonneg_right hp2 h_le_hyp_1724.le
  have linear_recurrence_iff_lem_14 : o ≤ s * o := le_mul_of_one_le_left h_le_hyp_1724.le hs1
  have matrix_linear_eq_zero_lem_944 : o' ≤ s * o' := le_mul_of_one_le_left ho' hs1
  have core_arithmetic_eq_lem_2278 : 0 ≤ s * o' := mul_nonneg hs0.le ho'
  have g1 : ConvexMeasureNs1482.tendstoDef sc 1 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 hs0.le
  have g2 : ConvexMeasureNs1482.tendstoDef sc 2 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 hs0.le
  have coreArithmeticDef_2204 : ConvexMeasureNs1482.tendstoDef sc 3 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_320 hs0.le
  have hmax : max o' (M * sc.e) ≤ o' + o / 10 ^ 5 :=
    max_le (by linarith [h_le_hyp_1724]) (by linarith [h_le_hyp_8108])
  rw [div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at h_le_hyp_3758 g1 g2 coreArithmeticDef_2204 hmax
  linarith [h_le_hyp_3758, g1, g2, coreArithmeticDef_2204, hmax, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278, h_le_hyp_14314]

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs702
