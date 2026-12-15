module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.CoreArithmeticNs2848.CoreArithmeticNs3498

theorem log_sqrt_le_lem_32 {T S z M R : ℝ} (hz : 10 ^ 6 ≤ z) (h_step_hyp_3496 : z ≤ S) (hST : S ^ 40 ≤ T) (hM1 : 1 ≤ M)
    (h_step_hyp_29554 : M ≤ S * T ^ (1 / 10 : ℝ)) (hR1 : 1 ≤ R) (hRT : R ≤ T) :
    0 ≤ S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) / (1 / (4 * T * S ^ 10))))) ∧
      2 * (R + S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) / (1 / (4 * T * S ^ 10))))) + 4) ≤ 4 * T ^ 2 ∧
      2 * (R + S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) / (1 / (4 * T * S ^ 10))))) + 4) + 1 ≤ 2 * R + S ^ 11 * Real.sqrt M * Real.log T := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (1 / 40 : ℝ) := ⟨_, rfl⟩
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have val_fld_5822 : 1 ≤ T := le_trans (one_le_pow₀ hS1) hST
  have val_fld_2864 : 0 < T := by linarith
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h_le_hyp_8804 : u ^ 40 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_step_hyp_48100 : T ^ (1 / 10 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_eq_hyp_2270 : S ^ 40 ≤ u ^ 40 := by rw [h_le_hyp_8804]; exact hST
  have h_mvpoly_poly_hyp_42 : S ≤ u := (pow_le_pow_iff_left₀ hS0.le hu0 (by norm_num)).mp h_eq_hyp_2270
  have hu1 : 1 ≤ u := by linarith
  have h_le_hyp_13276 : 1 ≤ Real.log u := by
    by_contra H
    push_neg at H
    have h1 := Real.exp_lt_exp.mpr H
    rw [Real.exp_log (by linarith)] at h1
    linarith [Real.exp_one_lt_d9]
  have h_ne_zero_hyp_256 : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos (show 0 < u by linarith)]
  have h_log_height_hyp_12 : Real.log T = 40 * Real.log u := by
    rw [← h_le_hyp_8804, Real.log_pow]; push_cast; ring
  have h_le_hyp_7104 : M ≤ S * u ^ 4 := by rw [← h_step_hyp_48100]; exact h_step_hyp_29554
  have h_eq_hyp_192 : M ≤ (u ^ 3) ^ 2 := by
    calc M ≤ S * u ^ 4 := h_le_hyp_7104
      _ ≤ u * u ^ 4 := by gcongr
      _ = u ^ 5 := by ring
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
      _ = (u ^ 3) ^ 2 := by ring
  have h_step_hyp_40234 : Real.sqrt M ≤ u ^ 3 := by
    have h1 := Real.sqrt_le_sqrt h_eq_hyp_192
    rwa [Real.sqrt_sq (by positivity)] at h1
  have h_sqrt_le_hyp_82 : 1 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h1
  have log_height_finrank_log_le_lem_8 : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt (by linarith)
  have h_eq_zero_hyp_76 : 1000 ≤ Real.sqrt z := by
    have h1 : Real.sqrt ((1000 : ℝ) ^ 2) ≤ Real.sqrt z := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have h_step_hyp_33288 : Real.sqrt z ≤ S / 1000 := by nlinarith
  have h_le_hyp_13608 : Real.sqrt 3 ≤ 2 := by
    have h1 : Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hr : Real.sqrt (3 * z * M) = Real.sqrt 3 * Real.sqrt z * Real.sqrt M := by
    rw [Real.sqrt_mul (by positivity) M, Real.sqrt_mul (by norm_num) z]
  have h_card_le_hyp_374 : Real.sqrt (3 * z * M) ≤ 2 * (S / 1000) * Real.sqrt M := by
    rw [hr]; gcongr
  have hr1 : 1 ≤ Real.sqrt (3 * z * M) := by
    have h1 : Real.sqrt 1 ≤ Real.sqrt (3 * z * M) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_one] at h1
  have h_le_hyp_10134 : Real.sqrt (3 * z * M) ≤ u ^ 4 := by
    calc Real.sqrt (3 * z * M) ≤ 2 * (S / 1000) * Real.sqrt M := h_card_le_hyp_374
      _ ≤ u * u ^ 3 := mul_le_mul (by linarith) h_step_hyp_40234 (by positivity) hu0
      _ = u ^ 4 := by ring
  have hrS : S ^ 10 * (20 * Real.sqrt (3 * z * M)) ≤ S ^ 11 * Real.sqrt M / 25 := by
    calc S ^ 10 * (20 * Real.sqrt (3 * z * M)) ≤ S ^ 10 * (20 * (2 * (S / 1000) * Real.sqrt M)) := by gcongr
      _ = S ^ 11 * Real.sqrt M / 25 := by ring
  have h_sum_mem_hyp_72 : Real.sqrt (3 * z * M) / (1 / (4 * T * S ^ 10)) = Real.sqrt (3 * z * M) * (4 * T * S ^ 10) := by
    rw [one_div, div_inv_eq_mul]
  rw [h_sum_mem_hyp_72]
  have schemes_curves_mem_lem_272 : 1 ≤ 4 * T * S ^ 10 := by
    have h1 : 1 ≤ S ^ 10 := one_le_pow₀ hS1
    nlinarith
  have hA1 : 1 ≤ Real.sqrt (3 * z * M) * (4 * T * S ^ 10) := one_le_mul_of_one_le_of_one_le hr1 schemes_curves_mem_lem_272
  have h_not_hyp_8 : Real.sqrt (3 * z * M) * (4 * T * S ^ 10) ≤ u ^ 80 := by
    have h4 : (4 : ℝ) ≤ u ^ 26 := le_trans (by linarith) (le_self_pow₀ hu1 (by norm_num))
    calc Real.sqrt (3 * z * M) * (4 * T * S ^ 10) ≤ u ^ 4 * (4 * u ^ 40 * u ^ 10) := by
          rw [h_le_hyp_8804]; gcongr
      _ = 4 * u ^ 54 := by ring
      _ ≤ u ^ 26 * u ^ 54 := by gcongr
      _ = u ^ 80 := by ring
  have h_le_hyp_4022 : 0 ≤ Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10)) := Real.log_nonneg hA1
  have h_log_hyp_158 : Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10)) ≤ 80 * Real.log u := by
    have h1 := Real.log_le_log (by linarith) h_not_hyp_8
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hX1 : S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10)))) ≤
      81 / 25 * (S ^ 11 * Real.sqrt M * Real.log u) := by
    calc S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10)))) =
          (S ^ 10 * (20 * Real.sqrt (3 * z * M))) * (1 + Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10))) := by
          ring
      _ ≤ (S ^ 11 * Real.sqrt M / 25) * (81 * Real.log u) :=
          mul_le_mul hrS (by linarith) (by linarith) (by positivity)
      _ = 81 / 25 * (S ^ 11 * Real.sqrt M * Real.log u) := by ring
  have val_fld_3716 : 1 ≤ S ^ 11 * Real.sqrt M * Real.log u :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS1) h_sqrt_le_hyp_82) h_le_hyp_13276
  have h_le_hyp_8298 : S ^ 11 * Real.sqrt M * Real.log u ≤ u ^ 15 := by
    calc S ^ 11 * Real.sqrt M * Real.log u ≤ u ^ 11 * u ^ 3 * u :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ hS0.le h_mvpoly_poly_hyp_42 11) h_step_hyp_40234 (by positivity) (by positivity)) h_ne_zero_hyp_256
            (by linarith) (by positivity)
      _ = u ^ 15 := by ring
  have h_le_hyp_12666 : 10 * u ^ 15 ≤ T ^ 2 := by
    have h_step_hyp_5170 : (10 : ℝ) ≤ u ^ 65 := le_trans (by linarith) (le_self_pow₀ hu1 (by norm_num))
    rw [← h_le_hyp_8804]
    calc 10 * u ^ 15 ≤ u ^ 65 * u ^ 15 := by gcongr
      _ = (u ^ 40) ^ 2 := by ring
  have h_le_hyp_13692 : 100 ≤ T := le_trans (by linarith) (le_trans (le_self_pow₀ hS1 (by norm_num)) hST)
  have h_step_hyp_26376 : 4 * T + 8 ≤ T ^ 2 := by nlinarith
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith)), ?_, ?_⟩
  · linarith [hX1, h_le_hyp_8298, h_le_hyp_12666, h_step_hyp_26376, hRT]
  · rw [h_log_height_hyp_12]
    linarith [hX1, val_fld_3716]

end ArtinDedekindLSeries.ConvexMeasureNs1448.CoreArithmeticNs2848.CoreArithmeticNs3498

end
