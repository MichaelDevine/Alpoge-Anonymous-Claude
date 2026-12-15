module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs3320

theorem core_arithmetic_prop_of_log_lem_22 {T h Θ N z D ε S C : ℝ} {n M c c₀ : ℕ} (hc : 20000 ≤ c) (hc₀ : 2 * c₀ + 1 ≤ c)
    (hT : (100 : ℝ) ^ c ≤ T) (hΘ : 100 ≤ Θ) (prop_fld_1586 : Θ ^ c ≤ T) (hh : T ^ c ≤ h)
    (hN1 : 1 ≤ N) (h_step_hyp_44056 : N ≤ T ^ (1 / 2000 : ℝ)) (hM1 : 1 ≤ (M : ℝ)) (hM : (M : ℝ) ≤ Θ)
    (matrix_linear_eq_lem_13028 : Real.log 2 ≤ z) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (prop_fld_2202 : c * Real.log (h * T) ≤ n) (hD : 0 ≤ D) (h_eq_hyp_3928 : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hS : 0 ≤ S) (hSM : S ≤ M * n) (hC : 70 ≤ C) :
    (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z)
        ≤ (h * T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) +
        T ^ 6 * Real.log ((h * T) ^ 2) ≤ N * D - N * h * S * z + C * h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1) := by
  have hc0 : (20000 : ℝ) ≤ c := by exact_mod_cast hc
  have h_le_hyp_11280 : (100 : ℝ) ^ (20000 : ℕ) ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) h_le_hyp_11280
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one val_fld_5822
  set s : ℝ := T ^ ((20000 : ℝ)⁻¹) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg val_fld_2864.le _
  have h_sum_hyp_338 : s ^ (20000 : ℕ) = T := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow val_fld_2864.le (n := 20000) (by norm_num)
  have h_lt_hyp_524 : 100 ≤ s := by
    have e : ((100 : ℝ) ^ (20000 : ℕ)) ^ ((20000 : ℝ)⁻¹) = 100 := by
      simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 100) (n := 20000) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) h_le_hyp_11280 (by norm_num : (0 : ℝ) ≤ (20000 : ℝ)⁻¹)
    rwa [e] at this
  clear h_le_hyp_11280
  have hs1 : 1 ≤ s := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hu : T ^ (1 / (c : ℝ)) ≤ s :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by rw [one_div]; exact inv_anti₀ (by norm_num) hc0)
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_ne_zero_hyp_144 : c ≠ 0 := by omega
  have h_step_hyp_55768 : Θ ≤ s := by
    have e := Real.pow_rpow_inv_natCast h_le_hyp_6660 h_ne_zero_hyp_144
    have h' := Real.rpow_le_rpow (pow_nonneg h_le_hyp_6660 c) prop_fld_1586 (inv_nonneg.2 hcpos.le)
    rw [e] at h'
    exact h'.trans (by rw [← one_div]; exact hu)
  have hn2 : (n : ℝ) ≤ 2 * s := hn.trans (by linarith)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hMs : (M : ℝ) ≤ s := hM.trans h_step_hyp_55768
  have h_step_hyp_21172 : 0 < z := lt_of_lt_of_le (Real.log_pos (by norm_num)) matrix_linear_eq_lem_13028
  have hzs : z ≤ s := hz.trans h_step_hyp_55768
  have h_supp_mem_hyp_60 : N ≤ s ^ 10 := by
    have e : T ^ (1 / 2000 : ℝ) = s ^ (10 : ℕ) := by
      rw [hs, ← Real.rpow_mul_natCast val_fld_2864.le]; norm_num
    rw [e] at h_step_hyp_44056; exact h_step_hyp_44056
  have h_eq_hyp_1452 : s ^ 15 ≤ T := by rw [← h_sum_hyp_338]; exact pow_le_pow_right₀ hs1 (by norm_num)
  have h_le_hyp_13014 : 114 * s ^ 14 ≤ T := by
    have h_le_hyp_6042 : s ^ 16 ≤ T := by rw [← h_sum_hyp_338]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s ^ 16 = s ^ 2 * s ^ 14 := by ring
    have e2 : s ^ 2 = s * s := by ring
    have h2 : (100 : ℝ) * 100 ≤ s * s := mul_le_mul h_lt_hyp_524 h_lt_hyp_524 (by norm_num) hs0
    have := mul_le_mul_of_nonneg_right (show (10000 : ℝ) ≤ s ^ 2 by linarith) (pow_nonneg hs0 14)
    linarith [pow_nonneg hs0 14]
  have h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ T := by
    have h5 : (100 : ℝ) ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ (by norm_num) h_lt_hyp_524 5
    have h_step_hyp_6076 : s ^ 5 ≤ T := by rw [← h_sum_hyp_338]; exact pow_le_pow_right₀ hs1 (by norm_num)
    norm_num at h5; linarith
  have h_le_hyp_8926 : 4 * s ≤ T := by
    have : s ^ 2 ≤ T := by rw [← h_sum_hyp_338]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s * s = s ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right h_lt_hyp_524 hs0
    linarith
  have h_mem_hyp_1064 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : 1 ≤ h := h_mem_hyp_1064.trans hh
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_abs_le_hyp_42 : T ^ 7 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans hh
  have h_le_hyp_4734 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_4022 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_le_hyp_4734
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have h_le_hyp_7124 : Real.log (h * T) ≤ n := le_trans (le_mul_of_one_le_left h_le_hyp_4022 hc1) prop_fld_2202
  have h_step_hyp_42924 : ((2 * c₀ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc₀
  push_cast at h_step_hyp_42924
  have h_eq_hyp_1162 : (2 * c₀ + 1 : ℝ) * Real.log (h * T) ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right h_step_hyp_42924 h_le_hyp_4022) prop_fld_2202
  have h_log_eq_hyp_6 : Real.log ((h * T) ^ 2) = 2 * Real.log (h * T) := by rw [Real.log_pow]; push_cast; ring
  have h_log_hyp_492 : T ^ 6 * Real.log ((h * T) ^ 2) ≤ h := by
    rw [h_log_eq_hyp_6]
    have h1 : T ^ 6 * (2 * Real.log (h * T)) ≤ T ^ 6 * T := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h2 : T ^ 6 * T = T ^ 7 := by ring
    linarith
  have sqrtNormIntegralDef : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_eq_hyp_5744 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 5 * n * Real.log 2 + (2 * c₀ + 1) * Real.log (h * T) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    have : (0 : ℝ) ≤ 2 * c₀ + 1 := by positivity
    have := mul_nonneg this h_le_hyp_4022
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) core_arithmetic_le_lem_1142) (by linarith : (0 : ℝ) ≤ Real.log 2)
    rw [hP]; linarith
  have h_step_hyp_29356 : P ≤ 5 * n := by
    have e : 5 * (n : ℝ) * Real.log 2 = (n : ℝ) * (5 * Real.log 2) := by ring
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ 4 by linarith) core_arithmetic_le_lem_1142
    rw [hP]; linarith
  have h_ne_zero_hyp_1450 : 0 ≤ (M : ℝ) * N := by positivity
  have hB : N * h * S * P ≤ 5 * (M * N * h * n ^ 2) := by
    have e1 : S * P ≤ (M * n) * (5 * n) := mul_le_mul hSM h_step_hyp_29356 hP0 (by positivity)
    have e2 : N * h * (S * P) ≤ N * h * ((M * n) * (5 * n)) := mul_le_mul_of_nonneg_left e1 (by positivity)
    ring_nf at e2 ⊢; linarith
  have h_le_hyp_5278 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_exp_le_hyp_48 : T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (s ^ 27)⁻¹ := by
    calc T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ ((20000 : ℝ)⁻¹ * (-27)) :=
          Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = (s ^ 27)⁻¹ := by rw [Real.rpow_mul val_fld_2864.le, ← hs, Real.rpow_neg hs0]; simp
  have h_le_hyp_10024 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_3366 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg val_fld_2864.le _
  have hnz : (n : ℝ) * z ^ 2 ≤ 2 * s ^ 3 := by
    have : z ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h_step_hyp_21172.le hzs 2
    have := mul_le_mul hn2 this (by positivity) (by positivity)
    have e : 2 * s * s ^ 2 = 2 * s ^ 3 := by ring
    linarith
  have h_step_hyp_58812 : 0 ≤ (n : ℝ) * z ^ 2 := by positivity
  have h80 : 80 * s ^ 3 ≤ s ^ 27 := by
    have h_le_hyp_12202 : 100 ≤ s ^ 24 := le_trans h_lt_hyp_524 (le_self_pow₀ hs1 (by norm_num))
    have e : s ^ 27 = s ^ 3 * s ^ 24 := by ring
    have := mul_le_mul_of_nonneg_left h_le_hyp_12202 (pow_nonneg hs0 3)
    linarith [pow_nonneg hs0 3]
  have h_step_hyp_47216 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) ≤ 1 := by
    have h_le_hyp_13080 : 0 < s ^ 27 := by positivity
    have a1 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤ 40 * (s ^ 27)⁻¹ := by linarith
    have a2 := mul_le_mul a1 hnz h_step_hyp_58812 (by positivity)
    have a3 : 40 * (s ^ 27)⁻¹ * (2 * s ^ 3) = 80 * s ^ 3 / s ^ 27 := by field_simp; ring
    have polynomial_rings_le_lem_1128 : 80 * s ^ 3 / s ^ 27 ≤ 1 := (div_le_one h_le_hyp_13080).2 h80
    linarith
  have h_eq_hyp_722 : 10 / z ≤ 15 := by rw [div_le_iff₀ h_step_hyp_21172]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z :=
    ⟨_, rfl⟩
  have hA' : A ≤ 40 * ε * (n * z ^ 2) + 16 := by
    have : A = 40 * ε * (n * z ^ 2) + 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) + 10 / z := by
      rw [hA]; ring
    linarith
  have hK0 : 0 ≤ (M : ℝ) * N * h := by positivity
  have hKA : (M : ℝ) * N * h * A ≤ (M : ℝ) * N * h * (40 * ε * (n * z ^ 2) + 16) := mul_le_mul_of_nonneg_left hA' hK0
  have h_ne_zero_hyp_754 : h ≤ (M : ℝ) * N * h := by
    have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hM1 hN1) infPlaceFinPlaceDiscrDef.le
    linarith
  have matrix_linear_eq_lem_5150 : (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
      (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) =
        N * D - N * h * S * z + h + N * h * S * P + (M : ℝ) * N * h * A := by
    rw [hP, hA]; ring
  constructor
  · rw [matrix_linear_eq_lem_5150]
    have core_arithmetic_prop_lem_2620 : 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 ≤ 57 * s ^ 3 := by
      have : (n : ℝ) ^ 2 ≤ 4 * s ^ 2 := by
        have := pow_le_pow_left₀ core_arithmetic_le_lem_1142 hn2 2
        have e : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        linarith
      have : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
      have : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs1
      linarith
    have hMN : (M : ℝ) * N ≤ s * s ^ 10 := mul_le_mul hMs h_supp_mem_hyp_60 (by linarith) hs0
    have h_eq_zero_hyp_18 : 0 ≤ 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 := by positivity
    have mvpoly_poly_tot_deg_le_lem_206 : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ (s * s ^ 10) * (57 * s ^ 3) :=
      mul_le_mul hMN core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 (by positivity)
    have h_step_hyp_43992 : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ T / 2 := by
      have : (s * s ^ 10) * (57 * s ^ 3) = 57 * s ^ 14 := by ring
      linarith
    have h_le_hyp_8098 := mul_le_mul_of_nonneg_left h_step_hyp_43992 infPlaceFinPlaceDiscrDef.le
    have h_step_hyp_28194 : ε * (n * z ^ 2) ≤ 1 / 4 * (n * z ^ 2) := mul_le_mul_of_nonneg_right hε' h_step_hyp_58812
    have h_step_hyp_45532 : 0 ≤ N * h * S * z := by positivity
    have h_mem_hyp_2814 : h * T ≤ (h * T) ^ 2 / 10 ^ 9 := by
      rw [le_div_iff₀ (by norm_num), sq]
      exact mul_le_mul_of_nonneg_left (le_trans h_le_hyp_1528 (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740)) (by positivity)
    have h_step_hyp_48708 : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≤ (M : ℝ) * N * h * (1 / 4 * (n * z ^ 2)) :=
      mul_le_mul_of_nonneg_left h_step_hyp_28194 hK0
    ring_nf at h_eq_hyp_3928 h_step_hyp_45532 hB hKA h_step_hyp_48708 h_ne_zero_hyp_754 h_le_hyp_8098 h_mem_hyp_2814 ⊢
    linarith
  · rw [matrix_linear_eq_lem_5150]
    have h_step_hyp_61424 : 0 ≤ (n : ℝ) ^ 2 + ε * n * z ^ 2 + 1 := by positivity
    have hCK : 70 * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) ≤ C * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    have hK1 : (M : ℝ) * N * h * (n ^ 2) ≥ 0 := by positivity
    have hK2 : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≥ 0 := by positivity
    ring_nf at h_log_hyp_492 hB hKA h_ne_zero_hyp_754 hCK hK1 hK2 hK0 ⊢
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs3320
