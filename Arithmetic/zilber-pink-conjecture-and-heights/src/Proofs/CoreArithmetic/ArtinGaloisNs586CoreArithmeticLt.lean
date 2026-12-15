module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs586

theorem core_arithmetic_lt_lem_714 {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (h_le_hyp_13906 : R' ≤ 10 * T ^ 2 / e) (val_fld_4070 : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_ideal_eq_hyp_18 : e * T ≤ 1 := by rwa [le_div_iff₀ val_fld_2864] at he1
  set Q := G / e with h_step_hyp_55996
  have h_le_hyp_3070 : G ≤ Q := by rw [h_step_hyp_55996, le_div_iff₀ he]; nlinarith
  have h_step_hyp_5246 : T * T ≤ Q := by
    rw [h_step_hyp_55996, le_div_iff₀ he]; nlinarith
  have h_le_hyp_14684 : 10 ^ 4 ≤ Q := by nlinarith
  have h_step_hyp_9322 : 1 ≤ Q := by linarith
  have h_ne_zero_hyp_604 : 0 < Q := by linarith
  have h_eq_hyp_8644 : T ≤ Q := by nlinarith
  have h_step_hyp_368 : 1 ≤ e * Q := by rw [h_step_hyp_55996, mul_div_cancel₀ _ he.ne']; linarith
  have h_le_hyp_10702 : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have val_fld_1256 : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
  have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
  have val_fld_6544 : S * (2 * S / e) ≤ 338 * Q ^ 5 := by
    have h2 : S * (2 * S / e) = 2 * S ^ 2 * (1 / e) := by field_simp
    rw [h2]
    have : 0 ≤ 1 / e := by positivity
    have h4 : 2 * S ^ 2 * (1 / e) ≤ 2 * (169 * Q ^ 4) * Q := by gcongr
    nlinarith
  have h_le_hyp_12108 : 0 ≤ S * (2 * S / e) := by positivity
  have h_le_hyp_8546 : Q ≤ Q ^ 5 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 5 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
  have h_le_hyp_15184 : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
  have hinner : G + c * (N + 1) + c * S * (2 * S / e) ≤ 400 * Q ^ 6 := by
    have h_le_hyp_2026 : c * (N + 1) ≤ Q * (Q + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h_mem_hyp_1054 : c * S * (2 * S / e) ≤ Q * (338 * Q ^ 5) := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) val_fld_6544 h_le_hyp_12108 (by linarith)
    have core_arithmetic_eq_lem_23628 : Q * (338 * Q ^ 5) = 338 * Q ^ 6 := by ring
    have h_ne_zero_hyp_922 : Q * (Q + 1) = Q ^ 2 + Q := by ring
    have h_le_hyp_15400 : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
    have h_le_hyp_12610 : Q ≤ Q ^ 6 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 6 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
    linarith
  have h_sum_le_hyp_142 : 0 ≤ G + c * (N + 1) + c * S * (2 * S / e) := by positivity
  have hnum : d * (G + c * (N + 1) + c * S * (2 * S / e)) ≤ 400 * Q ^ 7 := by
    have := mul_le_mul (show d ≤ Q by linarith) hinner h_sum_le_hyp_142 h_ne_zero_hyp_604.le
    have h7 : Q * (400 * Q ^ 6) = 400 * Q ^ 7 := by ring
    linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have h_eq_hyp_8132 : Q ^ 20 ≤ Λ := hΛ
    have h_step_hyp_35326 : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 ≤ e ^ 2 * Q ^ 2 := by
        calc (1 : ℝ) ≤ (e * Q) ^ 2 := one_le_pow₀ h_step_hyp_368
          _ = e ^ 2 * Q ^ 2 := by ring
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 104 * Q ^ 2 by positivity), val_fld_1256]
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul h_step_hyp_35326 h_eq_hyp_8132 (by positivity) hK0.le
  have h_lt_hyp_542 : 0 < Q ^ 16 / 104 := by positivity
  have h_eq_hyp_4880 : d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) ≤ 400 * Q ^ 7 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum h_lt_hyp_542 hden
  have hfin : 400 * Q ^ 7 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ h_lt_hyp_542]
    have h_eq_hyp_32 : (10 : ℝ) ^ 36 ≤ Q ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ Q ^ 9 := pow_le_pow_left₀ (by norm_num) h_le_hyp_14684 9
    have h_norm_lt_hyp_22 : Q ^ 16 = Q ^ 7 * Q ^ 9 := by ring
    rw [h_norm_lt_hyp_22]
    have h7 : 0 < Q ^ 7 := by positivity
    have hB : (83200 : ℝ) ≤ Q ^ 9 := le_trans (by norm_num) h_eq_hyp_32
    have hm := mul_le_mul_of_nonneg_left hB h7.le
    linarith
  linarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs586
