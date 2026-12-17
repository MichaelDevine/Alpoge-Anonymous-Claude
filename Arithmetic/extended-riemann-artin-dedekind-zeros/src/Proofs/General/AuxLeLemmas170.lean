module

public import Proofs.General.LogNnrealLe3

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs941

theorem aux_le_lem_8253 {N h D Θ K n aux_sym_2758 aux_sym_1247 ε η S A b T q : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (h_step_19628 : D ≤ h * Θ)
    (h_step_36657 : 1 ≤ Θ) (hK0 : 0 ≤ K) (hK : 2 * K ≤ Θ) (aux_sym_1930 : 0 ≤ n) (h_step_4250 : n ≤ Θ) (hS0 : 0 ≤ S)
    (hE : 100 ≤ aux_sym_2758 * aux_sym_1247) (h_step_33375 : aux_sym_2758 * aux_sym_1247 ≤ Θ) (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ 1 / 2) (h_step_25833 : 0 ≤ η) (h_step_21851 : η ≤ 1 / 10000)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (h_step_48168 : N * Θ ^ 4 ≤ q ^ 51)
    (hT : 10 ^ 11 * q ^ 51 ≤ T ^ 2) :
    (N * D + h) - N * (h * S * (aux_sym_2758 * aux_sym_1247 - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 10 / (aux_sym_2758 * aux_sym_1247)) ≤ h * T ^ 2 / 10 ^ 9 := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_4308 : 0 ≤ aux_sym_2758 * aux_sym_1247 := by linarith
  have h_step_45501 : 0 ≤ N * h := mul_nonneg aux_sym_6804 hh.le
  have aux_sym_7472 : 20 * (ε + η) * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 10 / (aux_sym_2758 * aux_sym_1247) ≤ 41 * Θ ^ 3 := by
    have h_step_23960 : n * (aux_sym_2758 * aux_sym_1247) ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul h_step_4250 (pow_le_pow_left₀ h_step_4308 h_step_33375 2) (sq_nonneg _) h_step_23845
    have h_step_38142 : (ε + η) * (n * (aux_sym_2758 * aux_sym_1247) ^ 2) ≤ n * (aux_sym_2758 * aux_sym_1247) ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg aux_sym_1930 (sq_nonneg _)) (by linarith)
    have h_step_42554 : 10 / (aux_sym_2758 * aux_sym_1247) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Θ ≤ Θ ^ 3 := by simpa using pow_le_pow_right₀ h_step_36657 (show 1 ≤ 3 by norm_num)
    linarith
  have h_step_5343 : 0 ≤ 20 * (ε + η) * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 10 / (aux_sym_2758 * aux_sym_1247) :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) aux_sym_1930) (sq_nonneg _)) (div_nonneg (by norm_num) h_step_4308)
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 10 / (aux_sym_2758 * aux_sym_1247)) ≤ (Θ * N * h) * (41 * Θ ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) aux_sym_6804) hh.le) aux_sym_7472 h_step_5343
      (mul_nonneg (mul_nonneg h_step_23845 aux_sym_6804) hh.le)
  have f1 : N * D ≤ N * h * Θ := by have := mul_le_mul_of_nonneg_left h_step_19628 aux_sym_6804; linarith
  have h_step_36784 : K * n * n ≤ Θ * Θ * Θ :=
    mul_le_mul (mul_le_mul (by linarith) h_step_4250 aux_sym_1930 h_step_23845) h_step_4250 aux_sym_1930 (mul_nonneg h_step_23845 h_step_23845)
  have aux_sym_2362 : N * h * (K * n * n) ≤ N * h * (Θ * Θ * Θ) := mul_le_mul_of_nonneg_left h_step_36784 h_step_45501
  have aux_sym_3991 : N * h * Θ ≤ N * h * Θ ^ 4 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h_step_36657 (show 1 ≤ 4 by norm_num)) h_step_45501
  have h_step_17136 : N * h * Θ ^ 3 ≤ N * h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_36657 (by norm_num)) h_step_45501
  have aux_sym_1203 : h ≤ N * h * Θ ^ 4 := by
    have : (1 : ℝ) ≤ N * Θ ^ 4 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ h_step_36657)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have aux_sym_8625 : h * (N * Θ ^ 4) ≤ h * q ^ 51 := mul_le_mul_of_nonneg_left h_step_48168 hh.le
  have aux_sym_3508 : h * (10 ^ 11 * q ^ 51) ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left hT hh.le
  have h_step_31304 : 0 ≤ h * q ^ 51 := le_trans (mul_nonneg hh.le (mul_nonneg aux_sym_6804 (pow_nonneg h_step_23845 _))) aux_sym_8625
  have hSE : 0 ≤ N * h * S * (aux_sym_2758 * aux_sym_1247) := mul_nonneg (mul_nonneg h_step_45501 hS0) h_step_4308
  linarith

theorem aux_le_lem_155 {N h D K n aux_sym_2758 aux_sym_1247 ε η S A b T aux_sym_5128 : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hE : 100 ≤ aux_sym_2758 * aux_sym_1247) (h_step_37309 : η * (aux_sym_2758 * aux_sym_1247) ^ 2 ≤ 1)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (h_step_16490 : T ^ 6 * aux_sym_5128 ≤ h) :
    (N * D + h) - N * (h * S * (aux_sym_2758 * aux_sym_1247 - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 10 / (aux_sym_2758 * aux_sym_1247)) + T ^ 6 * aux_sym_5128 ≤
      N * (D - h * S * aux_sym_2758 * aux_sym_1247) + 1000 * h * K * N * (n ^ 2 + ε * n * (aux_sym_2758 * aux_sym_1247) ^ 2) := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have aux_sym_1930 : 0 ≤ n := by linarith
  have h_step_12439 : 0 ≤ K * N * h := mul_nonneg (mul_nonneg (by linarith) aux_sym_6804) hh.le
  have aux_sym_7472 : 20 * (ε + η) * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 10 / (aux_sym_2758 * aux_sym_1247) ≤ 20 * ε * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 20 * n + 1 / 10 := by
    have h1 : η * (aux_sym_2758 * aux_sym_1247) ^ 2 * n ≤ n := mul_le_of_le_one_left aux_sym_1930 h_step_37309
    have h_step_42554 : 10 / (aux_sym_2758 * aux_sym_1247) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 10 / (aux_sym_2758 * aux_sym_1247)) ≤
      (K + K) * N * h * (20 * ε * n * (aux_sym_2758 * aux_sym_1247) ^ 2 + 20 * n + 1 / 10) :=
    mul_le_mul_of_nonneg_left aux_sym_7472 (mul_nonneg (mul_nonneg (by linarith) aux_sym_6804) hh.le)
  have aux_sym_8244 : 0 ≤ K * N * h * (ε * n * (aux_sym_2758 * aux_sym_1247) ^ 2) := mul_nonneg h_step_12439 (mul_nonneg (mul_nonneg hε0 aux_sym_1930) (sq_nonneg _))
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have h_step_18057 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have aux_sym_10718 : K * N * h * n ≤ K * N * h * n ^ 2 := mul_le_mul_of_nonneg_left hn2 h_step_12439
  have aux_sym_1654 : K * N * h ≤ K * N * h * n ^ 2 := le_mul_of_one_le_right h_step_12439 h_step_18057
  have aux_sym_4651 : h ≤ K * N * h * n ^ 2 := by
    have : (1 : ℝ) ≤ K * N * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hN1) h_step_18057
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have h_step_36784 : N * h * ((K * n) * (5 * n)) = 5 * (K * N * h * n ^ 2) := by ring
  linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs941
