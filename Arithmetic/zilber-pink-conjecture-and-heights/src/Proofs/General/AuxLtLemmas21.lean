module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace aux_sym_9833.Field.AuxNs305.AuxNs1462

theorem aux_lt_lem_1045 {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (h_step_50304 : R' ≤ 10 * T ^ 2 / e) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_41509 : 0 < G := by linarith
  have h_step_14050 : e * T ≤ 1 := by rwa [le_div_iff₀ aux_sym_4786] at he1
  set Q := G / e with h_step_49587
  have h_step_11323 : G ≤ Q := by rw [h_step_49587, le_div_iff₀ he]; nlinarith
  have h_step_4604 : T * T ≤ Q := by
    rw [h_step_49587, le_div_iff₀ he]; nlinarith
  have h_step_53135 : 10 ^ 4 ≤ Q := by nlinarith
  have h_step_8187 : 1 ≤ Q := by linarith
  have h_step_17208 : 0 < Q := by linarith
  have h_step_49359 : T ≤ Q := by nlinarith
  have h_step_284 : 1 ≤ e * Q := by rw [h_step_49587, mul_div_cancel₀ _ he.ne']; linarith
  have h_step_38232 : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have aux_sym_2352 : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
  have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
  have aux_sym_10652 : S * (2 * S / e) ≤ 338 * Q ^ 5 := by
    have h2 : S * (2 * S / e) = 2 * S ^ 2 * (1 / e) := by field_simp
    rw [h2]
    have : 0 ≤ 1 / e := by positivity
    have h4 : 2 * S ^ 2 * (1 / e) ≤ 2 * (169 * Q ^ 4) * Q := by gcongr
    nlinarith
  have h_step_43548 : 0 ≤ S * (2 * S / e) := by positivity
  have h_step_30660 : Q ≤ Q ^ 5 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 5 := pow_le_pow_right₀ h_step_8187 (by norm_num)
  have h_step_55179 : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ h_step_8187 (by norm_num)
  have hinner : G + c * (N + 1) + c * S * (2 * S / e) ≤ 400 * Q ^ 6 := by
    have h_step_7475 : c * (N + 1) ≤ Q * (Q + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h_step_13127 : c * S * (2 * S / e) ≤ Q * (338 * Q ^ 5) := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) aux_sym_10652 h_step_43548 (by linarith)
    have aux_sym_10106 : Q * (338 * Q ^ 5) = 338 * Q ^ 6 := by ring
    have h_step_25839 : Q * (Q + 1) = Q ^ 2 + Q := by ring
    have h_step_55891 : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ h_step_8187 (by norm_num)
    have h_step_45204 : Q ≤ Q ^ 6 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 6 := pow_le_pow_right₀ h_step_8187 (by norm_num)
    linarith
  have h_step_54910 : 0 ≤ G + c * (N + 1) + c * S * (2 * S / e) := by positivity
  have hnum : d * (G + c * (N + 1) + c * S * (2 * S / e)) ≤ 400 * Q ^ 7 := by
    have := mul_le_mul (show d ≤ Q by linarith) hinner h_step_54910 h_step_17208.le
    have h7 : Q * (400 * Q ^ 6) = 400 * Q ^ 7 := by ring
    linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have h_step_46660 : Q ^ 20 ≤ Λ := hΛ
    have h_step_31141 : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 ≤ e ^ 2 * Q ^ 2 := by
        calc (1 : ℝ) ≤ (e * Q) ^ 2 := one_le_pow₀ h_step_284
          _ = e ^ 2 * Q ^ 2 := by ring
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 104 * Q ^ 2 by positivity), aux_sym_2352]
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul h_step_31141 h_step_46660 (by positivity) hK0.le
  have h_step_14358 : 0 < Q ^ 16 / 104 := by positivity
  have h_step_28292 : d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) ≤ 400 * Q ^ 7 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum h_step_14358 hden
  have hfin : 400 * Q ^ 7 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ h_step_14358]
    have h_step_256 : (10 : ℝ) ^ 36 ≤ Q ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ Q ^ 9 := pow_le_pow_left₀ (by norm_num) h_step_53135 9
    have h_step_17156 : Q ^ 16 = Q ^ 7 * Q ^ 9 := by ring
    rw [h_step_17156]
    have h7 : 0 < Q ^ 7 := by positivity
    have hB : (83200 : ℝ) ≤ Q ^ 9 := le_trans (by norm_num) h_step_256
    have hm := mul_le_mul_of_nonneg_left hB h7.le
    linarith
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs1462
