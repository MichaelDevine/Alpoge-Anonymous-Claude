module

public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs205.LogNs16

theorem le_of_log_lem_20 {d aux_sym_9065 aux_sym_6930 aux_sym_9057 e₁ e G Λ M S₀ aux_sym_4554 S : ℝ} (aux_sym_1538 : 1 ≤ d) (hdc : d ≤ aux_sym_9065) (hcM : aux_sym_9065 ≤ M)
    (hR1 : 1 ≤ aux_sym_6930) (h_step_14193 : aux_sym_6930 ≤ M) (hB0 : 0 ≤ aux_sym_9057) (h_step_18645 : aux_sym_9057 ≤ M) (he₁ : 0 < e₁) (h_step_41055 : e₁ ≤ 1)
    (h_step_45015 : 1 ≤ e₁ * M ^ 3) (he : 0 < e) (he1 : e ≤ 1) (h_step_29685 : 1 ≤ e * M) (h_step_41509 : 0 ≤ G) (h_step_6722 : G ≤ M) (hM : 100 ≤ M)
    (hΛ : M ^ 20 ≤ Λ) (h_step_11691 : S₀ = d * (aux_sym_6930 + 2))
    (h_step_42719 : aux_sym_4554 = d * aux_sym_9057 + aux_sym_9065 * d * S₀ * Real.log (2 * S₀ / e₁)) (hS : S = 2 * S₀ + G + 2 * e) :
    d * (8 * S₀ * d ^ 3 * aux_sym_4554) / e ^ 3 ≤ Λ ∧
      d * (aux_sym_4554 + G + aux_sym_9065 * S * (2 * S / e)) / (e ^ 2 / (8 * S) * Λ) ≤ 1 / 2 := by
  have hM1 : 1 ≤ M := by linarith
  have aux_sym_7333 : 0 < M := by linarith
  have aux_sym_6653 : 0 ≤ d := by linarith
  have h_step_53173 : d ≤ M := hdc.trans hcM
  have hc0 : 0 ≤ aux_sym_9065 := by linarith
  have h_step_1677 : 0 < S₀ := by rw [h_step_11691]; positivity
  have h_step_4944 : S₀ ≤ 3 * M ^ 2 := by rw [h_step_11691]; nlinarith
  have h_step_26318 : e₁⁻¹ ≤ M ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ he₁]; linarith [mul_comm e₁ (M ^ 3)]
  have h_step_15621 : e⁻¹ ≤ M := by
    rw [inv_eq_one_div, div_le_iff₀ he]; linarith [mul_comm e M]
  have h_step_17787 : 0 ≤ e⁻¹ := inv_nonneg.2 he.le
  have aux_sym_2439 : 0 < 2 * S₀ / e₁ := by positivity
  have h_step_46413 : 0 ≤ Real.log (2 * S₀ / e₁) := Real.log_nonneg (by rw [le_div_iff₀ he₁]; nlinarith)
  have hq : 2 * S₀ / e₁ ≤ 6 * M ^ 5 := by
    rw [div_eq_mul_inv]
    calc 2 * S₀ * e₁⁻¹ ≤ (2 * (3 * M ^ 2)) * M ^ 3 :=
          mul_le_mul (by linarith) h_step_26318 (inv_nonneg.2 he₁.le) (by positivity)
      _ = 6 * M ^ 5 := by ring
  have aux_sym_5417 : Real.log (2 * S₀ / e₁) ≤ 6 * M ^ 5 := by
    have := Real.log_le_sub_one_of_pos aux_sym_2439; linarith
  have h_step_21425 : 0 ≤ aux_sym_4554 := by rw [h_step_42719]; positivity
  have h_step_2918 : aux_sym_4554 ≤ 19 * M ^ 9 := by
    rw [h_step_42719]
    have h1 : d * aux_sym_9057 ≤ M * M := mul_le_mul h_step_53173 h_step_18645 hB0 aux_sym_7333.le
    have h2 : aux_sym_9065 * d * S₀ * Real.log (2 * S₀ / e₁) ≤ M * M * (3 * M ^ 2) * (6 * M ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul hcM h_step_53173 aux_sym_6653 aux_sym_7333.le) h_step_4944 h_step_1677.le (by positivity)) aux_sym_5417 h_step_46413
        (by positivity)
    have h3 : M * M ≤ M ^ 9 := by
      rw [← pow_two]; exact pow_le_pow_right₀ hM1 (by norm_num)
    have h4 : M * M * (3 * M ^ 2) * (6 * M ^ 5) = 18 * M ^ 9 := by ring
    linarith
  constructor
  · have hnum : d * (8 * S₀ * d ^ 3 * aux_sym_4554) ≤ M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9)) :=
      mul_le_mul h_step_53173 (mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ aux_sym_6653 h_step_53173 3) (by positivity)
        (by positivity)) h_step_2918 h_step_21425 (by positivity)) (by positivity) aux_sym_7333.le
    have h_step_6575 : (456 : ℝ) ≤ M ^ 2 := by nlinarith
    calc d * (8 * S₀ * d ^ 3 * aux_sym_4554) / e ^ 3 = d * (8 * S₀ * d ^ 3 * aux_sym_4554) * e⁻¹ ^ 3 := by
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ (M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9))) * M ^ 3 :=
          mul_le_mul hnum (pow_le_pow_left₀ h_step_17787 h_step_15621 3) (by positivity) (by positivity)
      _ = 456 * M ^ 18 := by ring
      _ ≤ M ^ 2 * M ^ 18 := mul_le_mul_of_nonneg_right h_step_6575 (by positivity)
      _ = M ^ 20 := by ring
      _ ≤ Λ := hΛ
  · have h_step_24407 : M ≤ M ^ 2 := by nlinarith
    have hSM : S ≤ 8 * M ^ 2 :=     by rw [hS]; linarith
    have hS0 : 0 < S := by rw [hS]; positivity
    have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    have h_step_6083 : 2 * S / e ≤ 16 * M ^ 3 := by
      rw [div_eq_mul_inv]
      calc 2 * S * e⁻¹ ≤ (2 * (8    * M ^ 2)) * M := mul_le_mul (by linarith) h_step_15621 h_step_17787 (by positivity)
        _ = 16 * M ^ 3 := by ring
    have h_step_31984 : 0 ≤ 2 * S / e := by positivity
    have h_step_13127 : aux_sym_9065 * S * (2 * S / e) ≤ M * (8 * M ^ 2) * (16 * M ^ 3) :=
      mul_le_mul (mul_le_mul hcM    hSM hS0.le aux_sym_7333.le) h_step_6083 h_step_31984 (by positivity)
    have aux_sym_8491 : G ≤ M ^ 9 := h_step_6722.trans (le_self_pow₀ hM1 (by norm_num))
    have h_step_37915 : M ^ 6 ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
    have aux_sym_7472 : aux_sym_4554 + G + aux_sym_9065 * S * (2 * S / e) ≤ 148 * M ^ 9 := by nlinarith
    have h_step_5343 : 0 ≤ aux_sym_4554 + G + aux_sym_9065 * S * (2 * S / e) := by positivity
    have hA : d * (aux_sym_4554 + G + aux_sym_9065 * S * (2 * S / e)) ≤ M * (148 * M ^ 9) := mul_le_mul h_step_53173 aux_sym_7472 h_step_5343 aux_sym_7333.le
    have h_step_1289 : (2 * 9472 : ℝ) ≤ M ^ 6 := by
      have : (100 : ℝ) ^ 6 ≤ M ^    6 := pow_le_pow_left₀ (by norm_num) hM 6
      linarith
    have key : d * (aux_sym_4554 + G + aux_sym_9065 * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2 ≤ Λ / 2 := by
      calc d * (aux_sym_4554 + G + aux_sym_9065 * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2
          ≤ (M * (148 * M ^ 9))     * (8 * (8 * M ^ 2)) * M ^ 2 :=
            mul_le_mul (mul_le_mul  hA (by linarith) (by positivity) (by positivity))
              (pow_le_pow_left₀     h_step_17787 h_step_15621 2) (by positivity) (by positivity)
        _ = 9472 * M ^ 14 := by     ring
        _ ≤ M ^ 6 * M ^ 14 / 2 :=   by
          have := mul_le_mul_of_nonneg_right h_step_1289 (pow_pos aux_sym_7333 14).le
          linarith
        _ = M ^ 20 / 2 := by ring
        _ ≤ Λ / 2 := by linarith
    have h_step_52456 : e ≠ 0 := he.ne'
    have h_step_50788 : S ≠ 0 := hS0.ne'
    rw [div_le_iff₀ (by positivity)]
    have hk : 0 ≤ e ^ 2 / (8 * S)   := by positivity
    generalize d * (aux_sym_4554 + G + aux_sym_9065 * S * (2 * S / e)) = A at key ⊢
    have aux_sym_8526 : A = A * (8 * S) * e⁻¹ ^ 2 * (e ^ 2 / (8 * S)) := by
      field_simp
    calc A = A * (8 * S) * e⁻¹ ^    2 * (e ^ 2 / (8 * S)) := aux_sym_8526
      _ ≤ (Λ / 2) * (e ^ 2 / (8     * S)) := mul_le_mul_of_nonneg_right key hk
      _ = 1 / 2 * (e ^ 2 / (8 *     S) * Λ) := by ring

end aux_sym_10207.AuxNs205.LogNs16
