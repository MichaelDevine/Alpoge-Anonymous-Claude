module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart16

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem core_arithmetic_le_lem_4856 {d : ℕ} (hd : 1 ≤ d) {D κ c : ℝ} (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (hc : 0 ≤ c) {p : ℕ} (hp : abelianHeightsDef_108 d D κ c < p) :
    144 * 480 * d + 1 < p ∧ 1000 ≤ p ∧ ⌈8 / (1 - 5 * κ / 6)⌉₊ ^ 2 ≤ p ∧
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
  unfold abelianHeightsDef_108 at hp
  set η : ℝ := 1 - 5 * κ / 6 with h_step_hyp_5492
  have h_lt_hyp_1032 : 0 < η := by rw [h_step_hyp_5492]; linarith
  have h_le_hyp_6070 : η ≤ 1 / 6 := by rw [h_step_hyp_5492]; linarith
  have hinv : 6 ≤ 1 / η := by rw [le_div_iff₀ h_lt_hyp_1032]; linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set Y : ℝ := (1 + c) / η with h_step_hyp_30266
  have h_step_hyp_62140 : 1 / η ≤ Y := div_le_div_of_nonneg_right (by linarith) h_lt_hyp_1032.le
  have h_le_hyp_11368 : 1 ≤ Y ^ 2 := one_le_pow₀ (by linarith)
  have core_arithmetic_eq_lem_23628 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hdR (by norm_num)
  have h_le_hyp_5506 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hdR
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  set X : ℝ := 10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * Y ^ 2 with h_step_hyp_37742
  have h_mem_hyp_2866 : 10 ^ 50 * (d : ℝ) ≤ X := by
    calc 10 ^ 50 * (d : ℝ) = 10 ^ 50 * (d : ℝ) * 1 * 1 * 1 := by ring
      _ ≤ X := by rw [h_step_hyp_37742]; gcongr
  have h_step_hyp_5164 : 10 ^ 50 * (1 / η) ^ 2 ≤ X := by
    calc 10 ^ 50 * (1 / η) ^ 2 = 10 ^ 50 * 1 * 1 * 1 * (1 / η) ^ 2 := by ring
      _ ≤ X := by rw [h_step_hyp_37742]; gcongr
  clear_value X Y
  have hX1 : 1 ≤ X := by linarith
  have h_le_hyp_15196 : X < p := lt_of_le_of_lt (le_self_pow₀ hX1 (by omega)) hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ((144 * 480 * d + 1 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h
  · have h : ((1000 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h.le
  · have hM : (⌈8 / η⌉₊ : ℝ) < 8 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h_le_hyp_30 : 8 / η + 1 ≤ 9 * (1 / η) := by
      have : 8 / η = 8 * (1 / η) := by ring
      rw [this]; linarith
    have hM2 : ((⌈8 / η⌉₊ ^ 2 : ℕ) : ℝ) < p := by
      push_cast
      calc (⌈8 / η⌉₊ : ℝ) ^ 2 ≤ (9 * (1 / η)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hM.le.trans h_le_hyp_30) 2
        _ = 81 * (1 / η) ^ 2 := by ring
        _ ≤ 10 ^ 50 * (1 / η) ^ 2 := by gcongr; norm_num
        _ ≤ X := h_step_hyp_5164
        _ < p := h_le_hyp_15196
    exact_mod_cast hM2.le
  · set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with h_step_hyp_38540
    have h_dvd_hyp_98 : X ^ (8 : ℝ) ≤ p := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
      exact le_trans (pow_le_pow_right₀ hX1 (by omega)) hp.le
    have hq : X ≤ q := by
      calc X = (X ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← rpow_mul (by linarith)]; norm_num
        _ ≤ q := rpow_le_rpow (by positivity) h_dvd_hyp_98 (by norm_num)
    have polynomial_rings_eq_lem_774 : 1 ≤ q := hX1.trans hq
    have norm_le_lem_540 : (p : ℝ) ^ (1 / 4 : ℝ) = q ^ 2 := by
      rw [h_step_hyp_38540, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have h_step_hyp_36490 : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ 3 = q := by
      rw [h_step_hyp_38540, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have diff_on_diff_exists_lem_8 : log p ≤ (p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24) :=
      log_le_rpow_div (by positivity) (by norm_num)
    have h_log_le_hyp_354 : log p ^ 3 ≤ 24 ^ 3 * q := by
      calc log p ^ 3 ≤ ((p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24)) ^ 3 :=
            pow_le_pow_left₀ (log_nonneg hp1) diff_on_diff_exists_lem_8 3
        _ = 24 ^ 3 * q := by rw [div_pow, h_step_hyp_36490]; ring
    have h_le_hyp_8588 : 10 ^ 50 ≤ η * q := by
      calc (10 : ℝ) ^ 50 ≤ 10 ^ 50 * (1 / η) := by linarith
        _ = η * (10 ^ 50 * (1 / η) ^ 2) := by field_simp
        _ ≤ η * X := mul_le_mul_of_nonneg_left h_step_hyp_5164 h_lt_hyp_1032.le
        _ ≤ η * q := mul_le_mul_of_nonneg_left hq h_lt_hyp_1032.le
    rw [norm_le_lem_540]
    calc 10 ^ 40 * (log p ^ 3 + 1) ≤ 10 ^ 40 * (24 ^ 3 * q + q) := by linarith
      _ ≤ 10 ^ 50 * q := by linarith
      _ ≤ η * q * q := mul_le_mul_of_nonneg_right h_le_hyp_8588 (by linarith)
      _ = η * q ^ 2 := by ring

end Corollaries
