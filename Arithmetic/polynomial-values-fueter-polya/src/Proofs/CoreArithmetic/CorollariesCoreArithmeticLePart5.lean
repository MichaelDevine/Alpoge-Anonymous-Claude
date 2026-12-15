module
public import Proofs.AbelianHeights.CorollariesAbelianHeights272
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart16

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem core_arithmetic_le_lem_5200 {c γ d : ℕ} (hd : 1 ≤ d) {κ a : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (ha : 0 ≤ a) {p : ℕ} (hp : abelianHeightsDef_272 c γ d κ a < p) :
    144 * 480 * d + 1 < p ∧ 1000 ≤ p ∧ ⌈8 / (1 - 5 * κ / 6)⌉₊ ^ 2 ≤ p ∧
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
  unfold abelianHeightsDef_272 at hp
  set η : ℝ := 1 - 5 * κ / 6 with h_step_hyp_5492
  have h_lt_hyp_1032 : 0 < η := by rw [h_step_hyp_5492]; linarith
  have h_le_hyp_6070 : η ≤ 1 / 6 := by rw [h_step_hyp_5492]; linarith
  have hinv : 6 ≤ 1 / η := by rw [le_div_iff₀ h_lt_hyp_1032]; linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcR : (1 : ℝ) ≤ (c : ℝ) + 1 := by have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
  have h_step_hyp_61504 : (1 : ℝ) ≤ (γ : ℝ) + 1 := by have := (Nat.cast_nonneg γ : (0 : ℝ) ≤ γ); linarith
  set W : ℝ := (d : ℝ) * ((γ : ℝ) + 1) * (1 + a) / η with h_step_hyp_22118
  set Y : ℝ := (1 + a) / η with h_step_hyp_30266
  have h_step_hyp_62140 : 1 / η ≤ Y := div_le_div_of_nonneg_right (by linarith) h_lt_hyp_1032.le
  have h_le_hyp_11368 : 1 ≤ Y := by linarith
  have h_step_hyp_38784 : W = (d : ℝ) * ((γ : ℝ) + 1) * Y := by rw [h_step_hyp_22118, h_step_hyp_30266]; ring
  have h_le_hyp_6002 : (d : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := le_mul_of_one_le_right (by linarith) h_step_hyp_61504
  have h_le_hyp_6526 : (1 : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := hdR.trans h_le_hyp_6002
  have h_nat_deg_eq_hyp : (d : ℝ) ≤ W := by
    rw [h_step_hyp_38784]
    exact h_le_hyp_6002.trans (le_mul_of_one_le_right (by linarith) h_le_hyp_11368)
  have hWY : Y ≤ W := by
    rw [h_step_hyp_38784]
    exact le_mul_of_one_le_left (by linarith) h_le_hyp_6526
  have val_fld_3716 : (1 : ℝ) ≤ W := hdR.trans h_nat_deg_eq_hyp
  have h_step_hyp_848 : W ≤ W ^ 2 := le_self_pow₀ val_fld_3716 (by norm_num)
  set X : ℝ := 10 ^ 50 * ((c : ℝ) + 1) * W ^ 2 with h_step_hyp_37742
  have h_mem_hyp_2866 : 10 ^ 50 * (d : ℝ) ≤ X := by
    calc 10 ^ 50 * (d : ℝ) = 10 ^ 50 * 1 * (d : ℝ) := by ring
      _ ≤ X := by rw [h_step_hyp_37742]; gcongr; exact h_nat_deg_eq_hyp.trans h_step_hyp_848
  have h_step_hyp_5164 : 10 ^ 50 * (1 / η) ^ 2 ≤ X := by
    calc 10 ^ 50 * (1 / η) ^ 2 = 10 ^ 50 * 1 * (1 / η) ^ 2 := by ring
      _ ≤ X := by rw [h_step_hyp_37742]; gcongr; exact h_step_hyp_62140.trans hWY
  clear_value X W Y
  have hX1 : 1 ≤ X := by linarith
  have h_le_hyp_15196 : X < p := lt_of_le_of_lt (le_self_pow₀ hX1 (by omega : 8 * (γ + 1) ≠ 0)) hp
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
      exact le_trans (pow_le_pow_right₀ hX1 (by omega : 8 ≤ 8 * (γ + 1))) hp.le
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
