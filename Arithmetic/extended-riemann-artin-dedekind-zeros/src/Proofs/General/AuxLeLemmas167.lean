module

public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833

theorem aux_le_lem_279 {β T aux_sym_998 aux_sym_1872 e e₁ R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (aux_sym_6184 : aux_sym_1872 ≤ β * T ^ 2)
    (h_step_19939 : 0 ≤ aux_sym_1872) (h_step_10671 : 0 ≤ aux_sym_998 * e) (h_step_40053 : aux_sym_998 * e ≤ β / T ^ 10) (he₁ : 0 ≤ e₁) (h_step_38418 : e₁ ≤ β / T ^ 10)
    (hk : T ^ 60 ≤ k) (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀)
    (h_step_30779 : R₀ ≤ 3 * β * T ^ 6) (h_step_12883 : 0 ≤ Ord) (h_step_10639 : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (3 * (e₁ + aux_sym_998 * e) + 2 * aux_sym_1872 * T ^ 2 / k + 10) +
        √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, h_step_18648⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← h_step_18648] at h_step_40053 h_step_38418 hq hq'
  have h_step_9423 : β = B * T ^ 10 := by rw [h_step_18648, div_mul_cancel₀ _ hP.ne']
  clear h_step_18648
  subst h_step_9423
  have h_step_10665 : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ aux_sym_9572 (by norm_num)) h_step_10665)
  have hB0 : 0 < B := by linarith
  have aux_sym_6142 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have aux_sym_2439 : (0 : ℝ) < q := by linarith
  have h_step_51432 : (0 : ℝ) < q * k := mul_pos aux_sym_2439 aux_sym_6142
  have hE : e₁ + aux_sym_998 * e ≤ 2 * B := by linarith
  have h_step_32133 : aux_sym_1872 * T ^ 2 / k ≤ B := by
    rw [div_le_iff₀ aux_sym_6142]
    calc aux_sym_1872 * T ^ 2 ≤ (B * T ^ 10 * T ^ 2) * T ^ 2 := mul_le_mul_of_nonneg_right aux_sym_6184 (by positivity)
      _ = B * T ^ 14 := by ring
      _ ≤ B * T ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) hB0.le
      _ ≤ B * k := mul_le_mul_of_nonneg_left hk hB0.le
  have h_step_21732 : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ h_step_51432]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := h_step_10639
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) aux_sym_2439.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := h_step_30779
      _ = 3 * (B * T ^ 16) := by ring
  have aux_sym_9197 : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ aux_sym_9572)
  have aux_sym_5010 : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul aux_sym_5010 hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) h_step_21732 (div_nonneg h_step_12883 h_step_51432.le) (by linarith)
  have aux_sym_9222 : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    have h80 := mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ B by linarith)
      (show 0 ≤ B * T ^ 16 by positivity)
    linarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have h_step_45557 : 0 ≤ B * (B * T ^ 16) := by positivity
  have aux_sym_7472 : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    have e1 : 8 * (q : ℝ) * R₀ = 8 * (q * R₀) := by ring
    have e2 : 4 * (R₀ + 1) * Ord / (q * k) = 4 * ((R₀ + 1) * Ord / (q * k)) := by ring
    have aux_sym_7858 : (2 * B) * (3 * (B * T ^ 16)) = 6 * (B * (B * T ^ 16)) := by ring
    have aux_sym_755 : (4 * (B * T ^ 16)) * B = 4 * (B * (B * T ^ 16)) := by ring
    rw [hsq, e1, e2]
    linarith
  have hS : √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ 17 * (B * T ^ 8) :=
    (Real.sqrt_le_left (by positivity)).mpr aux_sym_7472
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    rw [div_eq_iff aux_sym_4786.ne']
    ring
  have h_step_21241 : B ≤ B * T ^ 8 := le_mul_of_one_le_right hB0.le (one_le_pow₀ aux_sym_9572)
  have h_step_256 : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have aux_sym_6595 : 2 * aux_sym_1872 * T ^ 2 / k = 2 * (aux_sym_1872 * T ^ 2 / k) := by ring
  rw [hr, aux_sym_6595]
  linarith

theorem aux_le_lem_6023 {β T ρ err : ℝ} (hT : 100 ≤ T) (hρ : 0 ≤ ρ) (h_step_39170 : ρ ≤ T) (h_step_1806 : 0 ≤ err)
    (h_step_26848 : err ≤ β ^ 2 * T ^ 30) :
    (1 + 1 / (1 / T)) * (5 * (1 + ρ) * err) ≤ β ^ 2 * T ^ 40 := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  rw [one_div_one_div]
  have h1 : 5 * (1 + ρ) * err ≤ 5 * (1 + T) * (β ^ 2 * T ^ 30) :=
    mul_le_mul (by linarith) h_step_26848 h_step_1806 (by linarith)
  have h2 : (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h_step_44833 : 100 ≤ T ^ 8 := le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num))
  have h3 : 5 * (1 + T) * (1 + T) ≤ T ^ 10 := by
    have h_step_40367 : T ^ 2 * 100 ≤ T ^ 2 * T ^ 8 := mul_le_mul_of_nonneg_left h_step_44833 (by positivity)
    have h_step_42554 : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    rw [h_step_42554]
    nlinarith
  calc (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) := h2
    _ = (5 * (1 + T) * (1 + T)) * (β ^ 2 * T ^ 30) := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

end aux_sym_9833
