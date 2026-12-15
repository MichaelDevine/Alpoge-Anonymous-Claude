module

public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

theorem core_arithmetic_prop_lem_112 {β T MatrixLinearNs298 MatrixLinearNs540 e e₁ R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (val_fld_3706 : MatrixLinearNs540 ≤ β * T ^ 2)
    (h_le_hyp_5542 : 0 ≤ MatrixLinearNs540) (h_step_hyp_12108 : 0 ≤ MatrixLinearNs298 * e) (h_le_hyp_11180 : MatrixLinearNs298 * e ≤ β / T ^ 10) (he₁ : 0 ≤ e₁) (h_step_hyp_43504 : e₁ ≤ β / T ^ 10)
    (hk : T ^ 60 ≤ k) (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀)
    (h_le_hyp_8592 : R₀ ≤ 3 * β * T ^ 6) (h_eq_hyp_2228 : 0 ≤ Ord) (h_le_hyp_2894 : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (3 * (e₁ + MatrixLinearNs298 * e) + 2 * MatrixLinearNs540 * T ^ 2 / k + 10) +
        √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← h_step_hyp_21066] at h_le_hyp_11180 h_step_hyp_43504 hq hq'
  have h_step_hyp_10732 : β = B * T ^ 10 := by rw [h_step_hyp_21066, div_mul_cancel₀ _ hP.ne']
  clear h_step_hyp_21066
  subst h_step_hyp_10732
  have h_le_hyp_2902 : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ val_fld_5822 (by norm_num)) h_le_hyp_2902)
  have hB0 : 0 < B := by linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith
  have h_step_hyp_58130 : (0 : ℝ) < q * k := mul_pos polynomial_rings_eq_lem_1442 core_arithmetic_exists_lem_758
  have hE : e₁ + MatrixLinearNs298 * e ≤ 2 * B := by linarith
  have h_le_hyp_8988 : MatrixLinearNs540 * T ^ 2 / k ≤ B := by
    rw [div_le_iff₀ core_arithmetic_exists_lem_758]
    calc MatrixLinearNs540 * T ^ 2 ≤ (B * T ^ 10 * T ^ 2) * T ^ 2 := mul_le_mul_of_nonneg_right val_fld_3706 (by positivity)
      _ = B * T ^ 14 := by ring
      _ ≤ B * T ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) hB0.le
      _ ≤ B * k := mul_le_mul_of_nonneg_left hk hB0.le
  have h_step_hyp_24546 : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ h_step_hyp_58130]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := h_le_hyp_2894
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) polynomial_rings_eq_lem_1442.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := h_le_hyp_8592
      _ = 3 * (B * T ^ 16) := by ring
  have val_fld_5610 : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ val_fld_5822)
  have norm_le_lem_540 : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul norm_le_lem_540 hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) h_step_hyp_24546 (div_nonneg h_eq_hyp_2228 h_step_hyp_58130.le) (by linarith)
  have matrix_linear_le_lem_2088 : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    have h80 := mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ B by linarith)
      (show 0 ≤ B * T ^ 16 by positivity)
    linarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have h_nat_deg_eq_hyp_30 : 0 ≤ B * (B * T ^ 16) := by positivity
  have core_arithmetic_prop_lem_2620 : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    have e1 : 8 * (q : ℝ) * R₀ = 8 * (q * R₀) := by ring
    have e2 : 4 * (R₀ + 1) * Ord / (q * k) = 4 * ((R₀ + 1) * Ord / (q * k)) := by ring
    have matrix_linear_eq_lem_9940 : (2 * B) * (3 * (B * T ^ 16)) = 6 * (B * (B * T ^ 16)) := by ring
    have matrix_linear_eq_lem_662 : (4 * (B * T ^ 16)) * B = 4 * (B * (B * T ^ 16)) := by ring
    rw [hsq, e1, e2]
    linarith
  have hS : √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ 17 * (B * T ^ 8) :=
    (Real.sqrt_le_left (by positivity)).mpr core_arithmetic_prop_lem_2620
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    rw [div_eq_iff val_fld_2864.ne']
    ring
  have h_dvd_hyp_98 : B ≤ B * T ^ 8 := le_mul_of_one_le_right hB0.le (one_le_pow₀ val_fld_5822)
  have h_eq_hyp_32 : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have matrix_linear_eq_lem_8308 : 2 * MatrixLinearNs540 * T ^ 2 / k = 2 * (MatrixLinearNs540 * T ^ 2 / k) := by ring
  rw [hr, matrix_linear_eq_lem_8308]
  linarith

theorem core_arithmetic_le_lem_3936 {β T ρ err : ℝ} (hT : 100 ≤ T) (hρ : 0 ≤ ρ) (h_le_hyp_10960 : ρ ≤ T) (h_sum_hyp_8 : 0 ≤ err)
    (h_step_hyp_30420 : err ≤ β ^ 2 * T ^ 30) :
    (1 + 1 / (1 / T)) * (5 * (1 + ρ) * err) ≤ β ^ 2 * T ^ 40 := by
  have val_fld_5822 : 1 ≤ T := by linarith
  rw [one_div_one_div]
  have h1 : 5 * (1 + ρ) * err ≤ 5 * (1 + T) * (β ^ 2 * T ^ 30) :=
    mul_le_mul (by linarith) h_step_hyp_30420 h_sum_hyp_8 (by linarith)
  have h2 : (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h_eq_hyp_7790 : 100 ≤ T ^ 8 := le_trans hT (le_self_pow₀ val_fld_5822 (by norm_num))
  have h3 : 5 * (1 + T) * (1 + T) ≤ T ^ 10 := by
    have h_le_hyp_11280 : T ^ 2 * 100 ≤ T ^ 2 * T ^ 8 := mul_le_mul_of_nonneg_left h_eq_hyp_7790 (by positivity)
    have h_step_hyp_48100 : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    rw [h_step_hyp_48100]
    nlinarith
  calc (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) := h2
    _ = (5 * (1 + T) * (1 + T)) * (β ^ 2 * T ^ 30) := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

end AnalyticZeroFree
