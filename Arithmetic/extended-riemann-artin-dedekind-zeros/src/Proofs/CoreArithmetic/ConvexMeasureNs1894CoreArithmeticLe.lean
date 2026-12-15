module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1894

theorem core_arithmetic_le_lem_1102 {β T R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (hk : T ^ 60 ≤ k)
    (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀) (h_le_hyp_8592 : R₀ ≤ 3 * β * T ^ 6)
    (h_eq_hyp_2228 : 0 ≤ Ord) (h_le_hyp_2894 : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (β / T ^ 9) + √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← h_step_hyp_21066] at hq hq'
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
  have h_step_hyp_11100 : B * T ^ 10 / T ^ 9 = B * T := by
    rw [div_eq_iff (pow_pos val_fld_2864 9).ne']
    ring
  have h1 : B * T ≤ B * T ^ 8 := by
    have : T ≤ T ^ 8 := le_self_pow₀ val_fld_5822 (by norm_num)
    exact mul_le_mul_of_nonneg_left this hB0.le
  have h_eq_hyp_32 : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have h_dvd_hyp_98 : 0 ≤ B * T ^ 8 := by positivity
  rw [hr, h_step_hyp_11100]
  linarith

end AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1894
