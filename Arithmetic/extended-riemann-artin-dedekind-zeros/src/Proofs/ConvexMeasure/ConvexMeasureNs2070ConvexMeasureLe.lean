module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs2070

open AnalyticZeroFree

theorem convex_measure_le_lem_2964 (C : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : CoreArithmeticNs3364) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    4 * (20 * ConvexMeasureNs1482.tendstoDef sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) ≤ ConvexMeasureNs1482.tendstoDef sc 6 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 2 * Θ ^ 2 →
        ConvexMeasureNs1482.tendstoDef sc 5 + x * (4 * (20 * ConvexMeasureNs1482.tendstoDef sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ)))) ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
  refine ⟨729 * (C + 4), fun c hc sc Θ hΘ h_eq_hyp_7168 => ?_⟩
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_eq_hyp_7168
  set y : ℝ := sc.T ^ ((1 : ℝ) / 729) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos val_fld_2864 _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, sc.T ^ (-((1 : ℝ) / 729 * k)) = (y ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg val_fld_2864.le, hy, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
  have h_eq_hyp_4658 : sc.T ^ (-(1 / 81 : ℝ)) = (y ^ 9)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6]; norm_num
  have matrix_linear_eq_lem_8308 : ConvexMeasureNs1482.tendstoDef sc 5 = (y ^ 3)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6]; unfold ConvexMeasureNs1482.tendstoDef; norm_num
  have core_arithmetic_eq_lem_18972 : ConvexMeasureNs1482.tendstoDef sc 6 = (y ^ 1)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6]; unfold ConvexMeasureNs1482.tendstoDef; norm_num
  have h_step_hyp_56252 : Θ ^ (C + 4) ≤ y := by
    have h1 : (Θ ^ c) ^ ((1 : ℝ) / 729) ≤ y := Real.rpow_le_rpow (by positivity) h_eq_hyp_7168 (by norm_num)
    have h2 : (Θ ^ c) ^ ((1 : ℝ) / 729) = Θ ^ ((c : ℝ) / 729) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have h3 : Θ ^ (((C + 4 : ℕ) : ℝ)) ≤ Θ ^ ((c : ℝ) / 729) := by
      apply Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : (C + 4) * 729 ≤ c)
    rw [Real.rpow_natCast] at h3
    rw [h2] at h1
    linarith
  have hPc : 1 ≤ Θ ^ C := one_le_pow₀ h_le_hyp_10286
  have h_le_hyp_7448 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
  have h_le_hyp_2356 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
  have hy1 : Θ ^ C * Θ ^ 4 ≤ y := by rw [← pow_add]; exact h_step_hyp_56252
  have val_fld_4990 : Θ ^ 4 ≤ Θ ^ C * Θ ^ 4 := le_mul_of_one_le_left (by positivity) hPc
  have h_eq_hyp_934 : Θ ^ C ≤ y := by nlinarith
  have h_le_hyp_12202 : 2 * Θ ^ 2 ≤ Θ ^ 4 := by nlinarith [show Θ ^ 4 = Θ ^ 2 * Θ ^ 2 by ring]
  have hxy : 2 * Θ ^ 2 ≤ y := by linarith
  have h_le_hyp_96 : 100 ≤ y := by nlinarith
  have h_ne_zero_hyp_1786 : y ≤ y ^ 6 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_1436 : 0 ≤ y ^ 6 := by positivity
  have hz : 0 ≤ (y ^ 9)⁻¹ := by positivity
  have a3 : (y ^ 3)⁻¹ = y ^ 6 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have a1 : (y ^ 1)⁻¹ = y ^ 8 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have h_sum_mem_hyp_106 : 80 * y ^ 6 + 4 * Θ ^ C ≤ 84 * y ^ 6 := by linarith
  have h_le_hyp_7412 : 85 * y ^ 7 ≤ y ^ 8 := by
    have e : y ^ 8 = y ^ 7 * y := by ring
    rw [e]
    nlinarith [pow_nonneg hy0.le 7]
  have h_le_hyp_11184 : y ^ 6 ≤ y ^ 7 := by
    have e : y ^ 7 = y ^ 6 * y := by ring
    rw [e]
    nlinarith
  constructor
  · rw [matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_eq_hyp_4658, a3, a1]
    have h_le_hyp_14092 : 0 ≤ y ^ 7 := by positivity
    have linear_recurrence_eq_lem_486 : 80 * y ^ 6 + 4 * Θ ^ C ≤ y ^ 8 := by linarith
    calc 4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹) = (80 * y ^ 6 + 4 * Θ ^ C) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 hz
  · intro x hx0 hx
    rw [matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_eq_hyp_4658, a3, a1]
    have s1 : x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y * (84 * y ^ 6) :=
      mul_le_mul (by linarith) h_sum_mem_hyp_106 (by positivity) (by linarith)
    have key : y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y ^ 8 := by
      have e : y * (84 * y ^ 6) = 84 * y ^ 7 := by ring
      linarith
    calc y ^ 6 * (y ^ 9)⁻¹ + x * (4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹))
        = (y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C)) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right key hz

end ArtinDedekindLSeries.Filter.ConvexMeasureNs2070
