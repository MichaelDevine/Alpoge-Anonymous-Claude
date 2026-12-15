module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace AnalyticZeroFree.CoreArithmeticNs198

open Filter

theorem log_le_lem_378 {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∀ Y₀ ζ : ℝ, x ^ A ≤ Y₀ → x ^ (-(A / (3 * d))) ≤ ζ →
      Real.log (2 * Y₀) ≤ ε * Y₀ * ζ ^ (d + 1) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 : ∀ᶠ Y : ℝ in atTop, Real.log Y ≤ ε / 2 * Y ^ ((1 : ℝ) / 3) := by
    have hb := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound hε2
    filter_upwards [hb, eventually_ge_atTop 1] with Y hY h_le_hyp_11368
    have hl : 0 ≤ Real.log Y := Real.log_nonneg h_le_hyp_11368
    have hp : 0 ≤ Y ^ ((1 : ℝ) / 3) := by positivity
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hp] at hY
  have h2 : ∀ᶠ Y : ℝ in atTop, Real.log 2 ≤ ε / 2 * Y ^ ((1 : ℝ) / 3) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop hε2).eventually_ge_atTop _
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_gt_atTop 0)))
  filter_upwards [(tendsto_rpow_atTop hA).eventually_ge_atTop T, eventually_ge_atTop 1]
    with x h_step_hyp_16180 hx1 Y₀ ζ hY hζ
  obtain ⟨h_eq_hyp_1020, polynomial_rings_mem_of_mvpoly_poly_lem_170, h_mem_hyp_2608⟩ := hT Y₀ (h_step_hyp_16180.trans hY)
  have hx0 : 0 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 * Y₀) ≤ ε * Y₀ ^ ((1 : ℝ) / 3) := by
    rw [Real.log_mul two_ne_zero h_mem_hyp_2608.ne']
    linarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have matrix_linear_eq_lem_5150 : -(2 * A / 3) ≤ -(A / (3 * d)) * ((d : ℝ) + 1) := by
    have e1 : A / (3 * d) * d = A / 3 := by field_simp
    have e2 : A / (3 * d) ≤ A / 3 :=
      div_le_div_of_nonneg_left hA.le (by norm_num) (by linarith)
    have matrix_linear_eq_lem_9940 : -(A / (3 * d)) * ((d : ℝ) + 1) = -(A / (3 * d) * d) - A / (3 * d) := by ring
    rw [matrix_linear_eq_lem_9940, e1]
    linarith
  have hz : x ^ (-(2 * A / 3)) ≤ ζ ^ (d + 1) := by
    have deriv_coeff_nat_deg_le_lem_6 : (x ^ (-(A / (3 * d)))) ^ (d + 1) ≤ ζ ^ (d + 1) := by gcongr
    have hrw : (x ^ (-(A / (3 * d)))) ^ (d + 1) = x ^ (-(A / (3 * d)) * ((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      push_cast
      ring_nf
    rw [hrw] at deriv_coeff_nat_deg_le_lem_6
    exact (Real.rpow_le_rpow_of_exponent_le hx1 matrix_linear_eq_lem_5150).trans deriv_coeff_nat_deg_le_lem_6
  have h_step_hyp_36490 : Y₀ ^ ((1 : ℝ) / 3) ≤ Y₀ * x ^ (-(2 * A / 3)) := by
    have hxa : 0 < x ^ (2 * A / 3) := Real.rpow_pos_of_pos hxp _
    rw [Real.rpow_neg hx0, ← div_eq_mul_inv, le_div_iff₀ hxa]
    have matrix_linear_eq_lem_662 : x ^ (2 * A / 3) = (x ^ A) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul hx0]
      ring_nf
    have matrix_linear_eq_lem_8308 : (x ^ A) ^ ((2 : ℝ) / 3) ≤ Y₀ ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have core_arithmetic_eq_lem_18972 : Y₀ ^ ((1 : ℝ) / 3) * Y₀ ^ ((2 : ℝ) / 3) = Y₀ := by
      rw [← Real.rpow_add h_mem_hyp_2608]
      norm_num
    have hc : 0 ≤ Y₀ ^ ((1 : ℝ) / 3) := by positivity
    calc Y₀ ^ ((1 : ℝ) / 3) * x ^ (2 * A / 3)
        ≤ Y₀ ^ ((1 : ℝ) / 3) * Y₀ ^ ((2 : ℝ) / 3) := by
          rw [matrix_linear_eq_lem_662]; exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_8308 hc
      _ = Y₀ := core_arithmetic_eq_lem_18972
  calc Real.log (2 * Y₀) ≤ ε * Y₀ ^ ((1 : ℝ) / 3) := diff_on_diff_exists_lem_8
    _ ≤ ε * (Y₀ * x ^ (-(2 * A / 3))) := mul_le_mul_of_nonneg_left h_step_hyp_36490 hε.le
    _ ≤ ε * (Y₀ * ζ ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz h_mem_hyp_2608.le) hε.le
    _ = ε * Y₀ * ζ ^ (d + 1) := by ring


end AnalyticZeroFree.CoreArithmeticNs198
