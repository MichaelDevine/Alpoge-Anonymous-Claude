module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1358

theorem log_le_lem_528 {c r ρ H t : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr : r ≤ ρ) (h_le_hyp_9498 : 3 ≤ ρ) (hH : 1 ≤ H)
    (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ Real.log H) :
    c * r ^ 2 * (Real.log (2 * H * (r + 1)) + t) ≤ 4 * c * ρ ^ 2 * Real.log (2 * H * ρ) := by
  have h_ne_zero_hyp_280 : 0 < H := by linarith
  have h_le_hyp_5820 : (1 : ℝ) ≤ 2 * H * ρ := by nlinarith only [hH, h_le_hyp_9498]
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * H * ρ) := Real.log_nonneg h_le_hyp_5820
  have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log (2 * H * ρ) := Real.log_le_log (by norm_num) (by nlinarith only [hH, h_le_hyp_9498])
  have h_log_le_hyp_1004 : Real.log (2 * H * (r + 1)) ≤ 2 * Real.log (2 * H * ρ) := by
    have hA : Real.log (2 * H * (r + 1)) ≤ Real.log (2 * (2 * H * ρ)) :=
      Real.log_le_log (by positivity) (by nlinarith only [hH, h_le_hyp_9498, hr, h_ne_zero_hyp_280])
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (by nlinarith only [hH, h_le_hyp_9498] : (0 : ℝ) < 2 * H * ρ))] at hA
    linarith
  have h_log_hyp_368 : Real.log H ≤ Real.log (2 * H * ρ) := Real.log_le_log h_ne_zero_hyp_280 (by nlinarith only [hH, h_le_hyp_9498])
  have hsq : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hsum : Real.log (2 * H * (r + 1)) + t ≤ 3 * Real.log (2 * H * ρ) := by linarith
  have h_step_hyp_1454 : 0 ≤ Real.log (2 * H * (r + 1)) + t := by
    have h1 : 0 ≤ Real.log (2 * H * (r + 1)) := Real.log_nonneg (by nlinarith only [hH, hr0])
    linarith
  calc c * r ^ 2 * (Real.log (2 * H * (r + 1)) + t) ≤ c * ρ ^ 2 * (3 * Real.log (2 * H * ρ)) := by gcongr
    _ ≤ 4 * c * ρ ^ 2 * Real.log (2 * H * ρ) := by
        nlinarith only [hc, h_le_hyp_4022, mul_nonneg hc (sq_nonneg ρ), mul_nonneg (mul_nonneg hc (sq_nonneg ρ)) h_le_hyp_4022]

theorem exp_le_lem_82 {S c d r b H : ℝ} (hS : 100 ≤ S) (hc : c ≤ S) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ S) (hr0 : 0 ≤ r)
    (hr1 : r = 0 ∨ 1 ≤ r) (hr : r ≤ S) (hb : b ≤ S) (hH : 1 ≤ H) (h_log_hyp_368 : Real.log H ≤ S) :
    d * (2 * r * (b + c * r ^ 2 * Real.log (2 * H * r))) ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
  have hS0 : 0 < S := by linarith
  have h_ne_zero_hyp_280 : 0 < H := by linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 * H * r) ≤ 3 * S := by
    rcases eq_or_lt_of_le hr0 with h0 | h0
    · rw [← h0]; simp; linarith
    · have h2 : Real.log (2 * H * r) = Real.log 2 + Real.log H + Real.log r := by
        rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_ne_zero_hyp_280.ne']
      have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h4 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos h0
      linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * H * r) := by
    rcases hr1 with h0 | h1
    · rw [h0]; simp
    · exact Real.log_nonneg (by nlinarith)
  have core_arithmetic_prop_lem_2620 : b + c * r ^ 2 * Real.log (2 * H * r) ≤ S + 3 * S ^ 3 * S := by
    have h1 : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have h2 : r ^ 2 * Real.log (2 * H * r) ≤ S ^ 2 * (3 * S) := mul_le_mul h1 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (sq_nonneg _)
    have h3 : c * (r ^ 2 * Real.log (2 * H * r)) ≤ S * (S ^ 2 * (3 * S)) :=
      mul_le_mul hc h2 (mul_nonneg (sq_nonneg _) h_log_le_hyp_998) hS0.le
    have h4 : S * (S ^ 2 * (3 * S)) = 3 * S ^ 3 * S := by ring
    have h5 : c * r ^ 2 * Real.log (2 * H * r) = c * (r ^ 2 * Real.log (2 * H * r)) := by ring
    linarith only [hb, h3, h4, h5]
  have h_log_le_hyp_1170 : 2 * r * (b + c * r ^ 2 * Real.log (2 * H * r)) ≤ 2 * S * (S + 3 * S ^ 3 * S) := by
    calc 2 * r * (b + c * r ^ 2 * Real.log (2 * H * r)) ≤ 2 * r * (S + 3 * S ^ 3 * S) :=
          mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by positivity)
      _ ≤ 2 * S * (S + 3 * S ^ 3 * S) := by gcongr
  calc d * (2 * r * (b + c * r ^ 2 * Real.log (2 * H * r))) ≤ d * (2 * S * (S + 3 * S ^ 3 * S)) :=
        mul_le_mul_of_nonneg_left h_log_le_hyp_1170 core_arithmetic_exists_lem_828
    _ ≤ S * (2 * S * (S + 3 * S ^ 3 * S)) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = 2 * S ^ 2 * (S + 3 * S ^ 4) := by ring

theorem core_arithmetic_le_lem_3470 {S δ r X Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hr0 : 0 ≤ r) (hr : r ≤ S)
    (hX : X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4)) (hΛ : S ^ 20 ≤ Λ) : 16 * r * X / δ ^ 2 / (1 * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [one_mul, div_div, div_le_iff₀ (by positivity)]
  have h_le_hyp_10120 : (10 : ℝ) ^ 20 ≤ S ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ S ^ 10 := pow_le_pow_left₀ (by norm_num) hS 10
  have h_abs_le_hyp_62 : 1 ≤ S ^ 3 * δ ^ 3 := by
    have h1 : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (S * δ) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = S ^ 3 * δ ^ 3 := by ring
  have hB0 : 0 ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by positivity
  have hrX : 16 * r * X ≤ 16 * S * (2 * S ^ 2 * (S + 3 * S ^ 4)) := by
    rcases le_or_gt X 0 with h_step_hyp_61424 | h_step_hyp_61424
    · have : 16 * r * X ≤ 0 := by nlinarith
      have : 0 ≤ 16 * S * (2 * S ^ 2 * (S + 3 * S ^ 4)) := by positivity
      linarith
    · have h1 : 16 * r * X ≤ 16 * S * X := by nlinarith
      have h2 : 16 * S * X ≤ 16 * S * (2 * S ^ 2 * (S + 3 * S ^ 4)) := by nlinarith
      linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : 16 * S * (2 * S ^ 2 * (S + 3 * S ^ 4)) ≤ S ^ 17 := by
    have h_le_hyp_13868 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h5 : 16 * S * (2 * S ^ 2 * (S + 3 * S ^ 4)) ≤ 128 * S ^ 7 := by
      have : 16 * S * (2 * S ^ 2 * (S + 3 * S ^ 4)) = 32 * S ^ 4 + 96 * S ^ 7 := by ring
      rw [this]; linarith
    have core_arithmetic_eq_lem_23628 : 128 * S ^ 7 ≤ S ^ 10 * S ^ 7 := by nlinarith [pow_pos hS0 7]
    calc _ ≤ 128 * S ^ 7 := h5
      _ ≤ S ^ 10 * S ^ 7 := core_arithmetic_eq_lem_23628
      _ = S ^ 17 := by ring
  have hfin : S ^ 17 ≤ δ * (δ ^ 2 * Λ) := by
    calc S ^ 17 = S ^ 20 / S ^ 3 := by rw [eq_div_iff (by positivity)]; ring
      _ ≤ Λ / S ^ 3 := by gcongr
      _ ≤ Λ * δ ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      _ = δ * (δ ^ 2 * Λ) := by ring
  linarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1358
