module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1356.CoreArithmeticNs3702

theorem matrix_linear_le_lem_2140 (c₂ : ℕ) {S z k N T β t : ℝ} (hS : 100 ≤ S) (h_step_hyp_21172 : 0 ≤ z) (h_step_hyp_3496 : z ≤ S) (schemes_curves_mem_lem_272 : 1 ≤ k)
    (h_step_hyp_19120 : k ≤ S) (hN : S ^ 20 ≤ N) (h_step_hyp_44056 : N ^ 10 ≤ T) (hT : S ^ 30 ≤ T) (hβ : T ^ 30 ≤ β) (matrix_linear_exists_lem_1318 : 0 ≤ t)
    (ht : t ≤ 2 * z * β) :
    N * (k * (β / (2 * T))) + N * ((S ^ 7)⁻¹ * (10 * t * √(k * z))) +
        (√N * (√(k * (z + 1)) + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * √(k * z)) +
        (√N * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * √(k * N * z)) ≤ k * N * β / S ^ 4 ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
          Real.log (2 * (N * (S ^ c₂ + 2)) / (N ^ 2 * S ^ 10)⁻¹) ≤
        2 * (k * N) * β * S ^ (2 * c₂ + 13) := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_nonempty_hyp_44 : S ≠ 0 := hS0.ne'
  have h_le_hyp_4048 : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
  have val_fld_4070 : 0 < N := by linarith
  have h_ne_zero_hyp_106 : N ≠ 0 := val_fld_4070.ne'
  have h_le_hyp_9640 : 100 ≤ N := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith [one_le_pow₀ (n := 30) hS1]
  have val_fld_2864 : 0 < T := by linarith
  have h_step_hyp_26376 : T ≤ T ^ 30 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_le_hyp_9822 : N ^ 10 ≤ β := by linarith
  have h_le_hyp_2956 : 16 ≤ S ^ 10 := by linarith [le_self_pow₀ (n := 10) hS1 (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h_step_hyp_7394 : √(k * N * z) = √N * √(k * z) := by
      rw [show k * N * z = N * (k * z) by ring, Real.sqrt_mul val_fld_4070.le]
    rw [h_step_hyp_7394]
    have h_le_hyp_9994 : S ^ 10 ≤ √N := by
      have h := Real.sqrt_le_sqrt (show (S ^ 10) ^ 2 ≤ N by rw [← pow_mul]; exact hN)
      rwa [Real.sqrt_sq (by positivity)] at h
    have h_step_hyp_42280 : √N ^ 2 = N := Real.sq_sqrt val_fld_4070.le
    have h_step_hyp_38156 : √(k * z) ≤ S := by
      have h := Real.sqrt_le_sqrt (show k * z ≤ S * S from mul_le_mul h_step_hyp_19120 h_step_hyp_3496 h_step_hyp_21172 hS0.le)
      rwa [Real.sqrt_mul_self hS0.le] at h
    have h_step_hyp_7936 : √(k * (z + 1)) ≤ 2 * S := by
      have h := Real.sqrt_le_sqrt (show k * (z + 1) ≤ (2 * S) ^ 2 by
        have h1 := mul_le_mul h_step_hyp_19120 (show z + 1 ≤ S + 1 by linarith) (by linarith) hS0.le
        have h2 := mul_le_mul_of_nonneg_left hS1 hS0.le
        linarith)
      rwa [Real.sqrt_sq (by positivity)] at h
    set convexMeasureDef_132 := √N with hsN
    set sk := √(k * z) with hsk
    set h_eq_hyp_8744 := √(k * (z + 1)) with h_step_hyp_9830
    have h_le_hyp_14874 : 0 ≤ sk := Real.sqrt_nonneg _
    have h_le_hyp_7548 : 0 ≤ h_eq_hyp_8744 := Real.sqrt_nonneg _
    have h_sqrt_le_hyp_74 : 1 ≤ convexMeasureDef_132 := le_trans (one_le_pow₀ hS1) h_le_hyp_9994
    have htS : t ≤ 2 * S * β := by
      have := mul_le_mul_of_nonneg_right h_step_hyp_3496 h_ne_zero_hyp_1696.le
      linarith
    have h_le_hyp_114 : t * sk ≤ 2 * S ^ 2 * β := by
      have := mul_le_mul htS h_step_hyp_38156 h_le_hyp_14874 (by positivity)
      linarith
    have h_lt_hyp_894 : 0 ≤ 10 * t * sk := by positivity
    have hρ : 10 * t * sk ≤ 20 * S ^ 2 * β := by linarith
    set X := k * N * β / (5 * S ^ 4) with hX
    have h_step_hyp_61424 : 0 ≤ X := by positivity
    have h_le_hyp_7978 : (S ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
    have h_le_hyp_2646 : 0 ≤ (S ^ 7)⁻¹ := by positivity
    have h_eq_hyp_322 : ∀ c : ℝ, c ≤ 20 → c * N * β / S ^ 5 ≤ X := by
      intro c hc
      rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
      have h_le_hyp_11280 : 100 ≤ k * S := by
        have := mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 hS0.le
        linarith
      have h_not_hyp_44 : 0 ≤ N * β * S ^ 4 := by positivity
      have ha := mul_le_mul_of_nonneg_left h_le_hyp_11280 h_not_hyp_44
      have hb := mul_le_mul_of_nonneg_left hc h_not_hyp_44
      have e : N * β * S ^ 4 * (k * S) = k * N * β * S ^ 5 := by ring
      linarith
    have h1 : N * (k * (β / (2 * T))) ≤ X := by
      rw [show N * (k * (β / (2 * T))) = k * N * β / (2 * T) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h_step_hyp_31432 : 100 ≤ S ^ 26 := by linarith [le_self_pow₀ (n := 26) hS1 (by norm_num)]
      have h_le_hyp_10858 : S ^ 30 = S ^ 4 * S ^ 26 := by ring
      have := mul_le_mul_of_nonneg_left h_step_hyp_31432 (by positivity : (0 : ℝ) ≤ S ^ 4)
      linarith
    have h2 : N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ X := by
      calc N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ N * ((S ^ 7)⁻¹ * (20 * S ^ 2 * β)) := by gcongr
        _ = 20 * N * β / S ^ 5 := by field_simp; try ring
        _ ≤ X := h_eq_hyp_322 20 (by norm_num)
    have h3 : (convexMeasureDef_132 * (h_eq_hyp_8744 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk) ≤ X := by
      have h_norm_lt_hyp_22 : 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ = 16 / S ^ 10 by field_simp,
          div_le_one (by positivity)]
        exact h_le_hyp_2956
      have hc : convexMeasureDef_132 * (h_eq_hyp_8744 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 4 * S * convexMeasureDef_132 := by
        have ha : convexMeasureDef_132 * (h_eq_hyp_8744 + (S ^ 7)⁻¹) ≤ convexMeasureDef_132 * (2 * S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h_le_hyp_2658 : convexMeasureDef_132 ≤ S * convexMeasureDef_132 := le_mul_of_one_le_left (by linarith) hS1
        linarith
      have h_eq_hyp_3446 : 400 * S ^ 7 ≤ k * convexMeasureDef_132 := by
        have val_fld_3972 : 400 ≤ S ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hS 3
          norm_num at this
          linarith
        have e : S ^ 10 = S ^ 3 * S ^ 7 := by ring
        have h1 := mul_le_mul_of_nonneg_right val_fld_3972 (by positivity : (0 : ℝ) ≤ S ^ 7)
        have h2 := mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 (by linarith : (0 : ℝ) ≤ convexMeasureDef_132)
        linarith
      calc (convexMeasureDef_132 * (h_eq_hyp_8744 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk)
          ≤ (4 * S * convexMeasureDef_132) * (20 * S ^ 2 * β) := mul_le_mul hc hρ h_lt_hyp_894 (by positivity)
        _ ≤ X := by
          rw [hX, le_div_iff₀ (by positivity), ← h_step_hyp_42280]
          have hb : 0 ≤ convexMeasureDef_132 * β := by positivity
          have := mul_le_mul_of_nonneg_right h_eq_hyp_3446 hb
          linarith
    have h4 : (convexMeasureDef_132 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (convexMeasureDef_132 * sk)) ≤ X := by
      have hA : 1 ≤ convexMeasureDef_132 * (S ^ 7)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have : S ^ 7 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
        linarith
      have hB : 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 4 * N * (N ^ 2 * S ^ 10)⁻¹ = 4 / (N * S ^ 10) by field_simp; try ring,
          div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by linarith)
          (by positivity : (0 : ℝ) ≤ S ^ 10)
        linarith
      have hc : convexMeasureDef_132 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 2 * (convexMeasureDef_132 * (S ^ 7)⁻¹) := by linarith
      have hd : t * (convexMeasureDef_132 * sk) ≤ convexMeasureDef_132 * (2 * S ^ 2 * β) := by
        rw [show t * (convexMeasureDef_132 * sk) = convexMeasureDef_132 * (t * sk) by ring]
        exact mul_le_mul_of_nonneg_left h_le_hyp_114 (by linarith)
      calc (convexMeasureDef_132 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (convexMeasureDef_132 * sk))
          ≤ (2 * (convexMeasureDef_132 * (S ^ 7)⁻¹)) * (convexMeasureDef_132 * (2 * S ^ 2 * β)) :=
            mul_le_mul hc hd (by positivity) (by positivity)
        _ = 4 * N * β / S ^ 5 := by rw [← h_step_hyp_42280]; field_simp; try ring
        _ ≤ X := h_eq_hyp_322 4 (by norm_num)
    have matrix_linear_eq_lem_8308 : k * N * β / S ^ 4 = 5 * X := by rw [hX]; field_simp; try ring
    rw [matrix_linear_eq_lem_8308]
    linarith
  · set y := S ^ c₂ with hy
    have hy1 : 1 ≤ y := one_le_pow₀ hS1
    have deriv_coeff_nat_deg_le_lem_6 : S ^ (2 * c₂ + 13) = y ^ 2 * S ^ 13 := by rw [hy]; ring
    have hx : 2 * (N * (y + 2)) / (N ^ 2 * S ^ 10)⁻¹ = 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      rw [div_inv_eq_mul]; ring
    rw [hx, deriv_coeff_nat_deg_le_lem_6]
    have diff_on_diff_exists_lem_8 : Real.log (2 * N ^ 3 * (y + 2) * S ^ 10) ≤ 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * N ^ 3 * (y + 2) * S ^ 10)
      linarith
    have prop_fld_854 : 36000 ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) h_le_hyp_9640 3
      norm_num at this
      linarith
    have val_fld_5110 : N ^ 7 ≤ N ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_lt_hyp_2202 : 36000 * N ^ 4 ≤ β := by
      have : 36000 * N ^ 4 ≤ N ^ 3 * N ^ 4 :=
        mul_le_mul_of_nonneg_right prop_fld_854 (by positivity)
      have e : N ^ 3 * N ^ 4 = N ^ 7 := by ring
      linarith
    have hyy' : y ≤ y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith : (0 : ℝ) ≤ y)
      nlinarith
    have h_step_hyp_19990 : (y + 2) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
    have h_le_hyp_9102 : 1 ≤ S ^ 13 := one_le_pow₀ hS1
    have h_le_hyp_3308 : y ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 ≤ y ^ 2 * S ^ 13 := le_mul_of_one_le_right (by positivity) h_le_hyp_9102
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) schemes_curves_mem_lem_272
      linarith [hyy']
    have core_arithmetic_eq_lem_1694 : y ^ 2 * S ^ 10 ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 * S ^ 10 ≤ y ^ 2 * S ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) (by positivity)
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) schemes_curves_mem_lem_272
      linarith
    have h_not_hyp_44 : 0 ≤ N * β := by positivity
    calc N * (β * y) + N * 2000 * (N * (y + 2)) * Real.log (2 * N ^ 3 * (y + 2) * S ^ 10)
        ≤ N * (β * y) + N * 2000 * (N * (y + 2)) * (2 * N ^ 3 * (y + 2) * S ^ 10) := by
          gcongr
      _ = N * β * y + 4000 * N ^ 5 * (y + 2) ^ 2 * S ^ 10 := by ring
      _ ≤ N * β * y + 36000 * N ^ 4 * (N * y ^ 2 * S ^ 10) := by
          have := mul_le_mul_of_nonneg_left h_step_hyp_19990 (by positivity : (0 : ℝ) ≤ 4000 * N ^ 5 * S ^ 10)
          linarith
      _ ≤ N * β * y + β * (N * y ^ 2 * S ^ 10) := by gcongr
      _ ≤ 2 * (k * N) * β * (y ^ 2 * S ^ 13) := by
          have h1 := mul_le_mul_of_nonneg_left h_le_hyp_3308 h_not_hyp_44
          have h2 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1694 h_not_hyp_44
          linarith

end ArtinDedekindLSeries.ConvexMeasureNs1356.CoreArithmeticNs3702
