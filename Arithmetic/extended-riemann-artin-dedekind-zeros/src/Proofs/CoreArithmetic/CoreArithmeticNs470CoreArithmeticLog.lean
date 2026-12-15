module

public import Proofs.CoreArithmetic.CoreArithmeticNs470SqrtLe26

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.CoreArithmeticNs470

theorem core_arithmetic_prop_of_log_sqrt_lem {k : ℕ} (hk : 1 ≤ k) {c zmodDef_58 : ℕ} {C R₀ t s Θ M a H T : ℝ} (ht : 0 < t) (primeSpectrumIdealPrimeDef : t = s ^ 2)
    (hs1 : 1 ≤ s) (matrix_linear_exists_of_surj_lem : (k : ℝ) ≤ s) (h_le_hyp_4388 : 100 ≤ Θ) (hM1 : 1 ≤ M) (h_le_hyp_9172 : C ≤ Θ ^ zmodDef_58)
    (h_step_hyp_8302 : 10 ^ 8 * Θ ^ (zmodDef_58 + 3) ≤ Θ ^ c) (h_step_hyp_27476 : 10 ^ 8 * Θ ^ (zmodDef_58 + 5) ≤ Θ ^ c) (h_mem_hyp_2636 : (k : ℝ) ≤ T)
    (h_log_height_hyp_12 : Real.log T ≤ Θ) (hρ : R₀ ≤ 207 * Θ ^ 2 * Real.sqrt M * t) (hR1 : 1 ≤ R₀) (polynomial_rings_lt_lem_106 : 1 ≤ a)
    (matrix_linear_eq_lem_2406 : a ≤ 2) (h_le_hyp_1782 : 1 ≤ H) (h_step_hyp_14410 : Real.log (2 * H) ≤ 2 * Θ)
    (h_step_hyp_39216 : k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t) :
    C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤ k * t * (M * Θ ^ c * t) / 4 ∧
      C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤ k * t * (M * Θ ^ c * t) / 4 := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have prop_fld_1538 : (0 : ℝ) ≤ M := by linarith
  have h_sqrt_card_eq_hyp_2 := Real.sqrt_nonneg M
  have h_le_hyp_6800 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt prop_fld_1538
  have h_sqrt_hyp_6 : Real.sqrt M ≤ M := sqrt_le_lem_156 hM1
  have h_le_hyp_8116 : 0 ≤ Θ ^ zmodDef_58 := pow_nonneg h_le_hyp_6660.le _
  have h_le_hyp_366 : 0 ≤ (k : ℝ) * M * t ^ 2 := by positivity
  have h_lt_hyp_894 : 0 ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by positivity
  have coreArithmeticDef_1016 : (k : ℝ) * t * (M * Θ ^ c * t) / 4 = Θ ^ c * (k * M * t ^ 2) / 4 := by ring
  constructor
  · have h_step_hyp_3990 : 0 ≤ Real.log (Real.exp 1 * k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hlk : Real.log (Real.exp 1 * k) ≤ 2 * Θ := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt (by linarith)), Real.log_exp]
      have := Real.log_le_log (by linarith) h_mem_hyp_2636
      linarith
    have hy0 : 0 ≤ (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h_step_hyp_3990
    have hy : (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤
        k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ) := by
      have core_arithmetic_le_lem_4728 : (2 * R₀) ^ 2 ≤ (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have core_arithmetic_le_lem_2850 := mul_le_mul core_arithmetic_le_lem_4728 hlk h_step_hyp_3990 (sq_nonneg _)
      have core_arithmetic_le_lem_3670 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_2850 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hC := mul_le_mul h_le_hyp_9172 hy hy0 h_le_hyp_8116
    have zmodDef_270 : Θ ^ zmodDef_58 * ((k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ)) =
        342792 * Θ ^ (zmodDef_58 + 5) * (k * M * t ^ 2) := by
      calc _ = 342792 * (Θ ^ zmodDef_58 * Θ ^ 5) * (k * (Real.sqrt M * Real.sqrt M) * t ^ 2) := by ring
        _ = _ := by rw [h_le_hyp_6800, ← pow_add]
    have h_le_hyp_14844 := mul_le_mul_of_nonneg_right h_step_hyp_27476 h_le_hyp_366
    have h_le_hyp_11738 := mul_nonneg (pow_nonneg h_le_hyp_6660.le (zmodDef_58 + 5)) h_le_hyp_366
    have polynomialRingsDef_244 : C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) =
        C * ((k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k)) := by ring
    rw [polynomialRingsDef_244, coreArithmeticDef_1016]
    linarith only [hC, zmodDef_270, h_le_hyp_14844, h_le_hyp_11738]
  · have h_le_hyp_7734 : (1 : ℝ) ≤ 2 * a * H := by nlinarith
    have h_step_hyp_11106 : (1 : ℝ) ≤ k * (2 * R₀) := by nlinarith
    have diff_on_diff_exists_lem_8 : Real.log (2 * a * H * k * (2 * R₀)) = Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      rw [show (2 : ℝ) * a * H * k * (2 * R₀) = (2 * a * H) * (k * (2 * R₀)) by ring,
        Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have val_fld_1682 : Real.log (2 * a * H) ≤ 3 * Θ := by
      have e1 : Real.log (2 * a * H) ≤ Real.log (2 * (2 * H)) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_mul (x := 2) (y := 2 * H)  (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have h_le_hyp_14672 : (k : ℝ) * (2 * R₀) ≤ t ^ 2 := by
      have core_arithmetic_le_lem_4728 : (k : ℝ) * (2 * R₀) ≤ k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have core_arithmetic_le_lem_3670 := mul_le_mul_of_nonneg_right h_step_hyp_39216 ht.le
      have e : (k : ℝ) * (2 * (207 * Θ ^ 2 *  Real.sqrt M * t)) = k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) * t := by
        ring
      have e2 : t * t = t ^ 2 := by ring
      linarith
    have hlt : Real.log (k * (2 * R₀)) ≤ 4 *  s := by
      have e1 : Real.log (k * (2 * R₀)) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) h_le_hyp_14672
      have e2 : Real.log (t ^ 2) = 4 * Real.log s := by
        rw [primeSpectrumIdealPrimeDef, ← pow_mul, Real.log_pow]
        norm_num
      have matrix_linear_eq_lem_9940 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      have := Real.log_nonneg h_le_hyp_7734
      have := Real.log_nonneg h_step_hyp_11106
      linarith
    have hc1 : 0 ≤ (k : ℝ) ^ 2 * (2 * (207 *  Θ ^ 2 * Real.sqrt M * t)) := by positivity
    have hy0 : 0 ≤ (k : ℝ) ^ 2 * (2 * R₀) *   Real.log (2 * a * H * k * (2 * R₀)) := by
      rw [diff_on_diff_exists_lem_8]
      exact mul_nonneg (by positivity) h_ne_zero_hyp_608
    have hy : (k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤
        k ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s) := by
      rw [diff_on_diff_exists_lem_8]
      have core_arithmetic_le_lem_4728 : Real.log (2 * a * H) + Real.log (k * (2 * R₀)) ≤ 3 * Θ + 4 * s := by linarith
      have core_arithmetic_le_lem_2850 := mul_le_mul (mul_le_mul_of_nonneg_left
        (show 2 * R₀ ≤ 2 * (207 * Θ ^ 2 * Real.sqrt M * t) by linarith) (sq_nonneg (k : ℝ))) core_arithmetic_le_lem_4728 h_ne_zero_hyp_608 hc1
      linarith
    have hC := mul_le_mul h_le_hyp_9172 hy hy0 h_le_hyp_8116
    have core_arithmetic_le_lem_3670 : 3 * Θ + 4 * s ≤ 7 * Θ * s := by nlinarith
    have core_arithmetic_le_lem_3792 := mul_le_mul matrix_linear_exists_of_surj_lem h_sqrt_hyp_6 h_sqrt_card_eq_hyp_2 (by linarith)
    have c1 : 0 ≤ Θ ^ zmodDef_58 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) := mul_nonneg h_le_hyp_8116 hc1
    have mvpolyPolyDef_950 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3670 c1
    have e1 : Θ ^ zmodDef_58 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (7 * Θ * s) =
        2898 * Θ ^ (zmodDef_58 + 3) * (k * t * s) * (k * Real.sqrt M) := by ring
    have c2 : 0 ≤ 2898 * Θ ^ (zmodDef_58 + 3) * ((k : ℝ) * t * s) := by
      have := pow_nonneg h_le_hyp_6660.le (zmodDef_58 + 3)
      have : 0 ≤ (k : ℝ) * t * s := by positivity
      positivity
    have core_arithmetic_eq_lem_9840 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3792 c2
    have e2 : 2898 * Θ ^ (zmodDef_58 + 3) * ((k : ℝ) * t * s) * (s * M) = 2898 * Θ ^ (zmodDef_58 + 3) * (k * M * t ^ 2) := by
      rw [show t ^ 2 = t * s ^ 2 by rw [← primeSpectrumIdealPrimeDef]; ring]
      ring
    have h_mem_hyp_4052 := mul_le_mul_of_nonneg_right h_step_hyp_8302 h_le_hyp_366
    have hn3 := mul_nonneg (pow_nonneg h_le_hyp_6660.le (zmodDef_58 + 3)) h_le_hyp_366
    have polynomialRingsDef_244 : C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) =
        C * ((k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀))) := by ring
    have core_arithmetic_le_lem_5014 : Θ ^ zmodDef_58 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s)) =
        Θ ^ zmodDef_58 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (3 * Θ + 4 * s) := by ring
    rw [polynomialRingsDef_244, coreArithmeticDef_1016]
    linarith only [hC, core_arithmetic_le_lem_5014, mvpolyPolyDef_950, e1, core_arithmetic_eq_lem_9840, e2, h_mem_hyp_4052, hn3]

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.CoreArithmeticNs470
