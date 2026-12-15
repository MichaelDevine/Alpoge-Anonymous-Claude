module

public import Proofs.CoreArithmetic.CoreArithmeticNs3222Base

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

theorem height_2 {a ρ rr ν o h_step_hyp_550 M M' R₀ C₁ C₃ : ℝ} (ha : a = 7 / 5 * h) (h_le_hyp_10326 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hM' : M' = M * (rr + 1)) (hM1 : 1 ≤ M) (h_lt_hyp_468 : 0 ≤ ν) (h_step_hyp_35664 : ν ^ 2 ≤ M * h_step_hyp_550) (h_le_hyp_1724 : 0 ≤ o) (h_le_hyp_1830 : o ≤ 1)
    (h_lt_hyp_2170 : 0 ≤ rr) (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426) (h_le_hyp_8290 : R₀ = 0 ∨ 1 ≤ R₀) (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3)
    (h_le_hyp_14616 : R₀ ≤ h * T) (hC₁ : |C₁| ≤ K) :
    C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 + C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) +
        C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤
      (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (h_step_hyp_550 + 1) := by
  have hT := b.artin_galois_le_lem_1846
  have h_step_hyp_26740 := b.core_arithmetic_le_lem_2842
  have hΘ := b.core_arithmetic_le_lem_686
  have h_le_hyp_9086 := b.core_arithmetic_le_lem_522
  have hK1 := b.prop_fld_420
  have hK0 : 0 ≤ K := by linarith
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_le_hyp_3296 : 0 ≤ |C₁| := abs_nonneg _
  have h_eq_hyp_6270 : 0 ≤ h_step_hyp_550 := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg ν]
  have h_le_hyp_13774 : 1 ≤ M' := by rw [hM']; nlinarith
  have hP1 : 1 ≤ M' * ρ * (h_step_hyp_550 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_hyp_13774 h_le_hyp_10326) (by linarith)
  have h_le_hyp_3182 : h ≤ h * M' * ρ * (h_step_hyp_550 + 1) := by
    have e : h * M' * ρ * (h_step_hyp_550 + 1) = h * (M' * ρ * (h_step_hyp_550 + 1)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by linarith) hP1
  have h_step_hyp_61424 : 0 ≤ h * M' * ρ * (h_step_hyp_550 + 1) := by linarith
  have hsq : (ν + o + 1) ^ 2 ≤ 3 * (ν ^ 2 + o ^ 2 + 1) := by
    nlinarith [sq_nonneg (ν - o), sq_nonneg (ν - 1), sq_nonneg (o - 1)]
  have h_step_hyp_43854 : o ^ 2 ≤ 1 := by nlinarith
  have h_le_hyp_2450 : 0 ≤ M * h_step_hyp_550 := mul_nonneg (by linarith) h_eq_hyp_6270
  have hS : (ν + o + 1) ^ 2 ≤ 6 * M * (h_step_hyp_550 + 1) := by nlinarith
  have h_le_hyp_14952 : 0 ≤ 7 / 5 * h * ρ * (rr + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hQ : 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (h * M' * ρ * (h_step_hyp_550 + 1)) := by
    rw [hM']
    calc 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 7 / 5 * h * ρ * (rr + 1) * (6 * M * (h_step_hyp_550 + 1)) :=
          mul_le_mul_of_nonneg_left hS h_le_hyp_14952
      _ = 42 / 5 * (h * (M * (rr + 1)) * ρ * (h_step_hyp_550 + 1)) := by ring
  have core_arithmetic_eq_lem_1284 : C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (|C₁| * (h * M' * ρ * (h_step_hyp_550 + 1))) := by
    have h_ne_zero_hyp_604 : 0 ≤ a * ρ * (rr + 1) * (ν + o + 1) ^ 2 := by
      rw [ha]
      exact mul_nonneg h_le_hyp_14952 (sq_nonneg _)
    calc C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 = C₁ * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := by ring
      _ ≤ |C₁| * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_hyp_604
      _ ≤ |C₁| * (42 / 5 * (h * M' * ρ * (h_step_hyp_550 + 1))) := mul_le_mul_of_nonneg_left (by rw [ha]; exact hQ) h_le_hyp_3296
      _ = 42 / 5 * (|C₁| * (h * M' * ρ * (h_step_hyp_550 + 1))) := by ring
  have hb2 : K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ ^ 8 := by
    have h_le_hyp_7448 : 0 ≤ Θ ^ 4 := pow_nonneg h_le_hyp_6660 4
    have hpos : 0 ≤ 12 * K * Θ ^ 4 + 1 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) h_le_hyp_7448) zero_le_one
    have s0 : 12 * K * Θ ^ 4 + 1 ≤ 12 * Θ * Θ ^ 4 + 1 := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_9086 h_le_hyp_7448]
    have s1 : K * (12 * K * Θ ^ 4 + 1) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) := mul_le_mul h_le_hyp_9086 s0 hpos h_le_hyp_6660
    have witt_subspace_eq_lem_2272 : Θ ^ 2 ≤ Θ ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have witt_subspace_eq_lem_3180 : 100 * Θ ^ 7 ≤ Θ ^ 8 := by
      have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg h_le_hyp_6660 7)
    have witt_subspace_le_lem_560 : 0 ≤ Θ ^ 7 := pow_nonneg h_le_hyp_6660 7
    calc K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) * (2 * Θ) :=
          mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = 24 * Θ ^ 7 + 2 * Θ ^ 2 := by ring
      _ ≤ Θ ^ 8 := by linarith
  have h_le_hyp_11058 : Θ ^ 8 ≤ h := ((b.core_arithmetic_le_lem_5556 (by norm_num)).trans b.log_le_lem_1548).trans b.log_le_lem_1484
  have polynomial_rings_eq_lem_2624 : C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) ≤ h * M' * ρ * (h_step_hyp_550 + 1) := by
    rcases h_le_hyp_8290 with h0 | h1
    · rw [h0]
      simp only [mul_zero, zero_mul, zero_div]
      exact h_step_hyp_61424
    have hD : 140 ≤ a * ρ := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left h_le_hyp_10326 (by linarith : (0 : ℝ) ≤ 7 / 5 * h)
      linarith [b.log_le_lem_1484]
    have h_le_hyp_4022 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
    have hL : Real.log (2 * R₀) ≤ 2 * Θ := by
      have l1 : Real.log (2 * R₀) ≤ Real.log (2 * (h * T)) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) b.log_le_lem_1470.ne'] at l1
      have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [b.log_le_lem_906, b.prop_fld_430, b.prop_fld_1494]
    have h_step_hyp_34740 : R₀ / (a * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (12 * K * Θ ^ 4 + 1) * (a * ρ) = a * ρ * (12 * K * Θ ^ 4) + a * ρ := by ring
      rw [e]
      linarith
    have h_finrank_le_hyp_140 : 0 ≤ R₀ / (a * ρ) := div_nonneg (by linarith) (by linarith)
    have h_mem_hyp_2608 : 0 ≤ R₀ / (a * ρ) * Real.log (2 * R₀) := mul_nonneg h_finrank_le_hyp_140 h_le_hyp_4022
    have hY : R₀ / (a * ρ) * Real.log (2 * R₀) ≤ (12 * K * Θ ^ 4 + 1) * (2 * Θ) :=
      mul_le_mul h_step_hyp_34740 hL h_le_hyp_4022 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg h_le_hyp_6660 4)) zero_le_one)
    calc C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) = C₁ * (R₀ / (a * ρ) * Real.log (2 * R₀)) := by ring
      _ ≤ |C₁| * (R₀ / (a * ρ) * Real.log (2 * R₀)) := mul_le_mul_of_nonneg_right (le_abs_self _) h_mem_hyp_2608
      _ ≤ K * ((12 * K * Θ ^ 4 + 1) * (2 * Θ)) := mul_le_mul hC₁ hY h_mem_hyp_2608 hK0
      _ = K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) := by ring
      _ ≤ h * M' * ρ * (h_step_hyp_550 + 1) := (hb2.trans h_le_hyp_11058).trans h_le_hyp_3182
  have h_log_le_hyp_530 : 0 ≤ Real.log (h * T ^ 2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 (one_le_pow₀ (by linarith)))
  have h_ne_zero_hyp_832 : Real.log (h * T ^ 2) ≤ 2 * Θ := by
    have e : h * T ^ 2 = (h * T) * T := by ring
    rw [e, Real.log_mul b.log_le_lem_1470.ne' (by linarith)]
    linarith [b.log_le_lem_906, b.log_le_lem_772, b.prop_fld_430]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have norm_le_lem_480 : (rr + 1) ^ 2 ≤ (2 * Θ) ^ 2 := pow_le_pow_left₀ hr1 (by linarith [b.prop_fld_430, b.prop_fld_1494]) 2
  have val_fld_1694 : 0 ≤ T ^ 6 := pow_nonneg val_fld_2864 6
  have h_diff_hyp : 0 ≤ (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) val_fld_1694) h_log_le_hyp_530
  have IsConvexMeasureExistsPred82 : (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ (2 * Θ) ^ 2 * T ^ 6 * (2 * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right norm_le_lem_480 val_fld_1694) h_ne_zero_hyp_832 h_log_le_hyp_530 (mul_nonneg (sq_nonneg _) val_fld_1694)
  have h_mem_hyp_4052 : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) ≤ T ^ 7 := by
    have e : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) = 8 * K * Θ ^ 3 * T ^ 6 := by ring
    have h_le_hyp_2042 : 0 ≤ Θ ^ 3 := pow_nonneg h_le_hyp_6660 3
    have a1 : 8 * K * Θ ^ 3 ≤ 8 * Θ * Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_9086 h_le_hyp_2042
      calc 8 * K * Θ ^ 3 = 8 * (K * Θ ^ 3) := by ring
        _ ≤ 8 * (Θ * Θ ^ 3) := by linarith
        _ = 8 * Θ * Θ ^ 3 := by ring
    have a2 : 8 * Θ * Θ ^ 3 ≤ Θ ^ 5 := by
      have matrix_linear_eq_lem_8308 : Θ ^ 5 = Θ * (Θ * Θ ^ 3) := by ring
      rw [matrix_linear_eq_lem_8308]
      have := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ Θ) (mul_nonneg h_le_hyp_6660 h_le_hyp_2042)
      calc 8 * Θ * Θ ^ 3 = 8 * (Θ * Θ ^ 3) := by ring
        _ ≤ Θ * (Θ * Θ ^ 3) := this
    have a3 : Θ ^ 5 ≤ s := b.core_arithmetic_le_lem_5556 (by norm_num)
    have h_dvd_hyp_98 : 8 * K * Θ ^ 3 ≤ T := by linarith [b.log_le_lem_1548]
    rw [e]
    calc 8 * K * Θ ^ 3 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right h_dvd_hyp_98 val_fld_1694
      _ = T ^ 7 := by ring
  have h_abs_le_hyp_42 : T ^ 7 ≤ h := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 100)).trans b.prop_fld_1688
  have polynomial_rings_le_lem_24 : C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ h * M' * ρ * (h_step_hyp_550 + 1) := by
    calc C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)
        = C₁ * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := by ring
      _ ≤ |C₁| * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) h_diff_hyp
      _ ≤ K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) := mul_le_mul hC₁ IsConvexMeasureExistsPred82 h_diff_hyp hK0
      _ ≤ h * M' * ρ * (h_step_hyp_550 + 1) := (h_mem_hyp_4052.trans h_abs_le_hyp_42).trans h_le_hyp_3182
  have coreArithmeticDef_1016 : (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (h_step_hyp_550 + 1) =
      9 * (|C₁| * (h * M' * ρ * (h_step_hyp_550 + 1))) + |C₃| * (h * M' * ρ * (h_step_hyp_550 + 1)) + 2 * (h * M' * ρ * (h_step_hyp_550 + 1)) := by
    ring
  rw [coreArithmeticDef_1016]
  have p1 := mul_nonneg h_le_hyp_3296 h_step_hyp_61424
  have p2 := mul_nonneg (abs_nonneg C₃) h_step_hyp_61424
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base
