module
public import Proofs.CoreArithmetic.CoreArithmeticNs3222Base

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

set_option maxHeartbeats 400000 in
theorem sqrt_prop_of_abs_lem {C₃ core_arithmetic_eq_lem_2660 h_eq_hyp_5750 r rr o a ρ ε m C : ℝ} (h_lt_hyp_1176 : |C₃| ≤ K) (h_eq_hyp_32 : Θ ^ 100 * core_arithmetic_eq_lem_2660 ≤ η) (h_eq_hyp_7116 : h_eq_hyp_5750 ≤ core_arithmetic_eq_lem_2660)
    (h_le_hyp_8618 : 0 ≤ h_eq_hyp_5750) (hr0 : 0 ≤ r) (hr : r ≤ n) (h_lt_hyp_2170 : 0 ≤ rr) (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426) (h_le_hyp_1724 : 0 ≤ o)
    (h_le_hyp_14604 : o ≤ T ^ (-(1 / 2 : ℝ))) (ha : a = 7 / 5 * h) (h_le_hyp_10326 : 1 ≤ ρ) (hε : 0 ≤ ε) (hm : 1 ≤ m) (hC : |C₃| ≤ C) :
    (C₃ * (ε + 2 / T) + C₃ * h_eq_hyp_5750 + C₃ * η * Real.sqrt (r * h_step_hyp_47426) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹) * m +
        C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_eq_hyp_5750) ≤ (C * ε + Real.sqrt η) * m := by
  have hK' : C₃ ≤ K := (le_abs_self C₃).trans h_lt_hyp_1176
  have h_mem_hyp_3354 : C₃ ≤ C := (le_abs_self C₃).trans hC
  have key : ∀ x : ℝ, 0 ≤ x → C₃ * x ≤ K * x := fun x hx => mul_le_mul_of_nonneg_right hK' hx
  have hK1 := b.prop_fld_420
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.core_arithmetic_le_lem_686
  have h_mem_hyp_3464 := b.prop_fld_1494
  have h_le_hyp_1522 := b.prop_fld_430
  have hT := b.core_arithmetic_le_lem_58
  have h_step_hyp_53286 := b.core_arithmetic_le_lem_3866
  have val_fld_2864 : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hη := b.val_fld_6058
  have polynomial_rings_eq_lem_1442 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
  have hq : Real.sqrt (rr + 1) ≤ Θ + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [h_eq_hyp_2206, h_le_hyp_1522, hΘ, h_lt_hyp_2170]
  have h_le_hyp_2356 : 2 * (Θ + 1) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have h_subset_hyp_216 : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (by nlinarith only [hΘ])
  have t1 : C₃ * (ε + 2 / T) ≤ C * ε + Real.sqrt η / 100 := by
    have h2 : C₃ * (2 / T) ≤ Real.sqrt η / 100 := by
      have h1 : C₃ * (2 / T) ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
        calc C₃ * (2 / T) ≤ K * (2 / T) := key _ (div_nonneg (by norm_num) hT.le)
          _ = (2 * K) * T⁻¹ := by ring
          _ ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_step_hyp_53286 (by linarith)
      exact h1.trans (b.sqrt_le_lem_70 (by linarith only [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ ^ 2 by nlinarith only [hΘ]) hK0]))
    rw [mul_add]; linarith only [h2, mul_le_mul_of_nonneg_right h_mem_hyp_3354 hε]
  have core_arithmetic_eq_lem_17194 : C₃ * h_eq_hyp_5750 ≤ Real.sqrt η / 100 := (key h_eq_hyp_5750 h_le_hyp_8618).trans (b.sqrt_le_lem_48 h_eq_hyp_32 h_eq_hyp_7116 h_le_hyp_8618)
  have matrix_linear_le_lem_2088 : C₃ * η * Real.sqrt (r * h_step_hyp_47426) ≤ Real.sqrt η / 100 := by
    have hs : Real.sqrt (r * h_step_hyp_47426) ≤ h_step_hyp_47426 := by
      have h_le_hyp_2382 : r ≤ h_step_hyp_47426 := hr.trans b.inj_le_lem_42
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right h_le_hyp_2382 (by linarith : (0 : ℝ) ≤ h_step_hyp_47426)]
    calc C₃ * η * Real.sqrt (r * h_step_hyp_47426) = C₃ * (η * Real.sqrt (r * h_step_hyp_47426)) := by ring
      _ ≤ K * (η * Real.sqrt (r * h_step_hyp_47426)) := key _ (mul_nonneg hη.le (Real.sqrt_nonneg _))
      _ ≤ K * (η * h_step_hyp_47426) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left   hs hη.le) hK0
      _ = K * η * h_step_hyp_47426 := by ring
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_202
  have matrix_linear_lt_lem_352 : C₃ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    calc C₃ * Real.sqrt (rr + 1) * o = C₃ * (Real.sqrt (rr + 1) * o) := by ring
      _ ≤ K * (Real.sqrt (rr + 1) * o) := key _ (mul_nonneg polynomial_rings_eq_lem_1442 h_le_hyp_1724)
      _ = (K * Real.sqrt (rr + 1)) * o := by ring
      _ ≤ (K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_le_hyp_14604 (mul_nonneg hK0 polynomial_rings_eq_lem_1442)
      _ ≤ Real.sqrt η / 100 :=
          b.sqrt_le_lem_70 (mul_le_mul_of_nonneg_left (hq.trans (by linarith)) hK0)
  have matrix_linear_eq_lem_12402 : C₃ * T⁻¹ ≤ Real.sqrt η / 100 := by
    calc C₃ * T⁻¹ ≤ K * T⁻¹ := key _ val_fld_2864
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_step_hyp_53286 hK0
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_70 h_subset_hyp_216
  have h_le_hyp_7788 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hA : C₃ * (ε + 2 / T) + C₃ * h_eq_hyp_5750 + C₃ * η * Real.sqrt (r * h_step_hyp_47426) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹ ≤
      C * ε + Real.sqrt η / 2 := by linarith only [t1, core_arithmetic_eq_lem_17194, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, h_le_hyp_7788]
  have h_step_hyp_53030 : T ≤ a * ρ := by
    rw [ha]
    have h1 := b.core_arithmetic_le_lem_2842
    linarith only [b.log_le_lem_1484, h1, mul_le_mul_of_nonneg_left h_le_hyp_10326 (by linarith : (0 : ℝ) ≤ h)]
  have h_lt_hyp_1626 : 0 < a * ρ := lt_of_lt_of_le hT h_step_hyp_53030
  have hinv : 1 / (a * ρ) ≤ T⁻¹ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hT h_step_hyp_53030
  have h_step_hyp_61424 : 0 ≤ Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_eq_hyp_5750 :=
    add_nonneg (add_nonneg (mul_nonneg polynomial_rings_eq_lem_1442 (add_nonneg h_le_hyp_1724 val_fld_2864)) (one_div_nonneg.mpr h_lt_hyp_1626.le)) h_le_hyp_8618
  have hB : C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_eq_hyp_5750) ≤ Real.sqrt η / 2 := by
    have s1 : K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ Real.sqrt η / 100 := by
      calc K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ K * (Real.sqrt (rr + 1) * (2 * T ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) polynomial_rings_eq_lem_1442) hK0
        _ = (2 * K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_70 (by
            linarith only [mul_le_mul_of_nonneg_left (show 2 * Real.sqrt (rr + 1) ≤ Θ ^ 2 by linarith only [hq, h_le_hyp_2356]) hK0])
    have s2 : K * (1 / (a * ρ)) ≤ Real.sqrt η / 100 :=
      (mul_le_mul_of_nonneg_left hinv hK0).trans
        ((mul_le_mul_of_nonneg_left h_step_hyp_53286 hK0).trans (b.sqrt_le_lem_70 h_subset_hyp_216))
    have witt_subspace_eq_lem_2272 : K * h_eq_hyp_5750 ≤ Real.sqrt η / 100 := b.sqrt_le_lem_48 h_eq_hyp_32 h_eq_hyp_7116 h_le_hyp_8618
    calc C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_eq_hyp_5750)
        ≤ K * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_eq_hyp_5750) := key _ h_step_hyp_61424
      _ = K * (Real.sqrt (rr + 1) * (o + T⁻¹)) + K * (1 / (a * ρ)) + K * h_eq_hyp_5750 := by ring
      _ ≤ Real.sqrt η / 2 := by linarith only [s1, s2, witt_subspace_eq_lem_2272, h_le_hyp_7788]
  have hm0 : 0 ≤ m := by linarith
  calc _ ≤ (C * ε + Real.sqrt η / 2) * m + Real.sqrt η / 2 * m :=
        add_le_add (mul_le_mul_of_nonneg_right hA hm0)
          (hB.trans (le_mul_of_one_le_right (by linarith) hm))
    _ = (C * ε + Real.sqrt η) * m := by ring

theorem core_arithmetic_le_of_log_lem_12 {τ : ℝ} {E : ℕ} (hτ : h⁻¹ ≤ τ) (hlo : 3 * (n : ℝ) * Real.log Y ≤ E * Real.log 2) :
    10 * Y ^ n * T ≤ τ * (2 : ℝ) ^ E := by
  have hh := b.core_arithmetic_le_lem_2842
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have hT := b.artin_galois_le_lem_1846
  have h_mem_hyp_2814 := b.log_le_lem_1470
  have h_mem_hyp_2608 : 0 < Y := lt_of_lt_of_le h_mem_hyp_2814 b.prop_fld_12
  have h_step_hyp_48100 : (10 : ℝ) ≤ h * T := by nlinarith
  have h_eq_hyp_1020 := b.log_le_lem_310
  have val_fld_1682 : 1 ≤ Real.log (h * T) := b.log_exp_le_lem_138.trans b.log_le_lem_1572
  have h_log_le_hyp_1034 : Real.log 10 ≤ Real.log (h * T) := Real.log_le_log (by norm_num) h_step_hyp_48100
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast b.prop_fld_2204
  have h2n : 2 * Real.log Y ≤ n * Real.log Y := mul_le_mul_of_nonneg_right hn2 (by linarith)
  have hP0 : 0 < 10 * (h * T) * Y ^ n := by positivity
  have hP : 10 * (h * T) * Y ^ n ≤ (2 : ℝ) ^ E := by
    rw [← Real.log_le_log_iff hP0 (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) h_mem_hyp_2814.ne', Real.log_pow, Real.log_pow]
    linarith only [hlo, h2n, h_log_le_hyp_1034, h_eq_hyp_1020, val_fld_1682]
  have e : 10 * Y ^ n * T = (10 * (h * T) * Y ^ n) * h⁻¹ := by
    rw [show 10 * (h * T) * Y ^ n * h⁻¹ = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ infPlaceFinPlaceDiscrDef.ne', mul_one]
  rw [e, mul_comm τ]
  exact mul_le_mul hP hτ (inv_nonneg.mpr infPlaceFinPlaceDiscrDef.le) (by positivity)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base
