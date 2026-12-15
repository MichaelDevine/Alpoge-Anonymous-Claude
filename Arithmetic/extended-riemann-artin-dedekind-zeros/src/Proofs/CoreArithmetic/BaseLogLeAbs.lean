module
public import Proofs.CoreArithmetic.CoreArithmeticNs3222Base

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

theorem log_le_of_abs_lem_14 {C₂ rr : ℝ} (hC₂ : |C₂| ≤ K) (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426) : C₂ * Real.log T + 2 * rr ≤ 3 * Θ := by
  have hL := b.log_exp_le_lem_138
  have h1 : C₂ * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans hC₂) (by linarith)
  have h2 := b.log_le_lem_616
  have h3 := b.inj_le_lem_42
  have h4 := b.prop_fld_430
  linarith

theorem sqrt_le_of_abs_lem_8 {C₂ core_arithmetic_eq_lem_2660 h_eq_hyp_5750 r rr o : ℝ} (hC₂ : |C₂| ≤ K) (h_eq_hyp_32 : Θ ^ 100 * core_arithmetic_eq_lem_2660 ≤ η) (h_eq_hyp_7116 : h_eq_hyp_5750 ≤ core_arithmetic_eq_lem_2660) (h_le_hyp_8618 : 0 ≤ h_eq_hyp_5750)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (h_lt_hyp_2170 : 0 ≤ rr) (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426) (h_le_hyp_1724 : 0 ≤ o) (h_le_hyp_14604 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₂ * h_eq_hyp_5750 + C₂ * η * Real.sqrt (r * h_step_hyp_47426) + C₂ * Real.sqrt (rr + 1) * o + C₂ * T⁻¹ ≤ Real.sqrt η := by
  have hCK : C₂ ≤ K := (le_abs_self C₂).trans hC₂
  have hK1 := b.prop_fld_420
  have h_mem_hyp_3464 := b.prop_fld_1494
  have h_le_hyp_1522 := b.prop_fld_430
  have hη := b.val_fld_6058
  have hT := b.core_arithmetic_le_lem_58
  have t1 : C₂ * h_eq_hyp_5750 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK h_le_hyp_8618).trans (b.sqrt_le_lem_48 h_eq_hyp_32 h_eq_hyp_7116 h_le_hyp_8618)
  have h_step_hyp_57098 : Real.sqrt (r * h_step_hyp_47426) ≤ h_step_hyp_47426 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : r ≤ h_step_hyp_47426 := hr.trans b.inj_le_lem_42
    nlinarith
  have t2 : C₂ * η * Real.sqrt (r * h_step_hyp_47426) ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (r * h_step_hyp_47426) := Real.sqrt_nonneg _
    calc C₂ * η * Real.sqrt (r * h_step_hyp_47426) ≤ K * η * Real.sqrt (r * h_step_hyp_47426) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hη.le) hs0
      _ ≤ K * η * h_step_hyp_47426 := mul_le_mul_of_nonneg_left h_step_hyp_57098 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_202
  have h_prime_mem_hyp_6 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have h_step_hyp_56404 : Real.sqrt (rr + 1) ≤ Θ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have matrix_linear_le_lem_2088 : C₂ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    calc C₂ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * o :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hs0) h_le_hyp_1724
      _ ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_le_hyp_14604 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_70 hx
  have matrix_linear_lt_lem_352 : C₂ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have hx : K ≤ K * Θ ^ 2 := by
      have : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc C₂ * T⁻¹ ≤ K * T⁻¹ := mul_le_mul_of_nonneg_right hCK (inv_nonneg.mpr hT.le)
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left b.core_arithmetic_le_lem_3866 (by linarith)
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_70 hx
  have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base
