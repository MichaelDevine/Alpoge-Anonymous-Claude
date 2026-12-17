module
public import Proofs.General.LogSqrtLt2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

theorem log_le_lem_393 {C₂ rr : ℝ} (hC₂ : |C₂| ≤ K) (h_step_12771 : rr ≤ h_step_41925) : C₂ * Real.log T + 2 * rr ≤ 3 * Θ := by
  have hL := b.log_le_lem_547
  have h1 : C₂ * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans hC₂) (by linarith)
  have h2 := b.log_le_lem_306
  have h3 := b.aux_sym_9024
  have h4 := b.fld_583
  linarith

theorem sqrt_le_lem_99 {C₂ aux_sym_1340 h_step_33036 r rr o : ℝ} (hC₂ : |C₂| ≤ K) (h_step_256 : Θ ^ 100 * aux_sym_1340 ≤ η) (h_step_40939 : h_step_33036 ≤ aux_sym_1340) (h_step_30867 : 0 ≤ h_step_33036)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (h_step_53053 : 0 ≤ rr) (h_step_12771 : rr ≤ h_step_41925) (h_step_6475 : 0 ≤ o) (h_step_52891 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₂ * h_step_33036 + C₂ * η * Real.sqrt (r * h_step_41925) + C₂ * Real.sqrt (rr + 1) * o + C₂ * T⁻¹ ≤ Real.sqrt η := by
  have hCK : C₂ ≤ K := (le_abs_self C₂).trans hC₂
  have hK1 := b.fld_568
  have h_step_44881 := b.fld_1884
  have h_step_5602 := b.fld_583
  have hη := b.fld_2681
  have hT := b.aux_lt_lem_14
  have t1 : C₂ * h_step_33036 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK h_step_30867).trans (b.sqrt_le_lem_25 h_step_256 h_step_40939 h_step_30867)
  have h_step_50534 : Real.sqrt (r * h_step_41925) ≤ h_step_41925 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : r ≤ h_step_41925 := hr.trans b.aux_sym_9024
    nlinarith
  have t2 : C₂ * η * Real.sqrt (r * h_step_41925) ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (r * h_step_41925) := Real.sqrt_nonneg _
    calc C₂ * η * Real.sqrt (r * h_step_41925) ≤ K * η * Real.sqrt (r * h_step_41925) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hη.le) hs0
      _ ≤ K * η * h_step_41925 := mul_le_mul_of_nonneg_left h_step_50534 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_95
  have h_step_18917 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have h_step_49918 : Real.sqrt (rr + 1) ≤ Θ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have aux_sym_9222 : C₂ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    calc C₂ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * o :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hs0) h_step_6475
      _ ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_step_52891 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_37 hx
  have aux_sym_8421 : C₂ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have hx : K ≤ K * Θ ^ 2 := by
      have : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc C₂ * T⁻¹ ≤ K * T⁻¹ := mul_le_mul_of_nonneg_right hCK (inv_nonneg.mpr hT.le)
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left b.aux_le_lem_5910 (by linarith)
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_37 hx
  have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base
