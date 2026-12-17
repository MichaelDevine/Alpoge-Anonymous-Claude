module
public import Proofs.General.LogSqrtLt2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

theorem sqrt_le_lem_74 {C₄ aux_sym_1340 aux_sym_8291 r rr o : ℝ} (h_step_30400 : |C₄| ≤ K) (h_step_256 : Θ ^ 100 * aux_sym_1340 ≤ η) (h_step_37699 : aux_sym_8291 ≤ aux_sym_1340) (h_step_38979 : 0 ≤ aux_sym_8291)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (h_step_53053 : 0 ≤ rr) (h_step_12771 : rr ≤ h_step_41925) (h_step_6475 : 0 ≤ o) (h_step_52891 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₄ * aux_sym_8291 + C₄ * η * Real.sqrt (r * h_step_41925) + C₄ * Real.sqrt (rr + 1) * o + C₄ * T⁻¹ +
        C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
          Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤ Real.sqrt η := by
  have hT := b.aux_lt_lem_14
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith [b.aux_sym_5686]
  have hK := b.fld_568
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.aux_sym_1209
  have h_step_44881 := b.fld_1884
  have h_step_5602 := b.fld_583
  have hCK : C₄ ≤ K := (le_abs_self C₄).trans h_step_30400
  have h_step_19971 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_step_37854 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have t1 : C₄ * aux_sym_8291 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK h_step_38979).trans (b.sqrt_le_lem_25 h_step_256 h_step_37699 h_step_38979)
  have hsr : Real.sqrt (r * h_step_41925) ≤ h_step_41925 := by
    rw [Real.sqrt_le_left (by linarith)]
    have h_step_8765 : r ≤ h_step_41925 := hr.trans b.aux_sym_9024
    nlinarith
  have t2 : C₄ * η * Real.sqrt (r * h_step_41925) ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * η ≤ K * η := mul_le_mul_of_nonneg_right hCK b.fld_2681.le
    have h2 : C₄ * η * Real.sqrt (r * h_step_41925) ≤ K * η * h_step_41925 :=
      mul_le_mul h1 hsr (Real.sqrt_nonneg _) (mul_nonneg hK0 b.fld_2681.le)
    exact h2.trans b.sqrt_le_lem_95
  have aux_sym_9222 : C₄ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs1 : Real.sqrt (rr + 1) ≤ rr + 1 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h1 : C₄ * Real.sqrt (rr + 1) ≤ K * Real.sqrt (rr + 1) :=
      mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)
    have h2 : C₄ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul h1 h_step_52891 h_step_6475 (mul_nonneg hK0 (Real.sqrt_nonneg _))
    have aux_sym_4352 : rr + 1 ≤ Θ ^ 2 := by nlinarith
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left (hs1.trans aux_sym_4352) hK0
    exact h2.trans (b.sqrt_le_lem_37 hx)
  have aux_sym_8421 : C₄ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * T⁻¹ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hCK b.aux_le_lem_5910 (inv_nonneg.2 hT.le) hK0
    have hx : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (one_le_pow₀ (by linarith))
    exact h1.trans (b.sqrt_le_lem_37 hx)
  have h_step_1786 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4 : ℝ)) := by
    rw [← Real.rpow_mul hT.le]; norm_num
  have aux_sym_10896 : T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (-(2999 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hT]; norm_num
  have p1 : T ^ (-(9 / 4 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have p2 : T ^ (-(2999 / 1000 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have e2 : T ^ (-2 : ℝ) = T ^ (-1 : ℝ) * T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hT]; norm_num
  have hm0 : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT.le _
  have hsq : Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      2 * T ^ (-1 : ℝ) := by
    rw [h_step_1786, aux_sym_10896]
    calc Real.sqrt (3 * T ^ (-(9 / 4 : ℝ)) + T ^ (-(2999 / 1000 : ℝ)))
        ≤ Real.sqrt ((2 * T ^ (-1 : ℝ)) * (2 * T ^ (-1 : ℝ))) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * T ^ (-1 : ℝ) := Real.sqrt_mul_self (mul_nonneg (by norm_num) hm0)
  have h_step_26795 : T ^ (1 / 100 : ℝ) * (2 * T ^ (-1 : ℝ)) = 2 * T ^ (-(99 / 100 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hT]; norm_num
  have aux_sym_838 : T ^ (-(99 / 100 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hb : T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      3 * T ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hT.le (1 / 100 : ℝ))
    linarith
  have aux_sym_989 : 0 ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) :=
    add_nonneg h_step_37854 (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _))
  have aux_sym_9739 : C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤
      Real.sqrt η / 100 := by
    have h1 : C₄ * (rr + 1) ≤ K * (rr + 1) := mul_le_mul_of_nonneg_right hCK (by linarith)
    have h2 := mul_le_mul h1 hb aux_sym_989 (mul_nonneg hK0 (by linarith))
    have h3 : (rr + 1) * 3 ≤ Θ ^ 2 := by nlinarith
    have hx : K * (rr + 1) * 3 ≤ K * Θ ^ 2 := by
      calc K * (rr + 1) * 3 = K * ((rr + 1) * 3) := by ring
        _ ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left h3 hK0
    calc _ ≤ K * (rr + 1) * (3 * T ^ (-(1 / 2 : ℝ))) := h2
      _ = K * (rr + 1) * 3 * T ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_37 hx
  linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base
