import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

noncomputable section
namespace aux_sym_5167.E.AuxStruct286

theorem aux_le_lem_2663 {x J : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ J) : x ≤ J ^ (1 / 10 : ℝ) := by
  calc x = (x ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = J ^ (1 / 10 : ℝ) := by norm_num

theorem aux_lem_17646 : auxDef_12605 := by
  intro _ A d n S b C J t Q h
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast h.fld_374
  have h_step_8187 : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_step_8187 (by norm_num)
  have h_step_32445 : (4000 : ℝ) ≤ t := by linarith [h.fld_360, hsq, h2]
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have aux_sym_9449 : (0 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.aux_sym_7269.fld_723
  have h_step_4192 : (1 : ℝ) ≤ t ^ b := one_le_pow₀ aux_sym_799
  have aux_sym_2961 : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have aux_sym_7560 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    linarith
  have hp : (t ^ (b + 30)) ^ 10 ≤ J := by
    rw [← pow_mul, Nat.mul_comm]; exact h.aux_sym_7269.fld_24
  have hx : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := aux_le_lem_2663 (by positivity) hp
  have aux_sym_5952 : (0 : ℝ) < J := by linarith [h.aux_sym_7269.aux_sym_1946]
  refine ⟨h_step_32445, (pow_le_pow_right₀ aux_sym_799 hb).trans aux_sym_2961, ?_, hx, ?_⟩
  · have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right aux_sym_7560 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  · have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log aux_sym_5952).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.aux_sym_7269.aux_sym_1586
    rw [Real.exp_neg]
    exact inv_anti₀ aux_sym_5952 hle

end aux_sym_5167.E.AuxStruct286
