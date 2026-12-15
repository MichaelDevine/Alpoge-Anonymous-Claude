import Proofs.CoreArithmetic.AllDegreesFormDiscrFinrankLog

namespace Arithmetic2.AllDegreesForm
open NumberField Module

private lemma log_exp_le_lem_204 (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem core_arithmetic_eq_lem_12210 : IsDiscrLogAbsLePred := by
  intro B F _ _
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  set L : ℝ := Real.log |(discr F : ℝ)| with h_step_hyp_18942
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    rw [h_abs_hyp_130]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have h_finrank_le_hyp_120 : d ≤ 2 * (1 + L) := discr_finrank_log_le_lem_20 F
  have deriv_coeff_nat_deg_le_lem_6 := log_exp_le_lem_204 B core_arithmetic_eq_lem_3242
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ B.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold artinGaloisDef_10 discrFinrankLogDef_4
  rw [← h_abs_hyp_130, ← h_step_hyp_18942]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ (by linarith [Real.log_nonneg core_arithmetic_eq_lem_3242])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ B + L / d) ≤ B * (1 + Real.log d) ^ B * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (B.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * B.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * B.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * B.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * B.factorial * (1 + L) := by ring

end Arithmetic2.AllDegreesForm
