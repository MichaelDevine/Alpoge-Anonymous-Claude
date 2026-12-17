import Proofs.NumberField.NumberFieldPlaceMatrix2

namespace aux_sym_5167.AuxNs1036
open NumberField Module

private lemma log_le_lem_384 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma log_le_lem_143 {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_31351 : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have aux_sym_4200 : Real.log (2 * n * n * 2 ^ n) = Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [aux_sym_4200]
  nlinarith

theorem aux_lem_20838 : numberFieldFinrankLogDef_64 := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_step_42880
  set aux_sym_7133 : ℝ := Real.log |(NumberField.discr F : ℝ)| with h_step_54600
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [h_step_42880]; exact_mod_cast this
  have h_step_40286 : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ aux_sym_7133 := log_le_lem_384 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have aux_sym_903 := log_le_lem_143 hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left aux_sym_903 (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * aux_sym_7133 ≤ 2 * ((m : ℝ) + 1) ^ 2 * aux_sym_7133 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * aux_sym_5167.aux_sym_10058.aux_sym_7889 F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * aux_sym_7133 := by
    simp only [aux_sym_5167.aux_sym_10058.aux_sym_7889, aux_sym_5167.aux_sym_10058.numberFieldFinrankLogDef_102]
    rw [← h_step_42880, ← h_step_54600]
    field_simp
  rw [hrhs]
  linarith

end aux_sym_5167.AuxNs1036
