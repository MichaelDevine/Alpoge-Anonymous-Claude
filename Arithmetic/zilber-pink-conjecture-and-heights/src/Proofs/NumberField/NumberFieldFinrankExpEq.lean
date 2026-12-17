import Proofs.NumberField.NumberFieldPlaceMvpoly2

open NumberField Module
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

namespace AuxNs4368

theorem finrank_log_eq_of_number_field_lem_5 (F : Type) [Field F] [NumberField F] :
    Real.log (numberFieldFinrankExpDef_4 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold numberFieldFinrankExpDef_4
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem lt_of_number_field_lem (F : Type) [Field F] [NumberField F] : 0 < numberFieldFinrankExpDef_4 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold numberFieldFinrankExpDef_4
  positivity

end AuxNs4368

open AuxNs4368 in
theorem aux_lem_32172 (h : numberFieldFinrankLogDef_28) : numberFieldLogDef_25 := by
  intro F _ _ B k J hk aux_sym_5952
  obtain ⟨hb, hmono, -, aux_sym_8976, -⟩ := h F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (auxDef_5527 k) := Nat.cast_nonneg _
  have hq : (auxDef_1681 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (auxDef_5527 k) + 1) := by
    simp only [auxDef_1681, auxDef_5527]
    push_cast
    ring
  have aux_sym_1386 : 100 * ((B (auxDef_5527 k) : ℝ) + 1) ≤ auxDef_1681 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (auxDef_5527 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have aux_sym_5010 : 100 * (k : ℝ) ≤ auxDef_1681 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_step_8187 : 1 ≤ auxDef_1681 B k := by
    have : (1 : ℝ) ≤ auxDef_1681 B k := by linarith
    exact_mod_cast this
  have h_step_22160 := aux_sym_8976 (auxDef_1681 B k) 1 h_step_8187
  rw [pow_one] at h_step_22160
  have hab : 0 ≤ Real.log (finrank ℚ F) * numberFieldFinrankLogDef_102 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F ≤ (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    nlinarith
  have h_step_38416 : (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤ J := by
    linarith
  have h_step_8840 : 100 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
      (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_step_35628 : 0 < J := by linarith
  have hμ := lt_of_number_field_lem F
  have h_step_11020 := finrank_log_eq_of_number_field_lem_5 F
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_step_17969 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have aux_sym_9303 : Real.log (9 * numberFieldFinrankExpDef_4 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, h_step_35628, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hb
    unfold numberFieldFinrankExpDef_4
    nlinarith
  · have hle : B (auxDef_5527 k) ≤ auxDef_1681 B k := by
      have : (B (auxDef_5527 k) : ℝ) ≤ auxDef_1681 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (auxDef_5527 k) : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
        (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
        (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
