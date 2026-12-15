import Proofs.WittSubspace.WittSubspaceNs10InfPlaceIdeal

open NumberField Module
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

namespace CoreArithmeticNs2554

theorem finrank_log_eq_lem_8 (F : Type) [Field F] [NumberField F] :
    Real.log (finrankExpDef_2 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExpDef_2
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem finrank_lt_lem_4 (F : Type) [Field F] [NumberField F] : 0 < finrankExpDef_2 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExpDef_2
  positivity

end CoreArithmeticNs2554

open CoreArithmeticNs2554 in
theorem core_arithmetic_eq_lem_24834 (h : FinrankLogStruct6) : LogStruct32 := by
  intro F _ _ B k J hk matrix_eq_zero_lem_168
  obtain ⟨hb, hmono, -, polynomial_rings_le_of_mvpoly_poly_lem_152, -⟩ := h F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (wittSubspaceDef_442 k) := Nat.cast_nonneg _
  have hq : (wittSubspaceDef_166 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (wittSubspaceDef_442 k) + 1) := by
    simp only [wittSubspaceDef_166, wittSubspaceDef_442]
    push_cast
    ring
  have polynomial_rings_eq_lem_774 : 100 * ((B (wittSubspaceDef_442 k) : ℝ) + 1) ≤ wittSubspaceDef_166 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (wittSubspaceDef_442 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have norm_le_lem_540 : 100 * (k : ℝ) ≤ wittSubspaceDef_166 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_step_hyp_9322 : 1 ≤ wittSubspaceDef_166 B k := by
    have : (1 : ℝ) ≤ wittSubspaceDef_166 B k := by linarith
    exact_mod_cast this
  have h_eq_hyp_3920 := polynomial_rings_le_of_mvpoly_poly_lem_152 (wittSubspaceDef_166 B k) 1 h_step_hyp_9322
  rw [pow_one] at h_eq_hyp_3920
  have hab : 0 ≤ Real.log (finrank ℚ F) * discrFinrankLogDef_4 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F ≤ (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    nlinarith
  have h_ideal_hyp_104 : (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤ J := by
    linarith
  have h_eq_hyp_1520 : 100 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
      (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_lt_hyp_1466 : 0 < J := by linarith
  have hμ := finrank_lt_lem_4 F
  have h_eq_hyp_1946 := finrank_log_eq_lem_8 F
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_log_le_hyp_360 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * finrankExpDef_2 F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have val_fld_5668 : Real.log (9 * finrankExpDef_2 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, h_lt_hyp_1466, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hb
    unfold finrankExpDef_2
    nlinarith
  · have hle : B (wittSubspaceDef_442 k) ≤ wittSubspaceDef_166 B k := by
      have : (B (wittSubspaceDef_442 k) : ℝ) ≤ wittSubspaceDef_166 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (wittSubspaceDef_442 k) : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
        (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
        (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
