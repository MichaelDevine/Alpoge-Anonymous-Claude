import Proofs.NumberField.NumberFieldPlaceMvpoly40

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_10058

namespace AuxNs2471

private lemma log_le_lem_565 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have aux_sym_5417 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end AuxNs2471

theorem aux_lem_10773 (hC : numberFieldFinrankLogDef_63) : AuxNs2471 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, aux_sym_5417⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_step_42921 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := AuxNs2471.log_le_lem_565 q r hr
  have aux_sym_6716 : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      auxDef_10380 F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold auxDef_10380
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have aux_sym_7381 : auxDef_10380 F * (2 + Real.log ((q : ℝ) + 1)) ≤ auxDef_10380 F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : auxDef_10380 F * (100 * ((q : ℝ) + r) ^ 5) ≤ numberFieldFinrankLogDef_23 q r F H := by
    unfold numberFieldFinrankLogDef_23
    rw [show (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) = auxDef_10380 F from rfl]
    nlinarith
  exact (aux_sym_5417 q).trans (aux_sym_6716.trans (aux_sym_7381.trans step3))

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
