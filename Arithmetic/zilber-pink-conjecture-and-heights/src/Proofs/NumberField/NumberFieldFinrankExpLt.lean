import Proofs.NumberField.NumberFieldPlaceMvpoly40

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_10058

private lemma exp_lt_lem_2 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_lt_lem_16 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_lt_lem_2

private lemma log_lt_lem_15 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_lt_lem_2])

private lemma aux_le_lem_3728 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma aux_le_lem_9731 (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma finrank_log_eq_of_number_field_lem_2 (F : Type) [Field F] [NumberField F] :
    numberFieldLogDef_15 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [aux_le_lem_3728 F]
  unfold numberFieldLogDef_15 finrankExpDef
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem aux_lem_19497 : numberFieldFinrankLogDef_63 := by
  intro F _ _
  have hd := aux_le_lem_3728 F
  have hL := aux_le_lem_9731 F
  have h_step_40286 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have aux_sym_8200 : 0 ≤ Real.log (finrank ℚ F) * numberFieldFinrankLogDef_102 F := mul_nonneg h_step_40286 hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExpDef
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hL
    nlinarith
  · rw [finrank_log_eq_of_number_field_lem_2]
    unfold auxDef_10380
    nlinarith [log_lt_lem_16]
  · unfold auxDef_10380
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have aux_sym_1386 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) aux_sym_1386.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [log_lt_lem_15, mul_nonneg h_step_40286 hlq]

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
