import Proofs.WittSubspace.Data2Log42

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.AllDegreesForm

private lemma exp_lt_lem_4 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_lt_lem_32 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_lt_lem_4

private lemma finrank_log_le_lem_32 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_lt_lem_4])

private lemma finrank_le_lem_112 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma log_le_lem_1510 (F : Type) [Field F] [NumberField F] : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma finrank_log_eq_lem_4 (F : Type) [Field F] [NumberField F] :
    logDef_42 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [finrank_le_lem_112 F]
  unfold logDef_42 finrankExpDef_4
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem core_arithmetic_eq_lem_15086 : FinrankLogStruct8 := by
  intro F _ _
  have hd := finrank_le_lem_112 F
  have hL := log_le_lem_1510 F
  have h_log_le_hyp_836 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ Real.log (finrank ℚ F) * discrFinrankLogDef_4 F := mul_nonneg h_log_le_hyp_836 hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExpDef_4
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hL
    nlinarith
  · rw [finrank_log_eq_lem_4]
    unfold mvpolyPolyFinrankDef
    nlinarith [log_lt_lem_32]
  · unfold mvpolyPolyFinrankDef
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have polynomial_rings_eq_lem_774 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) polynomial_rings_eq_lem_774.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [finrank_log_le_lem_32, mul_nonneg h_log_le_hyp_836 hlq]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
