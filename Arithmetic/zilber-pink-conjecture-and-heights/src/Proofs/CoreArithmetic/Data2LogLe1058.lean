import Proofs.WittSubspace.Data2Log42

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs1412

private lemma log_le_lem_1058 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diff_on_diff_exists_lem_8 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end CoreArithmeticNs1412

theorem core_arithmetic_eq_lem_8328 (hC : FinrankLogStruct8) : CoreArithmeticNs1412 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, diff_on_diff_exists_lem_8⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_diff_hyp_84 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := CoreArithmeticNs1412.log_le_lem_1058 q r hr
  have core_arithmetic_prop_lem_2390 : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      mvpolyPolyFinrankDef F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold mvpolyPolyFinrankDef
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have core_arithmetic_prop_lem_2588 : mvpolyPolyFinrankDef F * (2 + Real.log ((q : ℝ) + 1)) ≤ mvpolyPolyFinrankDef F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : mvpolyPolyFinrankDef F * (100 * ((q : ℝ) + r) ^ 5) ≤ finrankLogDef_2 q r F H := by
    unfold finrankLogDef_2
    rw [show (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) = mvpolyPolyFinrankDef F from rfl]
    nlinarith
  exact (diff_on_diff_exists_lem_8 q).trans (core_arithmetic_prop_lem_2390.trans (core_arithmetic_prop_lem_2588.trans step3))

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
