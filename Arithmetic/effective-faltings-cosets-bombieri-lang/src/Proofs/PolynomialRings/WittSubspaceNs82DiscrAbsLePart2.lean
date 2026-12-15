import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

namespace PolynomialRingsNs324

theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h
  unfold discrLogAbsDef_6
  linarith

theorem polynomial_rings_le_lem_1784 (d q r : ℕ) (hd : 1 ≤ d) :
    3 * q * (d + q + 1) + 3 * q + r * d + 1 ≤ wittSubspaceDef_410 d q r := by
  have h1 : 3 * q * (d + q + 1) + 3 * q + 1 ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have hq : q + 1 ≤ (q + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hn : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have : (q + 1) * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := Nat.mul_le_mul hq hn
    nlinarith
  have h2 : r * d ≤ 100 * d * (r + 1) ^ 4 := by
    have : r ≤ (r + 1) ^ 4 := le_trans (Nat.le_succ r) (Nat.le_self_pow (by norm_num) _)
    nlinarith
  unfold wittSubspaceDef_410
  omega

theorem combinatorics_graph_le_lem_848 (d q r : ℕ) (hd : 1 ≤ d) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    B + q * Real.log (2 * (d + q + 1)) + 2 * Real.log (q + 1) + q * (L + Real.log (d + q + 1)) + r * d * L ≤
      wittSubspaceDef_410 d q r * (L + B) := by
  have hn : (0 : ℝ) < d + q + 1 := by positivity
  have l1 : Real.log (2 * (d + q + 1)) ≤ 2 * (d + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d + q + 1)); linarith
  have sqrtNormIntegralDef : Real.log (d + q + 1) ≤ d + q + 1 := by
    have := Real.log_le_sub_one_of_pos hn; linarith
  have core_arithmetic_le_lem_1308 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q + 1); linarith
  have hN : ((3 * q * (d + q + 1) + 3 * q + r * d + 1 : ℕ) : ℝ) ≤ wittSubspaceDef_410 d q r := by
    exact_mod_cast polynomial_rings_le_lem_1784 d q r hd
  push_cast at hN
  have hq : (0 : ℝ) ≤ q := by positivity
  have hr : (0 : ℝ) ≤ r := by positivity
  have h_diff_on_diff_hyp_6 : (0 : ℝ) ≤ d := by positivity
  have e1 : q * Real.log (2 * (d + q + 1)) ≤ q * (2 * (d + q + 1)) := mul_le_mul_of_nonneg_left l1 hq
  have e2 : q * Real.log (d + q + 1) ≤ q * (d + q + 1) := mul_le_mul_of_nonneg_left sqrtNormIntegralDef hq
  have matrix_linear_eq_lem_9940 : (3 * q * (d + q + 1) + 3 * q : ℝ) ≤ (3 * q * (d + q + 1) + 3 * q) * L := by
    have : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q := by positivity
    nlinarith
  have hP : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q + r * d := by positivity
  have matrix_linear_eq_lem_662 : (1 : ℝ) * B ≤ wittSubspaceDef_410 d q r * B := by
    apply mul_le_mul_of_nonneg_right _ hB; linarith
  have matrix_linear_eq_lem_8308 : (3 * q * (d + q + 1) + 3 * q + r * d : ℝ) * L ≤ wittSubspaceDef_410 d q r * L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
  nlinarith

end PolynomialRingsNs324

open PolynomialRingsNs324 in
theorem finrank_le_lem_56 : PolynomialRingsNs324 := by
  intro h_step_hyp_17066 h_step_hyp_59074 F _ _ q r G B a b R hq hr hB hR _
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast core_arithmetic_eq_lem_3242
  have hL := discr_abs_le_lem_18 F
  have hy := hR.schemes_curves_iff_lem_148
  obtain ⟨val_fld_4070, h_abs_le_hyp_192⟩ := (h_step_hyp_59074 F (R.value_2 G) 0).2.2.2.2.2.1 hy
  have h_log_eq_hyp_6 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have h_log_hyp_70 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have h_card_le_hyp_258 : 0 ≤ Real.log ((finrank ℚ F : ℝ) + q + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hB' : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + Real.log (q + 1) := by positivity
  have zmodDef_48 := h_step_hyp_17066 F q (R.sum_eq_lem_32 G) _ R.num R.den hR.IsMvpolyPolySuppLePred16 hB' hR.coeff
  have hmax : max (logHeightFinrankDef_2 R.num) (logHeightFinrankDef_2 R.den) ≤
      AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F + Real.log ((finrank ℚ F : ℝ) + q + 1) :=
    max_le hR.finrank_log_le_fld (by linarith [hR.prop_fld_634])
  have h_step_hyp_62604 : (0 : ℝ) ≤ q := by positivity
  have tensor_liouville_le_lem_80 : logHeightFinrankDef_2 (R.value_2 G) ≤ q * AbcStatement.ht ((a : F) / b) +
      (B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
        q * (discrLogAbsDef_6 F + Real.log ((finrank ℚ F : ℝ) + q + 1))) := by
    have := mul_le_mul_of_nonneg_left hmax h_step_hyp_62604
    have core_arithmetic_eq_lem_15176 : logHeightFinrankDef_2 (R.value_2 G) ≤ _ := zmodDef_48
    nlinarith
  have h_sum_hyp_8 := combinatorics_graph_le_lem_848 (finrank ℚ F) q r core_arithmetic_eq_lem_3242 (discrLogAbsDef_6 F) B hL hB
  have hA : logNorm (R.value_2 G) / finrank ℚ F ≤ logHeightFinrankDef_2 (R.value_2 G) := by
    rw [div_le_iff₀ hd]; linarith
  have h_finrank_lt_hyp_28 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h_finrank_le_hyp_148 : (r : ℝ) * discrLogAbsDef_6 F ≤ r * finrank ℚ F * discrLogAbsDef_6 F := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast core_arithmetic_eq_lem_3242
    have : (0 : ℝ) ≤ r * discrLogAbsDef_6 F := by positivity
    nlinarith
  have hpos : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
      q * (discrLogAbsDef_6 F + Real.log ((finrank ℚ F : ℝ) + q + 1)) := by
    have : 0 ≤ discrLogAbsDef_6 F := by linarith
    positivity
  have h_finrank_le_hyp_64 : (0 : ℝ) ≤ r * finrank ℚ F * discrLogAbsDef_6 F := by
    have : 0 ≤ discrLogAbsDef_6 F := by linarith
    positivity
  refine ⟨div_nonneg val_fld_4070 hd.le, by linarith, ?_, ?_⟩
  · calc logHeightFinrankDef_2 R.beta
        ≤ (logHeightFinrankDef_2 (R.value_2 G) - logNorm (R.value_2 G) / finrank ℚ F) / r + finrank ℚ F * discrLogAbsDef_6 F := hR.finrank_le_fld_6
      _ = (logHeightFinrankDef_2 (R.value_2 G) - logNorm (R.value_2 G) / finrank ℚ F + r * (finrank ℚ F * discrLogAbsDef_6 F)) / r := by
        rw [add_div _ (r * _ : ℝ), mul_div_cancel_left₀ _ h_finrank_lt_hyp_28.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right h_finrank_lt_hyp_28).mpr (by linarith)
  · linarith [hR.finrank_le_fld_2]

end Arithmetic2.WittSubspaceNs82
