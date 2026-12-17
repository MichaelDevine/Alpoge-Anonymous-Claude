module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField11

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

open aux_sym_4157 Real

theorem aux_lem_1542 : expLogDef_11 := by
  intro p d M h G W W' I N Y hh hp hM hG hW hI hN h_step_11863 h_step_15713 aux_sym_8976 h_step_10076 h_step_698 aux_sym_10764
  set l := aux_sym_226 d h p with hl
  have h_step_54809 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hdl : 10 ^ 4 * (d * (Real.log p + 1)) ≤ l - 10 ^ 8 := by
    rw [hl]; unfold aux_sym_226
    have : (0 : ℝ) ≤ 10 ^ 4 * d * h := by positivity
    nlinarith
  have aux_sym_6653 : (0 : ℝ) ≤ d * (Real.log p + 1) := by positivity
  have h_step_42574 : (10 : ℝ) ^ 8 ≤ l := by linarith
  have h_step_17229 : (0 : ℝ) < l := by linarith
  have hMr : ((M : ℝ)) ^ 4 ≤ p := by exact_mod_cast hM
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (by positivity) hp
  have hI0 : 0 < I := by
    rcases hI.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h_step_15713; simp at h_step_15713; linarith
  have h_step_33655 : 0 ≤ Y := by
    by_contra hc
    push Not at hc
    have : Y * N < 0 := mul_neg_of_neg_of_pos hc (by linarith)
    have : (0 : ℝ) ≤ p * I := by positivity
    linarith
  have aux_sym_4677 : (p : ℝ) ≤ 5 * l * (M : ℝ) ^ 2 * Y := by
    have h1 : (p : ℝ) * I ≤ 5 * l * (M : ℝ) ^ 2 * Y * I := by
      rw [← h_step_11863]
      have := mul_le_mul_of_nonneg_left h_step_15713 h_step_33655
      nlinarith
    exact le_of_mul_le_mul_right h1 hI0
  have h_step_22061 : (p : ℝ) ≤ 25 * l ^ 2 * Y ^ 2 := by
    have h1 : (p : ℝ) * p ≤ (5 * l * (M : ℝ) ^ 2 * Y) ^ 2 := by
      rw [sq]; exact mul_le_mul aux_sym_4677 aux_sym_4677 hp0.le (le_trans hp0.le aux_sym_4677)
    have h2 : (5 * l * (M : ℝ) ^ 2 * Y) ^ 2 = 25 * l ^ 2 * Y ^ 2 * (M : ℝ) ^ 4 := by ring
    have h3 : 25 * l ^ 2 * Y ^ 2 * (M : ℝ) ^ 4 ≤ 25 * l ^ 2 * Y ^ 2 * p :=
      mul_le_mul_of_nonneg_left hMr (by positivity)
    have h4 : (p : ℝ) * p ≤ 25 * l ^ 2 * Y ^ 2 * p := by linarith
    nlinarith
  have h_step_42510 : (2500 : ℝ) * l ^ 4 ≤ l ^ 30 := by
    have h1 : (2500 : ℝ) ≤ l ^ 26 :=
      le_trans (by norm_num) (le_trans h_step_42574 (le_self_pow₀ (by linarith) (by norm_num)))
    calc (2500 : ℝ) * l ^ 4 ≤ l ^ 26 * l ^ 4 := by
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = l ^ 30 := by ring
  have h_step_6560 : 10 * l ≤ Y := by
    have h1 : (10 * l) ^ 2 < Y ^ 2 := by nlinarith
    exact (lt_of_pow_lt_pow_left₀ 2 h_step_33655 h1).le
  have h_step_40752 : 1 ≤ Y := by linarith
  have h_step_12837 := aux_sym_10764 h_step_40752
  have h_step_15307 : 0 < W' := by
    by_contra hc
    push Not at hc
    have : (p : ℝ) * W' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le hc
    linarith
  have h_step_6928 : -Real.log W ≤ l / 100 := by
    have := Real.log_le_log (inv_pos.mpr hW) h_step_10076
    rwa [Real.log_inv, Real.log_exp] at this
  have h_step_2307 : Real.log W ≤ Real.log p + Real.log W' := by
    rw [← Real.log_mul hp0.ne' h_step_15307.ne']
    exact Real.log_le_log hW h_step_698
  have h_step_46111 : Real.log G ≤ 4 * Real.log 10 - 4 * Real.log W' - π * Y := by
    have h1 := Real.log_le_log hG h_step_12837
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_step_25706 : 4 * Real.log (10 : ℝ) ≤ 10 ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  have h_step_53934 : Real.log (7 : ℝ) ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have h_step_33361 : (d : ℝ) * Real.log (7 * p) ≤ 6 * (d * (Real.log p + 1)) := by
    rw [Real.log_mul (by norm_num) hp0.ne']
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have h_step_44425 : Real.log l ≤ l := by
    have := Real.log_le_sub_one_of_pos h_step_17229
    linarith
  have h_step_8188 : Real.log Y ≤ 99 + Y / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Y / 100 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
    linarith
  have h_step_42698 : Real.log (25 : ℝ) ≤ 24 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 by norm_num)
    linarith
  have h_step_45122 : Real.log p ≤ 24 + 2 * l + 2 * (99 + Y / 100) := by
    have h1 := Real.log_le_log hp0 h_step_22061
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_step_9106 : 3 * Y ≤ π * Y := mul_le_mul_of_nonneg_right Real.pi_gt_three.le h_step_33655
  linarith

end AuxNs3019.AuxNs6114.AuxNs2389
