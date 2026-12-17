module
public import Proofs.Measure.MeasureZmodNnreal25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem log_le_lem_555 {P M aux_sym_8064 T h : ℝ} (aux_sym_5952 : 2 ≤ aux_sym_8064) (hT : 100 ≤ T) (hP0 : 0 ≤ P) (h_step_31127 : P ≤ M)
    (hh : h ≤ P * ((1 / aux_sym_8064) * Real.log (1 / (1 / aux_sym_8064)) + 2 * (1 / aux_sym_8064) +
      ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹))) :
    2 * √h ≤ √M * (4 * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + 4 / T) := by
  have h_step_35628 : 0 < aux_sym_8064 := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_53267 : Real.log 2 ≤ Real.log aux_sym_8064 := Real.log_le_log (by norm_num) aux_sym_5952
  have aux_sym_7560 := Real.log_two_gt_d9
  have hx0 : 0 ≤ 10 * Real.log aux_sym_8064 / aux_sym_8064 := div_nonneg (by linarith) h_step_35628.le
  have ha : (1 / aux_sym_8064) * Real.log (1 / (1 / aux_sym_8064)) + 2 * (1 / aux_sym_8064) ≤ 10 * Real.log aux_sym_8064 / aux_sym_8064 := by
    rw [one_div_one_div]
    have e : (1 / aux_sym_8064) * Real.log aux_sym_8064 + 2 * (1 / aux_sym_8064) = (Real.log aux_sym_8064 + 2) / aux_sym_8064 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) h_step_35628.le
  have hb : (T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹ ≤ (1 / T) ^ 2 := by
    have h_step_42574 : Real.log (1 / (T ^ 8)⁻¹) = 8 * Real.log T := by
      rw [one_div, inv_inv, Real.log_pow]; norm_num
    have h_step_10141 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos aux_sym_4786).trans (by linarith)
    have h5 : (100 : ℝ) ≤ T ^ 5 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    have aux_sym_10106 : 100 * T ≤ T ^ 6 := by
      have aux_sym_8197 : T ^ 6 = T * T ^ 5 := by ring
      rw [aux_sym_8197]; nlinarith
    have hs0 : 0 ≤ (T ^ 8)⁻¹ := by positivity
    have hy : (1 / T) ^ 2 = (T ^ 8)⁻¹ * T ^ 6 := by
      have hT' : T ≠ 0 := aux_sym_4786.ne'
      field_simp
    rw [h_step_42574, hy]
    have hk : 8 * Real.log T + 2 ≤ T ^ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hs0]
  set x := √(10 * Real.log aux_sym_8064 / aux_sym_8064) with h_step_5469
  have hxx : x ^ 2 = 10 * Real.log aux_sym_8064 / aux_sym_8064 := Real.sq_sqrt hx0
  have h_step_54125 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ 1 / T := by positivity
  have h_step_6154 : 0 ≤ x ^ 2 + (1 / T) ^ 2 := by positivity
  have aux_sym_7333 : 0 ≤ M := hP0.trans h_step_31127
  have hab : h ≤ M * (x ^ 2 + (1 / T) ^ 2) := by
    have hsum : (1 / aux_sym_8064) * Real.log (1 / (1 / aux_sym_8064)) + 2 * (1 / aux_sym_8064) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) ≤ x ^ 2 + (1 / T) ^ 2 := by
      rw [hxx]; linarith
    calc h ≤ _ := hh
      _ ≤ P * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_left hsum hP0
      _ ≤ M * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_right h_step_31127 h_step_6154
  have hsq : √h ≤ √M * (x + 1 / T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ x + 1 / T), ← Real.sqrt_mul aux_sym_7333]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg aux_sym_7333 (mul_nonneg h_step_54125 hy0)]
  have h_step_35520 : 0 ≤ √M := Real.sqrt_nonneg _
  have aux_sym_755 : 4 / T = 4 * (1 / T) := by ring
  rw [aux_sym_755]
  nlinarith [mul_nonneg h_step_35520 h_step_54125, mul_nonneg h_step_35520 hy0]

end aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460
