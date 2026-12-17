module

public import Proofs.Measure.MeasureZmodFilter17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem nnreal_le_lem_78 {m k d : ℕ} (aux_sym_5302 : k + (d + 1) = m) :
    nnrealDef_127 m k ≤ 1 ∧ ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * nnrealDef_127 m k ∧
      ((4 * m + k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * (1 - nnrealDef_127 m k) := by
  have hm : (0 : ℝ≥0) < 5 * m := mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < m))
  have h2 : ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * nnrealDef_127 m k := by
    unfold nnrealDef_127
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hm.ne'])
    | (field_simp)
    | (rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨?_, h2, ?_⟩
  · unfold nnrealDef_127
    rw [div_le_one hm]
    exact_mod_cast (by omega : m - k ≤ 5 * m)
  · rw [mul_tsub, mul_one, ← h2]
    refine eq_tsub_of_add_eq ?_
    have h4 : 4 * m + k + (m - k) = 5 * m := by omega
    exact_mod_cast h4

theorem aux_le_lem_5896 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) :
    aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 ∧ 2 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 ∧ 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by
  obtain ⟨aux_sym_8951, -, -⟩ := hT
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) aux_sym_8951
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) aux_sym_2708
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  unfold aux_sym_7357.aux_decl_302
  refine ⟨Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num), ?_, Real.rpow_nonneg aux_sym_4786.le _⟩
  have hs : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith only [aux_sym_2708])).2 (by linarith only [aux_sym_2708])
  have h1 : (2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
    le_trans hs (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h2 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) / sc.T := by
    rw [← Real.rpow_sub_one aux_sym_4786.ne']
    congr 1
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 aux_sym_4786.le

end aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077
