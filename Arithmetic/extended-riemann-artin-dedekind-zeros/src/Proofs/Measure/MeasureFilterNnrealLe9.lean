module

public import Proofs.Measure.MeasureZmodFilter11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_le_lem_1079 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) : (200 : ℝ) ≤ sc.T ^ (1 / 1100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have h1 : (200 : ℝ) ^ 1100 ≤ sc.T := by
    calc (200 : ℝ) ^ 1100 ≤ (10 ^ 3) ^ 1100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 1100
      _ = 10 ^ 3300 := by rw [← pow_mul]
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT
  have h2 : ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (200 : ℝ) = ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) := h2.symm
    _ ≤ sc.T ^ (1 / 1100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

theorem aux_le_lem_2767 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {a b : ℝ} (hab : 1 / 1100 ≤ b - a) :
    200 * sc.T ^ (-b) ≤ sc.T ^ (-a) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h1 : (200 : ℝ) ≤ sc.T ^ (b - a) :=
    (aux_le_lem_1079 aux_sym_9897).trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 hab)
  have h2 : sc.T ^ (-a) = sc.T ^ (b - a) * sc.T ^ (-b) := by
    rw [← Real.rpow_add aux_sym_4786]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg aux_sym_4786.le _)

theorem aux_eq_lem_6541 {sc : AuxStruct286} (k : ℕ) : aux_sym_7357.aux_decl_302 sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := rfl

theorem aux_le_lem_1936 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) :
    sc.T ^ (1 / 1000 : ℝ) * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 / 200 ∧ 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 / 200 ∧
      aux_sym_7357.aux_decl_302 sc 6 ≤ aux_sym_7357.aux_decl_302 sc 7 / 200 ∧ aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 7 / 200 ∧
      1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 7 / 200 ∧ aux_sym_7357.aux_decl_302 sc 6 ≤ 1 / 8 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hinv : 1 / sc.T = sc.T ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
  have aux_sym_6595 : sc.T ^ (1 / 1000 : ℝ) * aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ (-(757 / 243000 : ℝ)) := by
    rw [aux_eq_lem_6541, ← Real.rpow_add aux_sym_4786]
    norm_num
  have aux_sym_8197 : aux_sym_7357.aux_decl_302 sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [aux_eq_lem_6541]; norm_num
  have h_step_33036 : aux_sym_7357.aux_decl_302 sc 7 = sc.T ^ (-(1 / 2187 : ℝ)) := by rw [aux_eq_lem_6541]; norm_num
  have e1 : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [aux_eq_lem_6541]; norm_num
  have g1 := aux_le_lem_2767 aux_sym_9897 (a := 1 / 729) (b := 757 / 243000) (by norm_num)
  have g2 := aux_le_lem_2767 aux_sym_9897 (a := 1 / 729) (b := 1) (by norm_num)
  have aux_sym_8244 := aux_le_lem_2767 aux_sym_9897 (a := 1 / 2187) (b := 1 / 729) (by norm_num)
  have aux_sym_10718 := aux_le_lem_2767 aux_sym_9897 (a := 1 / 2187) (b := 1 / 3) (by norm_num)
  have aux_sym_1654 := aux_le_lem_2767 aux_sym_9897 (a := 1 / 2187) (b := 1) (by norm_num)
  have aux_sym_4651 := aux_le_lem_2767 aux_sym_9897 (a := 0) (b := 1 / 729) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at aux_sym_4651
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aux_sym_6595, aux_sym_8197]; linarith
  · rw [hinv, aux_sym_8197]; linarith
  · rw [aux_sym_8197, h_step_33036]; linarith
  · rw [e1, h_step_33036]; linarith
  · rw [hinv, h_step_33036]; linarith
  · rw [aux_sym_8197]; linarith

end aux_sym_10207.aux_sym_86.AuxNs4733
