module
public import Proofs.NumberField.NumberFieldComputableCard

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private lemma aux_lem_33332 {ε K K' : ℝ} (h : NaturalInequalityAtInternal ε K) (hK : K ≤ K') : NaturalInequalityAtInternal ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma lt_of_weierstrass_lem_8 (W : WeierstrassCurve ℤ) : 0 < (aux_sym_5228 W : ℝ) := by
  unfold aux_sym_5228 prodDef_40
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma log_lt_lem_16 : log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma log_lem_37 (m : ℕ) (k L : ℝ) :
    (k + (1 + 1 / (3 * (m : ℝ) + 8)) * (log 36 + L)) / (2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8)))) =
      (3 * m + 8) / (6 * m + 6) * k + (1 / 2 + 1 / ((m : ℝ) + 1)) * (log 36 + L) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_21241 : (3 * (m : ℝ) + 8) ≠ 0 := by positivity
  have aux_sym_10106 : (6 * (m : ℝ) + 6) ≠ 0 := by positivity
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hden : 2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8))) = (6 * m + 6) / (3 * m + 8) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

theorem aux_lem_11433 : auxDef_13118 := by
  intro h_step_31185 K hK m W hΔ aux_sym_2099
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : ((aux_sym_1522 m : ℕ) : ℝ) + 1 = 3 * m + 8 := by
    simp only [aux_sym_1522]
    push_cast
    ring
  set K' : ℝ := max ((K (aux_sym_1522 m) : ℕ) : ℝ) 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have aux_sym_1276 : NaturalInequalityAtInternal (1 / (3 * (m : ℝ) + 8)) K' := by
    rw [← hn]
    exact aux_lem_33332 (hK (aux_sym_1522 m)) (le_max_left _ _)
  have hε0 : 0 < 1 / (3 * (m : ℝ) + 8) := by positivity
  have h_step_55810 : 1 / (3 * (m : ℝ) + 8) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := h_step_31185 _ K' hε0 h_step_55810 hK1 aux_sym_1276 W hΔ aux_sym_2099
  have hN := lt_of_weierstrass_lem_8 W
  rw [Real.log_mul (by norm_num) hN.ne', log_lem_37] at h
  have hC : ((auxDef_4914 K m : ℕ) : ℝ) = 2 * K' + 8 := by
    simp only [auxDef_4914, hK']
    push_cast
    ring
  rw [hC]
  have h_step_7659 := log_lt_lem_16
  have h_step_48463 : log 36 = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h_step_8470 : 0 < log 6 := Real.log_pos (by norm_num)
  have aux_sym_6142 : 0 ≤ log K' := Real.log_nonneg hK1
  have h_step_54400 : log K' ≤ K' - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha0 : 0 ≤ (3 * (m : ℝ) + 8) / (6 * m + 6) := by positivity
  have ha : (3 * (m : ℝ) + 8) / (6 * m + 6) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have aux_sym_6035 : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hak : (3 * (m : ℝ) + 8) / (6 * m + 6) * log K' ≤ 4 / 3 * log K' :=
    mul_le_mul_of_nonneg_right ha aux_sym_6142
  have h_step_50241 : (1 / 2 + 1 / ((m : ℝ) + 1)) * log 36 ≤ 3 / 2 * log 36 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [h_step_48463]; linarith)
  nlinarith
