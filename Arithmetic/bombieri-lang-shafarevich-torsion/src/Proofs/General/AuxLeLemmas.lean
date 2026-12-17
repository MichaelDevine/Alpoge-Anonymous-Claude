import Proofs.General.AuxLemmas648

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654

private lemma aux_le_lem_8668 (g E : ℕ) (c D : ℝ) (hc : 1 / (2 : ℝ) ^ E ≤ c)
    (hD : D ≤ 3 ^ g) :
    (6 * g + 4) / c ^ 2 + (6 * D + 1) / c ^ 4 ≤
      (((6 * g + 4) * (2 ^ E) ^ 2 + (6 * 3 ^ g + 1) * (2 ^ E) ^ 4 : ℕ) : ℝ) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have ht : 1 / c ≤ 2 ^ E := by
    rw [one_div_le hc0 (by positivity)]
    exact hc
  have aux_sym_9449 : 0 ≤ 1 / c := by positivity
  have h2 : (1 / c) ^ 2 ≤ ((2 : ℝ) ^ E) ^ 2 := pow_le_pow_left₀ aux_sym_9449 ht 2
  have h4 : (1 / c) ^ 4 ≤ ((2 : ℝ) ^ E) ^ 4 := pow_le_pow_left₀ aux_sym_9449 ht 4
  have hD' : 6 * D + 1 ≤ 6 * (3 : ℝ) ^ g + 1 := by linarith
  rw [div_eq_mul_one_div (6 * (g : ℝ) + 4), div_eq_mul_one_div (6 * D + 1), ← one_div_pow,
    ← one_div_pow]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    (mul_le_mul hD' h4 (by positivity) (by positivity))

private lemma aux_le_lem_1998 (g : ℕ) :
    (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 + 1 ≤
      2 ^ (8 * g * g + 6 * g + 8) := by
  set P := 2 ^ (2 * g * g + g + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have h_step_28177 : P ^ 2 ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  have h2g : 2 ^ g ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3g : 3 ^ g ≤ 2 ^ (2 * g) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) g
  have hQ : 1 ≤ 2 ^ (2 * g) * P ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have aux_sym_8200 : 2 ^ (8 * g * g + 6 * g + 8) = 16 * (2 ^ (2 * g) * P ^ 4) := by
    rw [hP]
    ring
  rw [aux_sym_8200]
  have e1 : (6 * g + 4) * P ^ 2 ≤ (8 * 2 ^ (2 * g)) * P ^ 4 :=
    Nat.mul_le_mul (by omega) h_step_28177
  have e2 : (6 * 3 ^ g + 1) * P ^ 4 ≤ (7 * 2 ^ (2 * g)) * P ^ 4 :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

private lemma aux_le_lem_10358 (g : ℕ) : 4 * g + 4 ≤ 2 ^ (g + 2) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma aux_le_lem_1638 (g : ℕ) : 8 * g * g + 6 * g + 8 ≤ 2 ^ (4 * g + 4) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (4 * (n + 1) + 4) = 16 * 2 ^ (4 * n + 4) := by ring
    rw [h]
    nlinarith

private lemma aux_lem_33159 (g : ℕ) : 8 * g * g + 6 * g + 8 ≤ 2 ^ 2 ^ (g + 2) :=
  (aux_le_lem_1638 g).trans
    (Nat.pow_le_pow_right (by norm_num) (aux_le_lem_10358 g))

theorem aux_lem_17620 : auxDef_13415 := by
  intro h_step_37966 h_step_9028 h_step_15133 g
  have hceil : ⌈(6 * (g : ℝ) + 4) / auxDef_3654 g ^ 2 +
      (6 * AuxNs2202.expSumProdDef g + 1) / auxDef_3654 g ^ 4⌉₊ ≤
      (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 :=
    Nat.ceil_le.mpr (aux_le_lem_8668 g _ _ _ (h_step_15133 g) (h_step_9028 g))
  have h_step_5677 : 2 ^ (8 * g * g + 6 * g + 8) ≤ 2 ^ 2 ^ 2 ^ (g + 2) :=
    Nat.pow_le_pow_right (by norm_num) (aux_lem_33159 g)
  unfold auxDef_1384 AuxNs2202.aux_sym_1745 auxDef_13551
  calc _ ≤ (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 + 1 := by omega
    _ ≤ 2 ^ (8 * g * g + 6 * g + 8) := aux_le_lem_1998 g
    _ ≤ 2 ^ 2 ^ 2 ^ (g + 2) := h_step_5677
    _ ≤ ack 4 (g + 5) := h_step_37966 g

end aux_sym_5167.aux_sym_6953

