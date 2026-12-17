import Proofs.MvPolynomial.MvpolySubmodulePrime23
import Proofs.General.AuxEqZeroLemmas

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514

theorem aux_eq_lem_6606 (k s : ℕ) (hk : 1 ≤ k) :
    auxDef_12410 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have aux_sym_6142 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : aux_sym_2158 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold aux_sym_2158; field_simp
  unfold auxDef_12410 aux_sym_6769 aux_sym_5202
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold aux_sym_2158
  push_cast
  field_simp
  ring

theorem aux_le_lem_2225 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem aux_eq_lem_9054 (k s : ℕ) (hk : 1 ≤ k) :
    aux_sym_3479 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold aux_sym_3479
  rw [aux_eq_lem_6606 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem aux_lt_lem_353 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : finsetSumDef_30 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have hq : 0 < aux_sym_5202 k := by unfold aux_sym_5202; positivity
  have aux_sym_8919 : aux_sym_2158 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold aux_sym_2158; field_simp
  have hr0 : 0 ≤ aux_sym_2158 k / (k : ℝ) ^ 2 := by rw [aux_sym_8919]; positivity
  have h_step_54209 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : aux_sym_2158 k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [aux_sym_8919, div_le_one (by positivity)]; linarith
  have h_step_20869 : (k : ℝ) * (aux_sym_2158 k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [aux_sym_8919, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_step_12338 : ∀ i ∈ Finset.Ioc 0 s,
      aux_sym_6769 k s i ≤ 1 / (4 * aux_sym_5202 k) * (aux_sym_2158 k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold aux_sym_6769
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, aux_sym_6769 k s i ≤ 1 / (4 * aux_sym_5202 k) * (k * (aux_sym_2158 k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum h_step_12338).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have h_step_7003 : auxDef_12410 k s ≤ 1 / 2 := by
    rw [aux_eq_lem_6606 k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast aux_le_lem_2225 k s hk
  have hqs : aux_sym_5202 k * ∑ i ∈ Finset.Ioc 0 s, aux_sym_6769 k s i ≤ (k * (aux_sym_2158 k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ aux_sym_5202 k * (1 / (4 * aux_sym_5202 k) * (k * (aux_sym_2158 k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold finsetSumDef_30
  linarith

theorem aux_lt_lem_1145 (k s : ℕ) (hk : 1 ≤ k) : 0 < auxDef_12410 k s := by
  have hX2 := aux_le_lem_2225 k s hk
  have h_step_24650 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [aux_eq_lem_6606 k s hk]
  exact one_div_pos.mpr h_step_24650

end aux_sym_5167.aux_sym_10514
