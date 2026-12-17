module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

private theorem aux_le_lem_5147 {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (1 : ℚ) / n ≤ 1 / m :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn)

private theorem aux_le_lem_223 {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / p + 1 / q < 1) : (1 : ℚ) / p + 1 / q ≤ 5 / 6 := by
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have aux_sym_2439 : (0 : ℚ) < 1 / q := by positivity
  obtain hp1 | hp2 := lt_or_ge p 2
  · obtain rfl : p = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  obtain aux_sym_1386 | aux_sym_5010 := lt_or_ge q 2
  · obtain rfl : q = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hp' : (1 : ℚ) / p ≤ 1 / 2 := by
    simpa using aux_le_lem_5147 (m := 2) (by norm_num) hp2
  have hq' : (1 : ℚ) / q ≤ 1 / 2 := by
    simpa using aux_le_lem_5147 (m := 2) (by norm_num) aux_sym_5010
  obtain hp3 | hp3 := le_or_gt 3 p
  · have : (1 : ℚ) / p ≤ 1 / 3 := by
      simpa using aux_le_lem_5147 (m := 3) (by norm_num) hp3
    linarith
  obtain hq3 | hq3 := le_or_gt 3 q
  · have : (1 : ℚ) / q ≤ 1 / 3 := by
      simpa using aux_le_lem_5147 (m := 3) (by norm_num) hq3
    linarith
  obtain rfl : p = 2 := by omega
  obtain rfl : q = 2 := by omega
  norm_num at h

theorem aux_lem_925 : auxDef_7478 := by
  intro p q r hp hq hr h
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have aux_sym_2439 : (0 : ℚ) < 1 / q := by positivity
  have hr0 : (0 : ℚ) < 1 / r := by positivity
  have aux_sym_650 {n : ℕ} (hn : 7 ≤ n) : (1 : ℚ) / n ≤ 1 / 7 := by
    simpa using aux_le_lem_5147 (m := 7) (by norm_num) hn
  obtain h_step_17367 | h_step_17367 := le_or_gt 7 r
  · linarith [aux_le_lem_223 hp hq (by linarith), aux_sym_650 h_step_17367]
  obtain h_step_8426 | h_step_8426 := le_or_gt 7 q
  · linarith [aux_le_lem_223 hp hr (by linarith), aux_sym_650 h_step_8426]
  obtain h_step_6784 | h_step_6784 := le_or_gt 7 p
  · linarith [aux_le_lem_223 hq hr (by linarith), aux_sym_650 h_step_6784]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> revert h <;> norm_num

end AuxNs3019
