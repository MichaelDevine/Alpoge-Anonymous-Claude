module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

private theorem core_arithmetic_le_lem_3350 {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (1 : ℚ) / n ≤ 1 / m :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn)

private theorem core_arithmetic_le_lem_192 {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / p + 1 / q < 1) : (1 : ℚ) / p + 1 / q ≤ 5 / 6 := by
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have polynomial_rings_eq_lem_1442 : (0 : ℚ) < 1 / q := by positivity
  obtain hp1 | hp2 := lt_or_ge p 2
  · obtain rfl : p = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  obtain polynomial_rings_eq_lem_774 | norm_le_lem_540 := lt_or_ge q 2
  · obtain rfl : q = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hp' : (1 : ℚ) / p ≤ 1 / 2 := by
    simpa using core_arithmetic_le_lem_3350 (m := 2) (by norm_num) hp2
  have hq' : (1 : ℚ) / q ≤ 1 / 2 := by
    simpa using core_arithmetic_le_lem_3350 (m := 2) (by norm_num) norm_le_lem_540
  obtain hp3 | hp3 := le_or_gt 3 p
  · have : (1 : ℚ) / p ≤ 1 / 3 := by
      simpa using core_arithmetic_le_lem_3350 (m := 3) (by norm_num) hp3
    linarith
  obtain hq3 | hq3 := le_or_gt 3 q
  · have : (1 : ℚ) / q ≤ 1 / 3 := by
      simpa using core_arithmetic_le_lem_3350 (m := 3) (by norm_num) hq3
    linarith
  obtain rfl : p = 2 := by omega
  obtain rfl : q = 2 := by omega
  norm_num at h

theorem core_arithmetic_lt_lem_10 : IsPolynomialRingsLePred110 := by
  intro p q r hp hq hr h
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have polynomial_rings_eq_lem_1442 : (0 : ℚ) < 1 / q := by positivity
  have hr0 : (0 : ℚ) < 1 / r := by positivity
  have computable_eq_lem_80 {n : ℕ} (hn : 7 ≤ n) : (1 : ℚ) / n ≤ 1 / 7 := by
    simpa using core_arithmetic_le_lem_3350 (m := 7) (by norm_num) hn
  obtain h_step_hyp_19610 | h_step_hyp_19610 := le_or_gt 7 r
  · linarith [core_arithmetic_le_lem_192 hp hq (by linarith), computable_eq_lem_80 h_step_hyp_19610]
  obtain h_step_hyp_9584 | h_step_hyp_9584 := le_or_gt 7 q
  · linarith [core_arithmetic_le_lem_192 hp hr (by linarith), computable_eq_lem_80 h_step_hyp_9584]
  obtain h_le_hyp_1826 | h_le_hyp_1826 := le_or_gt 7 p
  · linarith [core_arithmetic_le_lem_192 hq hr (by linarith), computable_eq_lem_80 h_le_hyp_1826]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> revert h <;> norm_num

end Corollaries
