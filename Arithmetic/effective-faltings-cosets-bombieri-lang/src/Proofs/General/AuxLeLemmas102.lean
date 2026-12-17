module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

private theorem aux_le_lem_5993 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : (m, n) ≠ (2, 2)) : (1 : ℝ) / m + 1 / n ≤ 5 / 6 := by
  have aux_sym_8036 : ¬(m = 2 ∧ n = 2) := fun h => hmn (by rw [h.1, h.2])
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases (by omega : 3 ≤ m ∨ 3 ≤ n) with h | h
  · have h3 : (3 : ℝ) ≤ m := by exact_mod_cast h
    have : (1 : ℝ) / m ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    have : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
    linarith
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h
    have : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm'
    have : (1 : ℝ) / n ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    linarith

theorem aux_lem_15461 : auxDef_4369 := by
  rintro ⟨K, hK⟩ A B k hA hB hk
  set C : ℝ := K * ((auxDef_4907 (A * B) : ℝ) * |(k : ℝ)|) ^ (1 + 1 / 11 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge (C ^ 11)
  refine (Set.finite_Iic ((N, N, N, N) : ℕ × ℕ × ℕ × ℕ)).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hmn, heq⟩
  dsimp only at hx hy hm hn hmn heq
  have h := hK A B x y m n hA hB (by omega) (by omega) (by omega) (by omega) (heq ▸ hk)
  rw [heq] at h
  push_cast at h
  set M := max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|
  have hA1 : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
  have hB1 : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
  have hxm : (x : ℝ) ^ m ≤ |(A : ℝ) * (x : ℝ) ^ m| := by
    rw [abs_mul, abs_of_nonneg (a := (x : ℝ) ^ m) (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hA1
  have h_step_16070 : (y : ℝ) ^ n ≤ |(B : ℝ) * (y : ℝ) ^ n| := by
    rw [abs_mul, abs_of_nonneg (a := (y : ℝ) ^ n) (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hB1
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hM1 : 1 ≤ M := le_max_of_le_left ((one_le_pow₀ hx1).trans hxm)
  have aux_sym_5102 : M ^ ((11 : ℕ)⁻¹ : ℝ) ≤ C := by
    refine (Real.rpow_le_rpow_of_exponent_le hM1 ?_).trans h
    have := aux_le_lem_5993 hm hn hmn
    push_cast
    linarith
  have hMN : M ≤ N := by
    rw [← Real.rpow_inv_natCast_pow (by positivity : 0 ≤ M) (by norm_num : (11 : ℕ) ≠ 0)]
    exact (pow_le_pow_left₀ (by positivity) aux_sym_5102 11).trans hN
  have h_step_14239 : x ^ m ≤ N := by exact_mod_cast hxm.trans ((le_max_left _ _).trans hMN)
  have h_step_18367 : y ^ n ≤ N := by exact_mod_cast h_step_16070.trans ((le_max_right _ _).trans hMN)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Nat.le_self_pow (by omega) x).trans h_step_14239
  · exact (Nat.le_self_pow (by omega) y).trans h_step_18367
  · exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hx m)).trans h_step_14239
  · exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hy n)).trans h_step_18367

end AuxNs3019
