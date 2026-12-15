module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

namespace CoreArithmeticNs1494

theorem core_arithmetic_ne_zero_lem_742 {m N : ℕ} (hm : 0 < m) (hN : N ≠ 0) : naturalRadical (m ^ N) ≤ m := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow m hN]
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem core_arithmetic_le_lem_6412 {κ C N A B A' B' : ℕ} (h : IsAbsSumProdEqZeroPred 4 κ C) (hN : N ≠ 0)
    (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B')
    (hsum : A ^ N + B ^ N = A' ^ N + B' ^ N)
    (hg : Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1)
    (core_arithmetic_eq_lem_15176 : IsSumNeZeroPred34 ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N])
    (i : Fin 4) : (![A, B, A', B'] i) ^ N ≤ C * (A * B * A' * B') ^ κ := by
  have vec_zero : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 0 = (A : ℤ) ^ N := rfl
  have h_step_hyp_17062 : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 1 = (B : ℤ) ^ N := rfl
  have matrix_linear_exists_lem_356 : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 2 = -(A' : ℤ) ^ N :=
    rfl
  have witt_subspace_prop_lem_898 : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 3 =
      -(B' : ℤ) ^ N := rfl
  have hz : ∑ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j = 0 := by
    rw [Fin.sum_univ_four, vec_zero, h_step_hyp_17062, matrix_linear_exists_lem_356, witt_subspace_prop_lem_898]
    have : ((A ^ N + B ^ N : ℕ) : ℤ) = ((A' ^ N + B' ^ N : ℕ) : ℤ) := by rw [hsum]
    push_cast at this
    linarith
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs =
      (A * B * A' * B') ^ N := by
    rw [Fin.prod_univ_four, vec_zero, h_step_hyp_17062, matrix_linear_exists_lem_356, witt_subspace_prop_lem_898]
    have : (A : ℤ) ^ N * (B : ℤ) ^ N * -(A' : ℤ) ^ N * -(B' : ℤ) ^ N =
        ((A * B * A' * B' : ℕ) : ℤ) ^ N := by
      push_cast; ring
    rw [this, Int.natAbs_pow, Int.natAbs_natCast]
  have hP : 0 < A * B * A' * B' := by positivity
  have h_integral_hyp_2 : (naturalRadical (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs
      : ℝ) ≤ (A * B * A' * B' : ℕ) := by
    rw [mvpoly_poly_tot_deg_le_lem_206]; exact_mod_cast core_arithmetic_ne_zero_lem_742 hP hN
  have hi := h _ hz hg core_arithmetic_eq_lem_15176 i
  rw [Real.rpow_natCast] at hi
  have hle : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| ≤
      (C : ℝ) * ((A * B * A' * B' : ℕ) : ℝ) ^ κ :=
    hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h_integral_hyp_2 κ)
      (Nat.cast_nonneg _))
  have hc : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| =
      ((![A, B, A', B'] i) ^ N : ℕ) := by
    fin_cases i <;> simp [abs_pow]
  rw [hc] at hle
  exact_mod_cast hle

end CoreArithmeticNs1494

open CoreArithmeticNs1494 in
theorem core_arithmetic_ne_zero_lem_246 : CoreArithmeticNs1494 := by
  intro κ C h N A B A' B' hA hB hA' hB' h_le_hyp_2876 hsum hg core_arithmetic_eq_lem_15176 h_abs_le_hyp_192
  have hN : N ≠ 0 := by omega
  have hb := core_arithmetic_le_lem_6412 h hN hA hB hA' hB' hsum hg core_arithmetic_eq_lem_15176
  set M := max (max A B) (max A' B') with h_step_hyp_22732
  have h_mem_hyp_2498 : A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_card_le_hyp_130 : B ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_hyp_10160 : A' ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_hyp_10428 : B' ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMN : M ^ N ≤ C * (A * B * A' * B') ^ κ := by
    rcases max_choice (max A B) (max A' B') with h1 | h1 <;> rw [h_step_hyp_22732, h1]
    · rcases max_choice A B with h2 | h2 <;> rw [h2]
      · exact hb 0
      · exact hb 1
    · rcases max_choice A' B' with h2 | h2 <;> rw [h2]
      · exact hb 2
      · exact hb 3
  have hP : A * B * A' * B' ≤ M ^ 4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h_mem_hyp_2498 h_card_le_hyp_130) h_le_hyp_10160) h_le_hyp_10428
    simpa [pow_succ, mul_assoc] using this
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have : A = A' := by omega
    exact h_le_hyp_2876 this
  have h_le_hyp_6800 : M ^ N ≤ C * M ^ (4 * κ) := by
    calc M ^ N ≤ C * (A * B * A' * B') ^ κ := hMN
      _ ≤ C * (M ^ 4) ^ κ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP κ)
      _ = C * M ^ (4 * κ) := by rw [← pow_mul]
  have hsplit : M ^ N = M ^ (4 * κ) * M ^ (N - 4 * κ) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < M ^ (4 * κ) := by positivity
  have hle : M ^ (N - 4 * κ) ≤ C := by
    rw [hsplit, mul_comm C] at h_le_hyp_6800
    exact Nat.le_of_mul_le_mul_left h_le_hyp_6800 hpos
  have h2 : 2 ^ (C + 1) ≤ M ^ (N - 4 * κ) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hM2 _)
  have hC : C < 2 ^ (C + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num)
    (by omega))
  omega

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
