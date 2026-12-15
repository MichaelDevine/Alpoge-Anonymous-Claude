module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844ProdExistsPred20

public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement

namespace CoreArithmeticNs3148

private theorem core_arithmetic_le_lem_1942 (p e : ℕ) (he : 1 ≤ e) :
    (if 2 ≤ e then p ^ e else 1) * p ^ 2 ≤ (p ^ e) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs <;> simp [Nat.zero_pow (by omega : 0 < e)]
  split_ifs with h2
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  · obtain rfl : e = 1 := by omega
    simp

private theorem prod_le_lem_102 (m : ℕ) :
    IsProdLePred20 m = ∏ p ∈ m.primeFactors,
      (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) := by
  rw [IsProdLePred20, Finset.prod_filter]

end CoreArithmeticNs3148

open CoreArithmeticNs3148 in
theorem prod_mem_lem_348 : CoreArithmeticNs3148 := by
  intro m hm
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  calc IsProdLePred20 m * naturalRadical m ^ 2
      = ∏ p ∈ m.primeFactors,
          (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) * p ^ 2 := by
        rw [prod_le_lem_102, naturalRadical, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
        refine Finset.prod_le_prod fun p hp => core_arithmetic_le_lem_1942 p _ ?_
        exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
          (Nat.dvd_of_mem_primeFactors hp))
    _ = m ^ 2 := by rw [Finset.prod_pow, mvpoly_poly_tot_deg_le_lem_206]

end Arithmetic2.CoreArithmeticNs1844
