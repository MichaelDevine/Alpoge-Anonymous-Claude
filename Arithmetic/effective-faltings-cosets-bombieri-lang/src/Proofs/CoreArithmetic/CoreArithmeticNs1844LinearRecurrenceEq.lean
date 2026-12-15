module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844NcardAbsExists

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

namespace CoreArithmeticNs3126

theorem linear_recurrence_eq_lem_56 {e : ℕ} (he : 2 ≤ e) : 2 * ((e - 3 * (e % 2)) / 2) + 3 * (e % 2) = e := by
  omega

theorem core_arithmetic_le_lem_1352 {n p : ℕ} (hn : IsPrimeEqZeroPred22 n) (hp : p ∈ n.primeFactors) :
    2 ≤ n.factorization p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  exact (hpp.pow_dvd_iff_le_factorization hn.1.ne').1 (hn.2 p hpp hpd)

end CoreArithmeticNs3126

open CoreArithmeticNs3126 in
theorem supp_prod_mem_lem : CoreArithmeticNs3126 := by
  intro n hn
  refine ⟨∏ p ∈ n.primeFactors, p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2),
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2), ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.1.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm _ 2, mul_comm _ 3,
    linear_recurrence_eq_lem_56 (core_arithmetic_le_lem_1352 hn hp)]

end Arithmetic2.CoreArithmeticNs1844
