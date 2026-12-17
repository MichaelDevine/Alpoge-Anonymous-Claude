module
public import Proofs.General.Log13

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

namespace AuxNs5353

theorem aux_eq_lem_1145 {e : ℕ} (he : 2 ≤ e) : 2 * ((e - 3 * (e % 2)) / 2) + 3 * (e % 2) = e := by
  omega

theorem aux_le_lem_1958 {n p : ℕ} (hn : primeDef_187 n) (hp : p ∈ n.primeFactors) :
    2 ≤ n.factorization p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  exact (hpp.pow_dvd_iff_le_factorization hn.1.ne').1 (hn.2 p hpp hpd)

end AuxNs5353

open AuxNs5353 in
theorem aux_lem_2288 : AuxNs5353 := by
  intro n hn
  refine ⟨∏ p ∈ n.primeFactors, p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2),
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2), ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.1.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm _ 2, mul_comm _ 3,
    aux_eq_lem_1145 (aux_le_lem_1958 hn hp)]

end aux_sym_5167.AuxNs3164
