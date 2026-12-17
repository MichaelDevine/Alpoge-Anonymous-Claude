module
public import Proofs.Finset.FinsetProd6

public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157

namespace AuxNs5394

private theorem aux_le_lem_2896 (p e : ℕ) (he : 1 ≤ e) :
    (if 2 ≤ e then p ^ e else 1) * p ^ 2 ≤ (p ^ e) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs <;> simp [Nat.zero_pow (by omega : 0 < e)]
  split_ifs with h2
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  · obtain rfl : e = 1 := by omega
    simp

private theorem prod_le_lem_22 (m : ℕ) :
    prodDef_55 m = ∏ p ∈ m.primeFactors,
      (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) := by
  rw [prodDef_55, Finset.prod_filter]

end AuxNs5394

open AuxNs5394 in
theorem aux_lem_29965 : AuxNs5394 := by
  intro m hm
  have aux_sym_8200 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  calc prodDef_55 m * aux_sym_9553 m ^ 2
      = ∏ p ∈ m.primeFactors,
          (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) * p ^ 2 := by
        rw [prod_le_lem_22, aux_sym_9553, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
        refine Finset.prod_le_prod fun p hp => aux_le_lem_2896 p _ ?_
        exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
          (Nat.dvd_of_mem_primeFactors hp))
    _ = m ^ 2 := by rw [Finset.prod_pow, aux_sym_8200]

end aux_sym_5167.AuxNs3164
