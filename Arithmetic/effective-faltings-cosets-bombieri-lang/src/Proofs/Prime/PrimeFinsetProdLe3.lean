module
public import Proofs.Prime.CoprimeFinsetProd

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem le_of_prime_lem_40 {K m : ℕ} (hm : 0 < m)
    (h : ∀ p, p.Prime → K ≤ p → p ∣ m → p ^ 2 ∣ m) : aux_sym_9553 m ^ 2 ≤ prodDef_78 K m * m := by
  classical
  have hdvd : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) ∣ m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have aux_sym_6094 := Nat.dvd_of_mem_primeFactors hp
    split_ifs with hK
    · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hm.ne' aux_sym_6094).ne'
    · exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hm.ne').1 (h p hpp (not_lt.1 hK) aux_sym_6094))
  have hsplit : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) =
      prodDef_78 K m * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), prodDef_78]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.1 hp).2
    · exact Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.1 hp).2
  have h_step_3470 : aux_sym_9553 m ^ 2 = prodDef_78 K m ^ 2 * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [aux_sym_9553, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), mul_pow, prodDef_78,
      Finset.prod_pow]
  calc aux_sym_9553 m ^ 2 = prodDef_78 K m * ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) := by
        rw [h_step_3470, hsplit]; ring
    _ ≤ prodDef_78 K m * m := Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hdvd)

end AuxNs3019
