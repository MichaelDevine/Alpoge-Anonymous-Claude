module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_lt_lem_935 (m : ℕ) : 0 < aux_sym_9553 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma aux_le_lem_9680 (m n : ℕ) : aux_sym_9553 (m * n) ≤ aux_sym_9553 m * aux_sym_9553 n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [aux_sym_9553] using Nat.one_le_iff_ne_zero.2 (aux_lt_lem_935 n).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [aux_sym_9553] using Nat.one_le_iff_ne_zero.2 (aux_lt_lem_935 m).ne'
  classical
  rw [aux_sym_9553, Nat.primeFactors_mul hm hn, aux_sym_9553, aux_sym_9553, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma aux_le_lem_1095 (m : ℕ) (hm : 0 < m) : aux_sym_9553 m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma aux_le_lem_8357 (m n : ℕ) (h : m ∣ n) (hn : n ≠ 0) : aux_sym_9553 m ≤ aux_sym_9553 n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem aux_lem_12870 : auxDef_6523 :=
  ⟨aux_le_lem_9680, fun m _ hk => by rw [aux_sym_9553, Nat.primeFactors_pow m hk.ne', aux_sym_9553], aux_le_lem_1095,
    aux_le_lem_8357⟩

end AuxNs3019
