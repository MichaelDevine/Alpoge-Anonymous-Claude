module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_le_lem_4814 (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma coprime_abs_le_lem_2 (m n : ℕ) : naturalRadical (m * n) ≤ naturalRadical m * naturalRadical n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [naturalRadical] using Nat.one_le_iff_ne_zero.2 (core_arithmetic_le_lem_4814 n).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [naturalRadical] using Nat.one_le_iff_ne_zero.2 (core_arithmetic_le_lem_4814 m).ne'
  classical
  rw [naturalRadical, Nat.primeFactors_mul hm hn, naturalRadical, naturalRadical, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma abelian_heights_le_lem_140 (m : ℕ) (hm : 0 < m) : naturalRadical m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma core_arithmetic_ne_zero_lem_614 (m n : ℕ) (h : m ∣ n) (hn : n ≠ 0) : naturalRadical m ≤ naturalRadical n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem core_arithmetic_eq_lem_9956 : IsPolynomialRingsNeZeroPred26 :=
  ⟨coprime_abs_le_lem_2, fun m _ hk => by rw [naturalRadical, Nat.primeFactors_pow m hk.ne', naturalRadical], abelian_heights_le_lem_140,
    core_arithmetic_ne_zero_lem_614⟩

end Corollaries
