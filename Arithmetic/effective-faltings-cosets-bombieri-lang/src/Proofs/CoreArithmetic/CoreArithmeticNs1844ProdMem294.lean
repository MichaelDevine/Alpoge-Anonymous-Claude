module
public import Proofs.LinearRecurrence.CoreArithmeticNs1844SeparableNatDeg

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

namespace CoreArithmeticNs296

theorem prod_mem_lem_294 (S : Finset ℕ) (k : ℕ) :
    primeProdDef_10 S k = ∏ p ∈ k.primeFactors with p ∈ S, p ^ k.factorization p := by
  unfold primeProdDef_10
  symm
  apply Finset.prod_subset
  · intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.2, hp.1.1⟩
  · intro p hp hnot
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp hnot
    have hk : k.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
      exact fun h => hnot ⟨h, hp.1⟩
    simp [hk]

end CoreArithmeticNs296

open CoreArithmeticNs296 in
theorem core_arithmetic_eq_lem_16376 : CoreArithmeticNs296 := by
  intro S k hk
  set P := fun p : ℕ => p ∈ S
  have h_integral_hyp_2 : naturalRadical k = (∏ p ∈ k.primeFactors with P p, p) *
      ∏ p ∈ k.primeFactors with ¬ P p, p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hk' : k = (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
      ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self hk.ne').symm
  have hsub : ∏ p ∈ k.primeFactors with P p, p ≤ ∏ p ∈ S with p.Prime, p := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
    · apply Finset.prod_dvd_prod_of_subset
      intro p hp
      simp only [P, Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.2, hp.1.1⟩
  have deriv_coeff_nat_deg_le_lem_6 : ∏ p ∈ k.primeFactors with ¬ P p, p ≤
      ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).1
    apply Nat.le_self_pow
    rw [← Nat.support_factorization] at hp'
    exact Finsupp.mem_support_iff.1 hp'
  rw [prod_mem_lem_294, h_integral_hyp_2]
  conv_rhs => rw [hk']
  calc (∏ p ∈ k.primeFactors with P p, p) * (∏ p ∈ k.primeFactors with ¬ P p, p) *
        ∏ p ∈ k.primeFactors with p ∈ S, p ^ k.factorization p
      = (∏ p ∈ k.primeFactors with P p, p) *
        (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
        ∏ p ∈ k.primeFactors with ¬ P p, p := by ring
    _ ≤ (∏ p ∈ S with p.Prime, p) *
        (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
        ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by gcongr
    _ = _ := by ring

end Arithmetic2.CoreArithmeticNs1844
