module
public import Proofs.Polynomial.PolyPrimeFinset8

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

namespace AuxNs546

theorem prod_eq_of_finset_lem_24 (S : Finset ℕ) (k : ℕ) :
    finsetProdDef_24 S k = ∏ p ∈ k.primeFactors with p ∈ S, p ^ k.factorization p := by
  unfold finsetProdDef_24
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

end AuxNs546

open AuxNs546 in
theorem aux_lem_21217 : AuxNs546 := by
  intro S k hk
  set P := fun p : ℕ => p ∈ S
  have h_step_3470 : aux_sym_9553 k = (∏ p ∈ k.primeFactors with P p, p) *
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
  have aux_sym_5406 : ∏ p ∈ k.primeFactors with ¬ P p, p ≤
      ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).1
    apply Nat.le_self_pow
    rw [← Nat.support_factorization] at hp'
    exact Finsupp.mem_support_iff.1 hp'
  rw [prod_eq_of_finset_lem_24, h_step_3470]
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

end aux_sym_5167.AuxNs3164
