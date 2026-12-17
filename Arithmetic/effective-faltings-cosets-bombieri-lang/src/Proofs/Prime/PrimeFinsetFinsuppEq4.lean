module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

namespace AuxNs6122

theorem prod_eq_of_finset_lem_18 {q : ℕ} (hq : Squarefree q) {s : Finset ℕ} (hs : q.primeFactors ⊆ s) :
    q = ∏ p ∈ s with p ∈ q.primeFactors, p := by
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]
  exact (Nat.prod_primeFactors_of_squarefree hq).symm

end AuxNs6122

open AuxNs6122 in
theorem aux_lem_21339 : AuxNs6122 := by
  intro M q hM hq hdvd
  have h_step_44009 : q ∣ M := (Dvd.intro_left _ (sq q).symm).trans hdvd
  have hq' := prod_eq_of_finset_lem_18 hq (Nat.primeFactors_mono h_step_44009 hM.ne')
  have h_step_3470 : aux_sym_9553 M = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hM' : M = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ M.factorization p) *
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ^ M.factorization p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self hM.ne').symm
  have aux_sym_7472 : ∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ 2 ≤
      ∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ M.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hpq : p ∈ q.primeFactors := (Finset.mem_filter.1 hp).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
    apply Nat.pow_le_pow_right hp.pos
    rw [← hp.pow_dvd_iff_le_factorization hM.ne']
    exact (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hpq) 2).trans hdvd
  have hout : ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ≤
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ^ M.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).1
    apply Nat.le_self_pow
    rw [← Nat.support_factorization] at hp'
    exact Finsupp.mem_support_iff.1 hp'
  calc q * aux_sym_9553 M
      = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
        ((∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
          ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p) := by
        rw [h_step_3470]
        exact congrArg (· * _) hq'
    _ = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ 2) *
        ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
        simp only [sq]
    _ ≤ _ := Nat.mul_le_mul aux_sym_7472 hout
    _ = M := hM'.symm

end aux_sym_5167.AuxNs3164
