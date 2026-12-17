module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

private theorem aux_lem_10890 (n p : ℕ) :
    (p : ℤ) ^ (6 * n.factorization p) ∣ (n : ℤ) ^ 6 := by
  have h := pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 6
  rw [← pow_mul, mul_comm] at h
  exact_mod_cast h

theorem aux_lem_22397 : auxDef_9700 := by
  intro hloc f hf n A B A' B' hA hB
  have hfac : ∀ p ∈ n.factorization.support,
      aux_sym_10987 p (n.factorization p) A B = aux_sym_10987 p (n.factorization p) A' B' ∧
        (aux_sym_10987 p (n.factorization p) A B ≠ 0 →
          aux_sym_1667 f p (n.factorization p) A B = aux_sym_1667 f p (n.factorization p) A' B') :=
    fun p hp ↦ hloc f hf p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _
      A B A' B' (hA.of_dvd (aux_lem_10890 n p))
      (hB.of_dvd (aux_lem_10890 n p))
  refine ⟨Finsupp.prod_congr fun p hp ↦ (hfac p hp).1, fun hs ↦ ?_⟩
  unfold aux_sym_9229 Finsupp.prod at hs
  exact Finsupp.prod_congr fun p hp ↦ (hfac p hp).2 (Finset.prod_ne_zero_iff.mp hs p hp)

end AuxNs3019.AuxNs531
