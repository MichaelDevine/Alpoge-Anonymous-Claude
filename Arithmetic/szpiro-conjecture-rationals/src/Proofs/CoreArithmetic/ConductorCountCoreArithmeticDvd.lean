module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

private theorem core_arithmetic_dvd_lem_42 (n p : ℕ) :
    (p : ℤ) ^ (6 * n.factorization p) ∣ (n : ℤ) ^ 6 := by
  have h := pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 6
  rw [← pow_mul, mul_comm] at h
  exact_mod_cast h

theorem supp_ne_zero_lem_10 : IsCoreArithmeticEqPred2038 := by
  intro hloc f hf n A B A' B' hA hB
  have hfac : ∀ p ∈ n.factorization.support,
      wittSubspaceDef_1056 p (n.factorization p) A B = wittSubspaceDef_1056 p (n.factorization p) A' B' ∧
        (wittSubspaceDef_1056 p (n.factorization p) A B ≠ 0 →
          IsWittSubspaceLtPred12 f p (n.factorization p) A B = IsWittSubspaceLtPred12 f p (n.factorization p) A' B') :=
    fun p hp ↦ hloc f hf p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _
      A B A' B' (hA.of_dvd (core_arithmetic_dvd_lem_42 n p))
      (hB.of_dvd (core_arithmetic_dvd_lem_42 n p))
  refine ⟨Finsupp.prod_congr fun p hp ↦ (hfac p hp).1, fun hs ↦ ?_⟩
  unfold wittSubspaceDef_884 Finsupp.prod at hs
  exact Finsupp.prod_congr fun p hp ↦ (hfac p hp).2 (Finset.prod_ne_zero_iff.mp hs p hp)

end Corollaries.ConductorCount
