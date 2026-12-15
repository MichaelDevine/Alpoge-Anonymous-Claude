module
public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

private lemma abs_le_lem_1274 (p e : ℕ) (A B : ℤ) : |wittSubspaceDef_1056 p e A B| ≤ 1 := by
  unfold wittSubspaceDef_1056
  split_ifs <;> simp

private lemma core_arithmetic_lt_lem_638 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 0 < p) (e : ℕ) (A B : ℤ) :
    0 < IsWittSubspaceLtPred12 f p e A B := by
  unfold IsWittSubspaceLtPred12
  split_ifs <;> positivity

private lemma core_arithmetic_le_lem_3068 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 1 ≤ p) (e : ℕ) (A B : ℤ) :
    IsWittSubspaceLtPred12 f p e A B ≤ (p : ℝ) ^ e := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold IsWittSubspaceLtPred12
  split_ifs
  · exact one_le_pow₀ hp'
  all_goals
    exact (div_le_self (by positivity) (one_le_pow₀ hp')).trans
      (pow_le_pow_right₀ hp' (Nat.sub_le _ _))

theorem supp_prod_mem_lem_4 : IsAbsLePred124 := by
  intro f n A B
  refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
  · rw [wittSubspaceDef_884, Finsupp.prod, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => abs_le_lem_1274 p _ A B
  · rw [wittSubspaceDef_886, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_pos fun p hp =>
      core_arithmetic_lt_lem_638 f (Nat.prime_of_mem_primeFactors hp).pos _ A B
  · rw [wittSubspaceDef_886, Finsupp.prod, Nat.support_factorization]
    calc ∏ p ∈ n.primeFactors, IsWittSubspaceLtPred12 f p (n.factorization p) A B
        ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p :=
          Finset.prod_le_prod₀ (fun p hp => (core_arithmetic_lt_lem_638 f
            (Nat.prime_of_mem_primeFactors hp).pos _ A B).le) fun p hp =>
            core_arithmetic_le_lem_3068 f (Nat.prime_of_mem_primeFactors hp).one_lt.le _ A B
      _ = n := by
        have h := Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.mp hn)
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact_mod_cast h

end Corollaries.ConductorCount
