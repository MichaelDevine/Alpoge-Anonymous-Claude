module
public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

private lemma aux_le_lem_5629 (p e : ℕ) (A B : ℤ) : |aux_sym_10987 p e A B| ≤ 1 := by
  unfold aux_sym_10987
  split_ifs <;> simp

private lemma aux_lt_lem_944 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 0 < p) (e : ℕ) (A B : ℤ) :
    0 < aux_sym_1667 f p e A B := by
  unfold aux_sym_1667
  split_ifs <;> positivity

private lemma aux_le_lem_4692 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 1 ≤ p) (e : ℕ) (A B : ℤ) :
    aux_sym_1667 f p e A B ≤ (p : ℝ) ^ e := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold aux_sym_1667
  split_ifs
  · exact one_le_pow₀ hp'
  all_goals
    exact (div_le_self (by positivity) (one_le_pow₀ hp')).trans
      (pow_le_pow_right₀ hp' (Nat.sub_le _ _))

theorem aux_lem_5463 : auxDef_8906 := by
  intro f n A B
  refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
  · rw [aux_sym_9229, Finsupp.prod, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => aux_le_lem_5629 p _ A B
  · rw [prodDef_65, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_pos fun p hp =>
      aux_lt_lem_944 f (Nat.prime_of_mem_primeFactors hp).pos _ A B
  · rw [prodDef_65, Finsupp.prod, Nat.support_factorization]
    calc ∏ p ∈ n.primeFactors, aux_sym_1667 f p (n.factorization p) A B
        ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p :=
          Finset.prod_le_prod₀ (fun p hp => (aux_lt_lem_944 f
            (Nat.prime_of_mem_primeFactors hp).pos _ A B).le) fun p hp =>
            aux_le_lem_4692 f (Nat.prime_of_mem_primeFactors hp).one_lt.le _ A B
      _ = n := by
        have h := Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.mp hn)
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact_mod_cast h

end AuxNs3019.AuxNs531
