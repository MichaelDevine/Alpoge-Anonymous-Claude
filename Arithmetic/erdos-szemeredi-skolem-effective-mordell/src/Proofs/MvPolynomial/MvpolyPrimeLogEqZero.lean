module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

namespace aux_sym_5167.AuxNs191
open MvPolynomial

theorem eq_zero_of_prime_finset_lem {S : Finset ℕ} {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → l ∣ m.natAbs → l ∈ S) : logFinsetSumDef_22 S m = 0 := by
  unfold logFinsetSumDef_22
  have hE : m.natAbs.primeFactors \ S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    exact h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
  rw [hE, Finset.sum_empty]

theorem aux_lem_26443 : auxDef_11400 := by
  intro adm C hC n d t hn hd κ hκ F hF S hS x y hxy hm aux_sym_3246
  by_cases hlt : Real.log (auxDef_10087 x y) < (C n d t : ℝ) * (1 + Real.log (aux_sym_9593 F))
  · exact Or.inl hlt
  · right
    have hB := hC n d t hn hd κ hκ F hF S hS x y hxy hm (not_lt.mp hlt)
    rw [eq_zero_of_prime_finset_lem aux_sym_3246, zero_add] at hB
    exact hB

end aux_sym_5167.AuxNs191
