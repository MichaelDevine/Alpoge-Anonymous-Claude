module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

namespace Arithmetic2.Roth
open MvPolynomial

theorem polynomial_rings_eq_zero_of_prime_lem {S : Finset ℕ} {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → l ∣ m.natAbs → l ∈ S) : logSumDef_20 S m = 0 := by
  unfold logSumDef_20
  have hE : m.natAbs.primeFactors \ S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    exact h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
  rw [hE, Finset.sum_empty]

theorem log_lt_lem_46 : IsPolynomialRingsEqPred1340 := by
  intro adm C hC n d t hn hd κ hκ F hF S hS x y hxy hm core_arithmetic_eq_lem_7230
  by_cases hlt : Real.log (mvpolyPolyAbsDef_56 x y) < (C n d t : ℝ) * (1 + Real.log (PolynomialRingsNs2010 F))
  · exact Or.inl hlt
  · right
    have hB := hC n d t hn hd κ hκ F hF S hS x y hxy hm (not_lt.mp hlt)
    rw [polynomial_rings_eq_zero_of_prime_lem core_arithmetic_eq_lem_7230, zero_add] at hB
    exact hB

end Arithmetic2.Roth
