module

public import Proofs.Calculus.PrimeComplexDeriv2

@[expose] public section

namespace aux_sym_9833.AuxNs1361

theorem complex_deriv_of_prime_lem {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖a n‖ ≤ C) {w : ℂ}
    (hw : 1 < w.re) :
    HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z))
      (-∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w)) w := by
  have hf : (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z)) = LSeries (primeComplexDef_8 a) := by
    funext z
    exact complex_sum_eq_lem_3 a z
  have hg : ∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) =
      LSeries (primeComplexDef_8 fun n => a n * (Real.log n : ℂ)) w :=
    complex_sum_eq_lem_3 (fun n => a n * (Real.log n : ℂ)) w
  have hl : LSeries.logMul (primeComplexDef_8 a) = primeComplexDef_8 fun n => a n * (Real.log n : ℂ) := by
    funext n
    simp only [LSeries.logMul, primeComplexDef_8]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hab : LSeries.abscissaOfAbsConv (primeComplexDef_8 a) < w.re :=
    (le_of_prime_complex_lem hC).trans_lt (by exact_mod_cast hw)
  rw [hf, hg, ← hl]
  exact LSeries_hasDerivAt hab

end aux_sym_9833.AuxNs1361
