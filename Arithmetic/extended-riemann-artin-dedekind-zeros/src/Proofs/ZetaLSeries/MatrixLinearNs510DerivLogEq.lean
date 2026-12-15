module

public import Proofs.ZetaLSeries.AnalyticZeroFreeLseriesPrimeSum

@[expose] public section

namespace AnalyticZeroFree.MatrixLinearNs510

theorem has_deriv_log_eq_of_norm_lem {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖a n‖ ≤ C) {w : ℂ}
    (hw : 1 < w.re) :
    HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z))
      (-∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w)) w := by
  have hf : (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z)) = LSeries (lseriesPrimeSumDef a) := by
    funext z
    exact lseries_prime_eq_of_sum_lem a z
  have hg : ∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) =
      LSeries (lseriesPrimeSumDef fun n => a n * (Real.log n : ℂ)) w :=
    lseries_prime_eq_of_sum_lem (fun n => a n * (Real.log n : ℂ)) w
  have hl : LSeries.logMul (lseriesPrimeSumDef a) = lseriesPrimeSumDef fun n => a n * (Real.log n : ℂ) := by
    funext n
    simp only [LSeries.logMul, lseriesPrimeSumDef]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hab : LSeries.abscissaOfAbsConv (lseriesPrimeSumDef a) < w.re :=
    (zeta_lseries_le_of_prime_norm_lem hC).trans_lt (by exact_mod_cast hw)
  rw [hf, hg, ← hl]
  exact LSeries_hasDerivAt hab

end AnalyticZeroFree.MatrixLinearNs510
