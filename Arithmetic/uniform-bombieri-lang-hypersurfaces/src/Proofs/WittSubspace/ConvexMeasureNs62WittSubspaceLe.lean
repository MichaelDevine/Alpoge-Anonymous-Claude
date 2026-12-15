module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement Real

theorem witt_subspace_le_of_padic_val_prime_lem {N d : ℕ} (hN : N ≠ 0)
    (h : ∀ l : ℕ, l.Prime → padicValNat l N ≤ d * (1 + padicValNat l d.factorial)) :
    log N ≤ d * log (naturalRadical N) + (d : ℝ) ^ 2 * log d := by
  have h_integral_hyp_2 : naturalRadical N ≠ 0 := by
    unfold naturalRadical
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac : d.factorial ≠ 0 := d.factorial_ne_zero
  have hM : naturalRadical N ^ d * d.factorial ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ h_integral_hyp_2) (pow_ne_zero _ hfac)
  have hdvd : N ∣ naturalRadical N ^ d * d.factorial ^ d := by
    rw [← Nat.factorization_prime_le_iff_dvd hN hM]
    intro l hl
    by_cases h_log_ne_zero_hyp : l ∣ N
    · have h_dvd_hyp_120 : l ∣ naturalRadical N :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hl, h_log_ne_zero_hyp, hN⟩)
      have h1 : 1 ≤ (naturalRadical N).factorization l :=
        (hl.dvd_iff_one_le_factorization h_integral_hyp_2).mp h_dvd_hyp_120
      rw [Nat.factorization_mul (pow_ne_zero _ h_integral_hyp_2) (pow_ne_zero _ hfac), Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Nat.factorization_def N hl, Nat.factorization_def d.factorial hl]
      calc padicValNat l N ≤ d * (1 + padicValNat l d.factorial) := h l hl
        _ ≤ d * (naturalRadical N).factorization l + d * padicValNat l d.factorial := by nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd h_log_ne_zero_hyp]
      exact Nat.zero_le _
  have hle : N ≤ naturalRadical N ^ d * d.factorial ^ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h_prod_lt_hyp_4 : (0 : ℝ) < naturalRadical N := by exact_mod_cast Nat.pos_of_ne_zero h_integral_hyp_2
  have h_finrank_le_hyp_114 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h_step_hyp_33800 : log (d.factorial : ℝ) ≤ d * log d := by
    rw [← Real.log_pow]
    apply Real.log_le_log h_finrank_le_hyp_114
    exact_mod_cast Nat.factorial_le_pow d
  calc log N ≤ log ((naturalRadical N : ℝ) ^ d * (d.factorial : ℝ) ^ d) := by
        apply Real.log_le_log h_le_hyp_1950
        exact_mod_cast hle
    _ = d * log (naturalRadical N) + d * log d.factorial := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ d * log (naturalRadical N) + d * (d * log d) := by gcongr
    _ = d * log (naturalRadical N) + (d : ℝ) ^ 2 * log d := by ring

end Corollaries.ConvexMeasureNs62
