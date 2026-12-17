module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 Real

theorem log_le_of_prime_lem {N d : ℕ} (hN : N ≠ 0)
    (h : ∀ l : ℕ, l.Prime → padicValNat l N ≤ d * (1 + padicValNat l d.factorial)) :
    log N ≤ d * log (aux_sym_9553 N) + (d : ℝ) ^ 2 * log d := by
  have h_step_3470 : aux_sym_9553 N ≠ 0 := by
    unfold aux_sym_9553
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac : d.factorial ≠ 0 := d.factorial_ne_zero
  have hM : aux_sym_9553 N ^ d * d.factorial ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_3470) (pow_ne_zero _ hfac)
  have hdvd : N ∣ aux_sym_9553 N ^ d * d.factorial ^ d := by
    rw [← Nat.factorization_prime_le_iff_dvd hN hM]
    intro l hl
    by_cases h_step_8977 : l ∣ N
    · have h_step_24936 : l ∣ aux_sym_9553 N :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hl, h_step_8977, hN⟩)
      have h1 : 1 ≤ (aux_sym_9553 N).factorization l :=
        (hl.dvd_iff_one_le_factorization h_step_3470).mp h_step_24936
      rw [Nat.factorization_mul (pow_ne_zero _ h_step_3470) (pow_ne_zero _ hfac), Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Nat.factorization_def N hl, Nat.factorization_def d.factorial hl]
      calc padicValNat l N ≤ d * (1 + padicValNat l d.factorial) := h l hl
        _ ≤ d * (aux_sym_9553 N).factorization l + d * padicValNat l d.factorial := by nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd h_step_8977]
      exact Nat.zero_le _
  have hle : N ≤ aux_sym_9553 N ^ d * d.factorial ^ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h_step_12273 : (0 : ℝ) < aux_sym_9553 N := by exact_mod_cast Nat.pos_of_ne_zero h_step_3470
  have h_step_34814 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h_step_29771 : log (d.factorial : ℝ) ≤ d * log d := by
    rw [← Real.log_pow]
    apply Real.log_le_log h_step_34814
    exact_mod_cast Nat.factorial_le_pow d
  calc log N ≤ log ((aux_sym_9553 N : ℝ) ^ d * (d.factorial : ℝ) ^ d) := by
        apply Real.log_le_log h_step_7190
        exact_mod_cast hle
    _ = d * log (aux_sym_9553 N) + d * log d.factorial := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ d * log (aux_sym_9553 N) + d * (d * log d) := by gcongr
    _ = d * log (aux_sym_9553 N) + (d : ℝ) ^ 2 * log d := by ring

end AuxNs3019.AuxNs273
