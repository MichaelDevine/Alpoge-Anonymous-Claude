module
public import Proofs.LinearRecurrence.CorollariesCoprimeLePred20

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_le_lem_2870 {N P : ℕ} (hP : ∀ p ∈ N.primeFactors, p ≤ P) :
    naturalRadical N ≤ 4 ^ P := by
  refine le_trans ?_ (primorial_le_four_pow P)
  refine Nat.le_of_dvd (primorial_pos P) ?_
  unfold naturalRadical primorial
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  exact Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hP p hp)), Nat.prime_of_mem_primeFactors hp⟩

private theorem log_le_lem_424 (N : ℕ) : 1 ≤ naturalRadical N :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem log_le_lem_1546 {C : ℕ} (hC : 1 ≤ C) :
    Real.log C ≤ (Nat.log 2 C + 1 : ℕ) := by
  have hlt : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
  have h_lt_hyp_366 : (0 : ℝ) < C := by exact_mod_cast hC
  have hle : (C : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 C + 1) := by exact_mod_cast hlt.le
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_log_le_hyp_838 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  calc Real.log C ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 C + 1)) := Real.log_le_log h_lt_hyp_366 hle
    _ = (Nat.log 2 C + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (Nat.log 2 C + 1 : ℕ) * 1 :=
        mul_le_mul_of_nonneg_left h_log_eq_hyp_6 (by positivity)
    _ = (Nat.log 2 C + 1 : ℕ) := mul_one _

private theorem log_le_lem_1300 : Real.log 4 ≤ 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  rw [h4]
  linarith

theorem core_arithmetic_eq_lem_2138 : IsLinearRecurrenceEqPred234 := by
  intro κ C hR g hg k N hN hcop h_step_hyp_27402
  set κ' := max (κ g k) 1
  set C' := max (C g k) 1
  have hκ' : 1 ≤ κ' := le_max_right _ _
  have hC' : 1 ≤ C' := le_max_right _ _
  have coeff_ne_zero_of_val_lem : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  set P := N.primeFactors.max' coeff_ne_zero_of_val_lem
  have h_mem_hyp_1020 : P ∈ N.primeFactors := Finset.max'_mem _ _
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors h_mem_hyp_1020
  refine ⟨P, hPp, Nat.dvd_of_mem_primeFactors h_mem_hyp_1020, ?_⟩
  have h_integral_hyp_2 : (naturalRadical N : ℝ) ≤ (4 : ℝ) ^ P := by
    exact_mod_cast core_arithmetic_le_lem_2870 fun p hp => Finset.le_max' _ p hp
  have h_discr_le_hyp_2 : (1 : ℝ) ≤ naturalRadical N := by exact_mod_cast log_le_lem_424 N
  have hbound : (N : ℝ) ≤ C' * (4 : ℝ) ^ (P * κ') := by
    calc (N : ℝ) ≤ C g k * (naturalRadical N : ℝ) ^ (κ g k) := hR g hg k N (by omega) hcop h_step_hyp_27402
      _ ≤ C' * (naturalRadical N : ℝ) ^ (κ g k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
      _ ≤ C' * (naturalRadical N : ℝ) ^ κ' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_discr_le_hyp_2 (le_max_left _ _))
            (by positivity)
      _ ≤ C' * ((4 : ℝ) ^ P) ^ κ' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_integral_hyp_2 _) (by positivity)
      _ = C' * (4 : ℝ) ^ (P * κ') := by rw [pow_mul]
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h_lt_hyp_996 : (0 : ℝ) < C' := by exact_mod_cast hC'
  have h_log_le_hyp_632 : Real.log N ≤ Real.log C' + (P * κ' : ℕ) * Real.log 4 := by
    have := Real.log_le_log h_le_hyp_1950 hbound
    rwa [Real.log_mul h_lt_hyp_996.ne' (by positivity), Real.log_pow] at this
  have h_log_hyp_572 := log_le_lem_1546 hC'
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hPp.one_lt.le
  have h4 : (P * κ' : ℕ) * Real.log 4 ≤ (P * κ' : ℕ) * 2 :=
    mul_le_mul_of_nonneg_left log_le_lem_1300 (by positivity)
  have hLP : ((Nat.log 2 C' + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 C' + 1 : ℕ) : ℝ) * P := by
    nlinarith
  change Real.log N ≤ ((Nat.log 2 C' + 1 + 2 * κ' : ℕ) : ℝ) * P
  push_cast at h_log_le_hyp_632 h_log_hyp_572 h4 hLP ⊢
  nlinarith

end Corollaries
