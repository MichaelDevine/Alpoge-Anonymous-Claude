module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

private lemma prime_card_ncard_exists_lem (h_step_hyp_56470 : IsPrimeNePred8) {a N X : ℕ}
    (ha : 2 ≤ a) (hX : a ^ N ≤ X) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard ≤
      ((Finset.range (X + 1)).filter
        (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun n => Classical.epsilon fun p : ℕ => p.Prime ∧
    p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n) ?_ ?_
  · rintro n ⟨hn, hnN, hex⟩
    obtain ⟨hp, hdvd, hsq, -⟩ := Classical.epsilon_spec hex
    have hpos : 0 < a ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
    have hle := (Nat.le_of_dvd hpos hdvd).trans
      ((Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by omega) hnN).trans hX))
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, hp, h_step_hyp_56470 a n _ ha hp hdvd hsq⟩
  · rintro m ⟨-, -, hm⟩ n ⟨-, -, hn⟩ h
    have hm' := (Classical.epsilon_spec hm).2.2.2
    have hn' := (Classical.epsilon_spec hn).2.2.2
    simp only at h
    rw [h] at hm'
    exact hm'.symm.trans hn'

theorem core_arithmetic_eq_lem_20620 : IsPolynomialRingsLePred100 := by
  intro h_step_hyp_56470 h_card_hyp_132 a ha
  obtain ⟨c, hc, N₀, hN₀⟩ := h_card_hyp_132 a ha
  have h_log_lt_hyp_6 : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  refine ⟨c / (2 * Real.log a), by positivity, a ^ (N₀ + 1), fun X hX => ?_⟩
  have hN : N₀ + 1 ≤ Nat.log a X := Nat.le_log_of_pow_le (by omega) hX
  have h_step_hyp_61424 : X ≠ 0 := (Nat.pos_of_ne_zero (by positivity)).trans_le hX |>.ne'
  have diff_on_diff_exists_lem_8 : Real.log X < (Nat.log a X + 1) * Real.log a := by
    rw [← Nat.cast_succ, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) (by exact_mod_cast Nat.lt_pow_succ_log_self (by omega) X)
  have hcard := prime_card_ncard_exists_lem h_step_hyp_56470 ha (Nat.pow_log_le_self a h_step_hyp_61424)
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ Nat.log a X := by exact_mod_cast (by omega : 1 ≤ Nat.log a X)
  calc c / (2 * Real.log a) * Real.log X
      ≤ c / (2 * Real.log a) * ((Nat.log a X + 1) * Real.log a) := by gcongr
    _ ≤ c * Nat.log a X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left matrix_linear_le_lem_796 (mul_pos hc h_log_lt_hyp_6).le]
    _ ≤ _ := (hN₀ _ (by omega)).trans (by exact_mod_cast hcard)

end Corollaries
