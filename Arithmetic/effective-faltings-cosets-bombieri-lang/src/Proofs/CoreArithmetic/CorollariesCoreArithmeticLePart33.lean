module
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart7

@[expose] public section

namespace Corollaries

theorem core_arithmetic_le_lem_1538 : ∃ K : ℕ, ∀ n d k y l : ℕ, IsCoprimeLePred12 n d k y l → 3 ≤ l →
    coreArithmeticDef_436 n d k * coreArithmeticDef_436 n d k < k ^ 3 → k < K := by
  refine ⟨64, fun n d k y l h hl hH => ?_⟩
  by_contra hk
  push Not at hk
  obtain ⟨hn, core_arithmetic_exists_lem_828, -, -, hy⟩ := h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hpk : p ≤ k := by omega
  have hkp : k < 2 * p := by omega
  set H := coreArithmeticDef_436 n d k with h_step_hyp_47006
  have core_arithmetic_prop_of_abs_lem_6 : d < p := by
    by_contra hd
    push Not at hd
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h_log_height_le_hyp_20 : m * p ≤ H := by
      simp only [h_step_hyp_47006, coreArithmeticDef_436, Nat.add_sub_cancel]
      exact (Nat.mul_le_mul_left m hd).trans (Nat.le_add_left _ _)
    have h1 : m * (m + 2) ≤ 2 * (m * p) := by
      rw [← mul_assoc, mul_comm 2 m, mul_assoc]
      exact Nat.mul_le_mul_left m (by omega)
    have h2 : (m * (m + 2)) * (m * (m + 2)) < 4 * (m + 1) ^ 3 := by
      have := Nat.mul_le_mul h1 h1
      have := Nat.mul_le_mul h_log_height_le_hyp_20 h_log_height_le_hyp_20
      nlinarith
    have hm : 63 ≤ m := by omega
    nlinarith [Nat.mul_le_mul hm hm]
  have hpd : p.Coprime d := Nat.coprime_of_lt_prime core_arithmetic_exists_lem_828.ne' core_arithmetic_prop_of_abs_lem_6 hp
  have hHp : H < p ^ 2 := by
    have h4 : H * H < p ^ 2 * p ^ 2 := by
      have h_le_hyp_14932 : 16 * k ^ 3 ≤ k ^ 4 := by
        rw [pow_succ k 3, mul_comm (k ^ 3) k]
        exact Nat.mul_le_mul_right _ (by omega)
      have : k ^ 4 ≤ (2 * p) ^ 4 := Nat.pow_le_pow_left hkp.le 4
      nlinarith
    exact Nat.mul_self_lt_mul_self_iff.mp h4
  have h_card_hyp_132 := card_dvd_of_prime_lem (d := d) k hn hp hHp
  have hlo := card_le_of_coprime_lem_4 (d := d) n k hp.pos hpd
  have hhi := card_le_of_coprime_lem_12 (d := d) n k hp.pos hpd
  have h_step_hyp_11916 : k / p = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hy, Nat.factorization_pow] at h_card_hyp_132
  simp only [Finsupp.smul_apply, smul_eq_mul] at h_card_hyp_132
  rw [h_step_hyp_11916] at hlo hhi
  rcases Nat.eq_zero_or_pos (y.factorization p) with h0 | h0
  · rw [h0, mul_zero] at h_card_hyp_132
    omega
  · have : 3 ≤ l * y.factorization p := le_trans hl (Nat.le_mul_of_pos_right l h0)
    omega

end Corollaries
