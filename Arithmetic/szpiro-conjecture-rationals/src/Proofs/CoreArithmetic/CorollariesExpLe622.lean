module

public import Proofs.AbelianHeights.CorollariesAbelianHeights750
import Proofs.ComplexAnalytic.CorollariesNormNeZeroPart2

@[expose] public section

namespace Corollaries

private lemma exp_le_lem_622 (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma core_arithmetic_le_lem_5670 (A n : ℕ) : 0 < abelianHeightsDef_860 A n ∧
    abelianHeightsDef_860 A n ≤ 1 / 2 ∧
    6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) * abelianHeightsDef_860 A n = 1 := by
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < 6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  refine ⟨by rw [abelianHeightsDef_860]; positivity, ?_, by rw [abelianHeightsDef_860]; field_simp⟩
  rw [abelianHeightsDef_860, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [mul_nonneg h_ne_zero_hyp_1368 core_arithmetic_le_lem_1142]

private lemma core_arithmetic_le_lem_5524 (A n : ℕ) :
    (1 - abelianHeightsDef_860 A n / (4 - abelianHeightsDef_860 A n)) /
      (1 - (1 - abelianHeightsDef_860 A n / (4 - abelianHeightsDef_860 A n))) ≤
      24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by
  obtain ⟨hη, h_le_hyp_6070, h_step_hyp_27326⟩ := core_arithmetic_le_lem_5670 A n
  generalize abelianHeightsDef_860 A n = η at hη h_le_hyp_6070 h_step_hyp_27326 ⊢
  have h_lt_hyp_1656 : 4 - η ≠ 0 := by linarith
  have h_eq_hyp_3694 : (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) * η = 4 - 2 * η := by
    rw [sub_sub_cancel]
    field_simp
    ring
  generalize (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) = k at h_eq_hyp_3694 ⊢
  nlinarith

private lemma exp_le_lem_256 (A n : ℕ) :
    (1 / ((n : ℝ) + 1) / 2 * abelianHeightsDef_860 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ ≤
      192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_exp_le_hyp_146 : Real.exp 25 ≤ 3 ^ 25 := by
    have := exp_le_lem_622 25
    rwa [Nat.cast_ofNat] at this
  have h_le_hyp_7904 : Real.exp 25 * Real.exp 25 ≤ 3 ^ 50 := by
    calc Real.exp 25 * Real.exp 25 ≤ (3 : ℝ) ^ 25 * 3 ^ 25 :=
          mul_le_mul h_exp_le_hyp_146 h_exp_le_hyp_146 (Real.exp_pos _).le (by positivity)
      _ = 3 ^ 50 := by norm_num
  have heq : (1 / ((n : ℝ) + 1) / 2 * abelianHeightsDef_860 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ =
      192 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [abelianHeightsDef_860]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h_le_hyp_7904 (by norm_num)) (by positivity)) (by positivity)

private lemma exp_le_lem_294 (A n : ℕ) :
    Real.exp (3 * ((A : ℝ) + 1 + 1 + ((A : ℝ) + 1) ^ 2) + 6 + 3 ^ 25 *
      (192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) ^
        (24 * ((A : ℝ) + 1) * ((n : ℝ) + 1))) ≤ abelianHeightsDef_56 A n := by
  have hK : 24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) = ((24 * (A + 1) * (n + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hK, Real.rpow_natCast, abelianHeightsDef_56, Nat.cast_pow, Nat.cast_ofNat]
  convert exp_le_lem_622 (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
      3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1))) using 2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem core_arithmetic_le_lem_4368 : IsAbelianHeightsEqPred238 := by
  intro A n G m hm hG hz h4 hA s hs
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨hη, h_le_hyp_6070, h_step_hyp_27326⟩ := core_arithmetic_le_lem_5670 A n
  have h_le_hyp_2620 : 6 * ((A : ℝ) + 1) * abelianHeightsDef_860 A n ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_step_hyp_9322 : (1 : ℝ) ≤ 192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith))) (one_le_pow₀ hn)
  have hbound := complex_analytic_prop_of_diff_exp_lem (by linarith) hm hη h_le_hyp_6070 (by positivity)
    (by rw [div_le_one (by linarith)]; exact hn) h_le_hyp_2620 h_step_hyp_9322 (exp_le_lem_256 A n)
    (core_arithmetic_le_lem_5524 A n) hG hz h4 (fun s h0 h12 => (hA s h0 h12).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.im]))) hs
  rw [show 1 / ((n : ℝ) + 1) * m = m / ((n : ℝ) + 1) by ring] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (exp_le_lem_294 A n) (Real.exp_pos _).le)

end Corollaries
