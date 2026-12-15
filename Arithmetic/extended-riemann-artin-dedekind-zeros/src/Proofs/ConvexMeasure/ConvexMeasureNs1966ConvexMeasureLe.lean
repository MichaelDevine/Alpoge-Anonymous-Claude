module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs234.ConvexMeasureNs1966

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_250 (K : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ) (C : ℕ), ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    sc.T ≤ ϖ ∧ (K : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
  refine ⟨729 * K + 2, fun c hc sc g hE ε Θ r κ m N ϖ i₀ kl val_fld_1420 C h_step_hyp_45532 => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := h_step_hyp_45532.core_arithmetic_le_lem_686
  have h_step_hyp_60864 : (2 : ℝ) ^ c ≤ sc.T := le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) c) h_step_hyp_45532.prop_fld_538
  have norm_le_lem_26 : 2 ≤ c := by omega
  have val_fld_1524 : (4 : ℝ) ≤ sc.T := by
    have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) norm_le_lem_26
    norm_num at h
    linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  constructor
  · obtain ⟨-, -, -, hβ, -⟩ := hE.exp_eventually_lem_18
    have val_fld_6406 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) norm_le_lem_26
    have hsq : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
    have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
    have hb := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 g.val_fld_5168.le
    rw [h_step_hyp_45532.val_fld_4342]
    linarith
  · unfold ConvexMeasureNs1482.tendstoDef
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ ((2 : ℝ) / 729) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_add val_fld_2864]
      norm_num
    rw [hsplit]
    have h1 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) ≤ sc.T ^ ((2 : ℝ) / 729) :=
      Real.rpow_le_rpow (by positivity) h_step_hyp_60864 (by norm_num)
    have h2 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) = (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : ((729 * K + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
      push_cast at h
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    have h4 : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg val_fld_2864.le _)

end ArtinDedekindLSeries.Filter.ConvexMeasureNs234.ConvexMeasureNs1966
