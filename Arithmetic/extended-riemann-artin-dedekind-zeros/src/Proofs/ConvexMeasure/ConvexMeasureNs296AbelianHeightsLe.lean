module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs296

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem abelian_heights_le_lem_14 (sc : CoreArithmeticNs3364) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    2 * ConvexMeasureNs1482.tendstoDef sc 2 + Real.sqrt (2 * (2 * sc.T ^ (1 / 18 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 +
      sc.T ^ (1 / 900 : ℝ) / (2 * sc.T ^ (1 / 18 : ℝ)) +
      2 * ConvexMeasureNs1482.tendstoDef sc 2 * (1 + sc.T ^ (1 / 18 : ℝ)) * Real.sqrt (sc.T ^ (1 / 900 : ℝ))) +
      2 * (2 * ConvexMeasureNs1482.tendstoDef sc 2) * Real.sqrt (sc.T ^ (1 / 900 : ℝ))) ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
  have ht : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have matrix_linear_exists_lem_1318 : 0 < sc.T := lt_of_lt_of_le (by positivity) ht
  have core_arithmetic_eq_lem_1284 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) ht
  obtain ⟨s, hs⟩ : ∃ s, s = sc.T ^ (1 / 1800 : ℝ) := ⟨_, rfl⟩
  have hsk : ∀ k : ℕ, s ^ k = sc.T ^ ((k : ℝ) / 1800) := fun k => by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul matrix_linear_exists_lem_1318.le]; congr 1; ring
  have h_lt_hyp_524 : 100 ≤ s := by
    have h1 : (100 : ℝ) ^ 1800 ≤ sc.T := by
      refine le_trans ?_ ht
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : ((100 : ℝ) ^ 1800) ^ (1 / 1800 : ℝ) = 100 := by
      rw [show (1 / 1800 : ℝ) = ((1800 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [hs, ← h3]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hΛ : sc.T ^ (1 / 18 : ℝ) = s ^ 100 := by rw [hsk]; norm_num
  have hH : sc.T ^ (1 / 900 : ℝ) = s ^ 2 := by rw [hsk]; norm_num
  have h1 : ConvexMeasureNs1482.tendstoDef sc 1 = (s ^ 600)⁻¹ := by rw [hsk, ConvexMeasureNs1482.tendstoDef, ← Real.rpow_neg matrix_linear_exists_lem_1318.le]; norm_num
  have h2 : ConvexMeasureNs1482.tendstoDef sc 2 = (s ^ 200)⁻¹ := by rw [hsk, ConvexMeasureNs1482.tendstoDef, ← Real.rpow_neg matrix_linear_exists_lem_1318.le]; norm_num
  have h4 : (s ^ 25)⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    rw [hsk, ConvexMeasureNs1482.tendstoDef, ← Real.rpow_neg matrix_linear_exists_lem_1318.le]
    exact Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_1284 (by norm_num)
  rw [hΛ, hH, h1, h2, Real.sqrt_sq hs0.le]
  refine le_trans ?_ h4
  obtain ⟨w, hw⟩ : ∃ w, w = s⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 hs0
  have hw1 : w ≤ 1 / 100 := by rw [hw, one_div]; exact inv_anti₀ (by norm_num) h_lt_hyp_524
  have hI : 2 * (2 * s ^ 100 * (s ^ 600)⁻¹ + s ^ 2 / (2 * s ^ 100) + 2 * (s ^ 200)⁻¹ * (1 + s ^ 100) * s) +
      2 * (2 * (s ^ 200)⁻¹) * s = 4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99 := by
    rw [hw]; field_simp; ring
  rw [hI, show (s ^ 200)⁻¹ = w ^ 200 by rw [hw, inv_pow], show (s ^ 25)⁻¹ = w ^ 25 by rw [hw, inv_pow]]
  have p : ∀ k : ℕ, 61 ≤ k → w ^ k ≤ w ^ 61 := fun k hk => pow_le_pow_of_le_one hw0.le (by linarith) hk
  have h_le_hyp_10858 : 0 ≤ w ^ 30 := by positivity
  have h_le_hyp_6742 : 0 ≤ w ^ 25 := by positivity
  have h_le_hyp_4054 : 0 ≤ (w ^ 30) ^ 2 := by positivity
  have matrix_eq_zero_lem_168 : 4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99 ≤ (w ^ 30) ^ 2 := by
    have a1 := p 500 (by norm_num)
    have a2 := p 98 (by norm_num)
    have a3 := p 199 (by norm_num)
    have polynomial_rings_le_lem_1128 := p 99 (by norm_num)
    have e : w ^ 61 = w * (w ^ 30) ^ 2 := by ring
    have m := mul_le_mul_of_nonneg_right hw1 h_le_hyp_4054
    have h_le_hyp_11876 : 0 ≤ w ^ 61 := by positivity
    linarith
  have hsq : Real.sqrt (4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99) ≤ w ^ 30 :=
    (Real.sqrt_le_sqrt matrix_eq_zero_lem_168).trans_eq (Real.sqrt_sq h_le_hyp_10858)
  have mvpoly_poly_eq_lem_1986 : w ^ 200 ≤ w ^ 31 := pow_le_pow_of_le_one hw0.le (by linarith) (by norm_num)
  have polynomial_rings_eq_lem_4406 : w ^ 30 ≤ w ^ 26 := pow_le_pow_of_le_one hw0.le (by linarith) (by norm_num)
  have e1 : w ^ 31 = w * w ^ 30 := by ring
  have e2 : w ^ 26 = w * w ^ 25 := by ring
  have m1 := mul_le_mul_of_nonneg_right hw1 h_le_hyp_10858
  have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_right hw1 h_le_hyp_6742
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs296
