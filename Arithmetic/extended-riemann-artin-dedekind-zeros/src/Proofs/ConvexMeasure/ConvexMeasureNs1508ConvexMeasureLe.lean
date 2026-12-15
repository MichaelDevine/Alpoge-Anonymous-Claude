module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_le_lem_462 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : (200 : ℝ) ≤ sc.T ^ (1 / 1100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1
  have h1 : (200 : ℝ) ^ 1100 ≤ sc.T := by
    calc (200 : ℝ) ^ 1100 ≤ (10 ^ 3) ^ 1100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 1100
      _ = 10 ^ 3300 := by rw [← pow_mul]
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT
  have h2 : ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (200 : ℝ) = ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) := h2.symm
    _ ≤ sc.T ^ (1 / 1100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

theorem polynomial_rings_le_lem_502 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {a b : ℝ} (hab : 1 / 1100 ≤ b - a) :
    200 * sc.T ^ (-b) ≤ sc.T ^ (-a) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h1 : (200 : ℝ) ≤ sc.T ^ (b - a) :=
    (convex_measure_le_lem_462 mvpoly_poly_supp_mem_lem_114).trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 hab)
  have h2 : sc.T ^ (-a) = sc.T ^ (b - a) * sc.T ^ (-b) := by
    rw [← Real.rpow_add val_fld_2864]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg val_fld_2864.le _)

theorem convex_measure_le_lem_1694 {sc : CoreArithmeticNs3364} (k : ℕ) : ConvexMeasureNs1482.tendstoDef sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := rfl

theorem convex_measure_le_lem_798 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    sc.T ^ (1 / 1000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 200 ∧ 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 200 ∧
      ConvexMeasureNs1482.tendstoDef sc 6 ≤ ConvexMeasureNs1482.tendstoDef sc 7 / 200 ∧ ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 7 / 200 ∧
      1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 7 / 200 ∧ ConvexMeasureNs1482.tendstoDef sc 6 ≤ 1 / 8 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hinv : 1 / sc.T = sc.T ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
  have matrix_linear_eq_lem_8308 : sc.T ^ (1 / 1000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ (-(757 / 243000 : ℝ)) := by
    rw [convex_measure_le_lem_1694, ← Real.rpow_add val_fld_2864]
    norm_num
  have core_arithmetic_eq_lem_18972 : ConvexMeasureNs1482.tendstoDef sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [convex_measure_le_lem_1694]; norm_num
  have h_eq_hyp_5750 : ConvexMeasureNs1482.tendstoDef sc 7 = sc.T ^ (-(1 / 2187 : ℝ)) := by rw [convex_measure_le_lem_1694]; norm_num
  have e1 : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [convex_measure_le_lem_1694]; norm_num
  have g1 := polynomial_rings_le_lem_502 mvpoly_poly_supp_mem_lem_114 (a := 1 / 729) (b := 757 / 243000) (by norm_num)
  have g2 := polynomial_rings_le_lem_502 mvpoly_poly_supp_mem_lem_114 (a := 1 / 729) (b := 1) (by norm_num)
  have coreArithmeticDef_2204 := polynomial_rings_le_lem_502 mvpoly_poly_supp_mem_lem_114 (a := 1 / 2187) (b := 1 / 729) (by norm_num)
  have artin_galois_eq_lem_10278 := polynomial_rings_le_lem_502 mvpoly_poly_supp_mem_lem_114 (a := 1 / 2187) (b := 1 / 3) (by norm_num)
  have artin_galois_eq_lem_1364 := polynomial_rings_le_lem_502 mvpoly_poly_supp_mem_lem_114 (a := 1 / 2187) (b := 1) (by norm_num)
  have artin_galois_eq_lem_4184 := polynomial_rings_le_lem_502 mvpoly_poly_supp_mem_lem_114 (a := 0) (b := 1 / 729) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at artin_galois_eq_lem_4184
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972]; linarith
  · rw [hinv, core_arithmetic_eq_lem_18972]; linarith
  · rw [core_arithmetic_eq_lem_18972, h_eq_hyp_5750]; linarith
  · rw [e1, h_eq_hyp_5750]; linarith
  · rw [hinv, h_eq_hyp_5750]; linarith
  · rw [core_arithmetic_eq_lem_18972]; linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508
