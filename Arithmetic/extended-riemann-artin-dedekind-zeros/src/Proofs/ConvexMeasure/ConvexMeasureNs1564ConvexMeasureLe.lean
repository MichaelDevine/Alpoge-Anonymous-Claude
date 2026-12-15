module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1564

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}


theorem convex_measure_le_lem_2584 (f g Θ : w.A.M.F) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (tensorLiouvilleDef_126 f (g ⊞₂ Θ) - tensorLiouvilleDef_126 f g - tensorLiouvilleDef_126 f Θ) := by
  have h1 := convex_measure_le_lem_3988 (f ⊞₂ g) Θ
  have h2 := convex_measure_le_lem_3988 f (g ⊞₂ Θ)
  have h3 := convex_measure_le_lem_3988 f g
  have h4 := convex_measure_le_lem_3988 g Θ
  have hd := abs_le_lem_16 ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  have core_arithmetic_le_lem_4728 := convex_measure_le_lem_3684 ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have core_arithmetic_le_lem_2850 := convex_measure_le_lem_3684 f (f ⊞₂ g) Θ
  have core_arithmetic_le_lem_3670 := CoreArithmeticNs2318.convex_measure_eq_lem_2582 f g
  have core_arithmetic_le_lem_3792 := convex_measure_le_lem_3684 (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have core_arithmetic_le_lem_5312 := convex_measure_le_lem_3684 (f ⊞₂ g) g Θ
  have core_arithmetic_le_lem_5848 := CoreArithmeticNs2318.convex_measure_eq_lem_2582 g f
  have core_arithmetic_le_lem_5370 := CoreArithmeticNs2318.convex_measure_eq_lem_2582 Θ g
  rw [convex_measure_eq_lem_5090 g f] at core_arithmetic_le_lem_5848
  rw [convex_measure_eq_lem_5090 Θ g] at core_arithmetic_le_lem_5370
  have c1 := convex_measure_eq_lem_500 ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := convex_measure_eq_lem_500 ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have matrix_linear_eq_lem_12938 := convex_measure_eq_lem_500 (g ⊞₂ Θ) (f ⊞₂ g)
  have combinatoricsGraphDef_634 := convex_measure_eq_lem_500 (f ⊞₂ g) g
  have combinatoricsGraphDef_290 := convex_measure_eq_lem_500 (g ⊞₂ Θ) Θ
  have polynomial_rings_prop_lem_1164 := convex_measure_eq_lem_500 g f
  have matrix_linear_prop_lem_1382 := convex_measure_eq_lem_500 Θ g
  nlinarith

theorem convex_measure_eq_lem_16 (y : w.A.M.F) : dist 0 y = norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_le_lem_3588 (0 : w.A.M.F) y
  rwa [convex_measure_eq_lem_2438] at h

theorem convex_measure_le_lem_2176 (y y' : w.A.M.F) : norm_integral_eq_of_measurable_lem y ≤ norm_integral_eq_of_measurable_lem y' + dist y y' := by
  have h := dist_triangle (0 : w.A.M.F) y' y
  rw [convex_measure_eq_lem_16, convex_measure_eq_lem_16, dist_comm y' y] at h
  exact h

theorem convex_measure_le_lem_888 (x y y' : w.A.M.F) :
    tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y' ≤ dist y y' * (2 * norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem y') := by
  have e1 := abs_le_lem_16 x y
  have e2 := abs_le_lem_16 x y'
  have t1 : dist x y ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
    have := dist_triangle x 0 y
    rwa [dist_comm x 0, convex_measure_eq_lem_16, convex_measure_eq_lem_16] at this
  have t2 : dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
  have matrix_linear_le_lem_2088 : dist x y ≤ dist x y' + dist y y' := by
    have := dist_triangle x y' y
    rwa [dist_comm y' y] at this
  have n1 := convex_measure_le_lem_2176 y y'
  have polynomial_rings_not_lem_24 := convex_measure_le_lem_2176 y' y
  rw [dist_comm y' y] at polynomial_rings_not_lem_24
  have core_arithmetic_exists_lem_828 := dist_nonneg (x := x) (y := y)
  have core_arithmetic_eq_lem_3242 := dist_nonneg (x := x) (y := y')
  have has_deriv_eq_lem_62 := dist_nonneg (x := y) (y := y')
  have core_arithmetic_le_lem_1142 := convex_measure_eq_zero_lem_728 x
  have hn1 := convex_measure_eq_zero_lem_728 y
  have hn2 := convex_measure_eq_zero_lem_728 y'
  have h_eq_hyp_3670 : dist x y' ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y' := by
    have := dist_triangle x 0 y'
    rwa [dist_comm x 0, convex_measure_eq_lem_16, convex_measure_eq_lem_16] at this
  have key : 2 * (tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y') = (norm_integral_eq_of_measurable_lem y ^ 2 - norm_integral_eq_of_measurable_lem y' ^ 2) + (dist x y' ^ 2 - dist x y ^ 2) := by
    linarith
  have linear_recurrence_eq_lem_486 : norm_integral_eq_of_measurable_lem y ^ 2 - norm_integral_eq_of_measurable_lem y' ^ 2 ≤ dist y y' * (norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem y') := by
    nlinarith [mul_le_mul_of_nonneg_right n1 (add_nonneg hn1 hn2)]
  have linear_recurrence_eq_lem_500 : dist x y' ^ 2 - dist x y ^ 2 ≤ dist y y' * (dist x y' + dist x y) := by
    nlinarith [mul_le_mul_of_nonneg_right t2 (add_nonneg core_arithmetic_eq_lem_3242 core_arithmetic_exists_lem_828)]
  have linear_recurrence_eq_lem_320 : dist y y' * (dist x y' + dist x y) ≤ dist y y' * (2 * norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem y') :=
    mul_le_mul_of_nonneg_left (by linarith) has_deriv_eq_lem_62
  nlinarith [mul_nonneg has_deriv_eq_lem_62 core_arithmetic_le_lem_1142, mul_nonneg has_deriv_eq_lem_62 hn1, mul_nonneg has_deriv_eq_lem_62 hn2]

theorem convex_measure_prop_lem_1572 {Γ Δ : Type} {Y : towerBound → Γ} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 Y Z) {y : w.A.M.F} (hy : ConvexMeasureConeNs2 Y y) :
    ConvexMeasureConeNs2 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)


theorem abelian_heights_le_of_log_lem_6 (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) :
    14 / T + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have h_le_hyp_14658 : (32 : ℝ) ^ 8 ≤ T :=
    calc (32 : ℝ) ^ 8 ≤ 10 ^ 13 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := hT
  clear hT
  set p := T ^ (-(1 / 8 : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_6836 : p ^ 8 = 1 / T := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
    rw [Real.rpow_neg_one]
  have h_sum_hyp_338 : 1 / √T = p ^ 4 := by
    have h1 : √(1 / T) = p ^ 4 := by
      rw [← h_le_hyp_6836, show p ^ 8 = (p ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← h1, Real.sqrt_div' 1 val_fld_2864.le, Real.sqrt_one]
  have h_le_hyp_3612 : 0 < √T := Real.sqrt_pos.2 val_fld_2864
  have h_step_hyp_26376 : √T * √T = T := Real.mul_self_sqrt val_fld_2864.le
  have h_step_hyp_50432 : 1 / T * √(2 * T) = √2 * p ^ 4 := by
    rw [Real.sqrt_mul (by norm_num) T, ← h_sum_hyp_338]
    field_simp
    nlinarith [h_step_hyp_26376]
  have h_step_hyp_47216 : p ≤ 1 / 32 := by
    have h32 : ((1 : ℝ) / 32) ^ 8 = 1 / 32 ^ 8 := by norm_num
    have hle : p ^ 8 ≤ (1 / 32) ^ 8 := by
      rw [h_le_hyp_6836, h32]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact h_le_hyp_14658
    exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) (by norm_num)).1 hle
  have hp1 : p ≤ 1 := by linarith
  have det_eq_lem_132 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h_le_hyp_6776 : p ^ 4 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have h_le_hyp_4906 : p ^ 8 ≤ p ^ 4 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hinner : 2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T) ≤ (18 * p ^ 2) ^ 2 := by
    have e1 : 2 / T = 2 * p ^ 8 := by rw [h_le_hyp_6836]; ring
    have e2 : 1 / T * (6 * √(2 * T) + 1 / T) = 6 * (1 / T * √(2 * T)) + (1 / T) ^ 2 := by ring
    have matrix_linear_eq_lem_9940 : 36 / √T = 36 * (1 / √T) := by ring
    have matrix_linear_eq_lem_662 : (1 / T) ^ 2 = (p ^ 8) ^ 2 := by rw [h_le_hyp_6836]
    rw [e1, e2, matrix_linear_eq_lem_9940, h_step_hyp_50432, matrix_linear_eq_lem_662, h_sum_hyp_338]
    nlinarith [pow_pos hp0 4, pow_pos hp0 8, pow_pos hp0 2, Real.sqrt_nonneg 2]
  have hr : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤ 18 * p ^ 2 := by
    calc _ ≤ √((18 * p ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = 18 * p ^ 2 := Real.sqrt_sq (by positivity)
  have h_step_hyp_27294 : 14 / T = 14 * p ^ 8 := by rw [h_le_hyp_6836]; ring
  have hpe : p ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hp2 : p ^ 2 ≤ p / 32 := by nlinarith
  nlinarith [pow_pos hp0 8]


theorem abelian_heights_le_of_log_lem_2 (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) {δ : ℝ} (hδ : δ ≤ 6 / T) :
    2 / T + 2 * δ + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hfin := abelian_heights_le_of_log_lem_6 T hT
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have h_sum_hyp_338 : √T * √T = T := Real.mul_self_sqrt val_fld_2864.le
  have h_le_hyp_3612 : 0 < √T := Real.sqrt_pos.2 val_fld_2864
  have h_step_hyp_16614 : 6 / T * (6 * √T) = 36 / √T := by
    rw [div_mul_eq_mul_div, div_eq_div_iff val_fld_2864.ne' h_le_hyp_3612.ne']
    linear_combination 36 * h_sum_hyp_338
  have hm : δ * (6 * √T) ≤ 36 / √T := by
    rw [← h_step_hyp_16614]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) :=
    Real.sqrt_le_sqrt (by linarith)
  have h_step_hyp_27294 : 2 / T + 2 * δ ≤ 14 / T := by
    rw [show 14 / T = 2 / T + 2 * (6 / T) by ring]
    linarith
  linarith

theorem log_le_lem_578 {sc : CoreArithmeticNs3364} {Q : ℕ} (hT : IsTendstoEqPred20 sc) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (100 : ℝ) ≤ sc.T ∧ 100 * sc.e * sc.T ≤ 1 / sc.T ∧ Real.log Q ≤ sc.T / 2 := by
  obtain ⟨h_log_hyp_348, -, h_ideal_eq_hyp_18⟩ := hT
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_log_hyp_348
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T :=
    calc (100 : ℝ) ≤ 10 ^ 5000 := by
          calc (100 : ℝ) = 10 ^ 2 := by norm_num
            _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := h_log_hyp_348
  clear h_log_hyp_348
  refine ⟨h_le_hyp_13692, ?_, ?_⟩
  · have h_le_hyp_11598 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_le_hyp_11598] at h_ideal_eq_hyp_18
    have h_le_hyp_1486 : (100 : ℝ) ≤ sc.T ^ 18 := le_trans h_le_hyp_13692 (le_self_pow₀ val_fld_5822 (by norm_num))
    have h_le_hyp_12504 : (0 : ℝ) < sc.T ^ 20 := by positivity
    have hmul : sc.e * sc.T ^ 20 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_ideal_eq_hyp_18 h_le_hyp_12504.le
      rwa [inv_mul_cancel₀ h_le_hyp_12504.ne'] at this
    rw [le_div_iff₀ val_fld_2864]
    have : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
    nlinarith [sc.polynomial_rings_lt_lem_40, pow_pos val_fld_2864 2, pow_pos val_fld_2864 18]
  · have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.mul_self_sqrt val_fld_2864.le
    have det_eq_lem_132 : (2 : ℝ) ≤ √sc.T := by
      rw [Real.le_sqrt (by norm_num) val_fld_2864.le]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right det_eq_lem_132 (Real.sqrt_nonneg sc.T)]

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1564
