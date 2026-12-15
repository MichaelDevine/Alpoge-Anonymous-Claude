import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.ConvexMeasureNs878ProdConvexMeasure624

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs3414

theorem card_prop_lem_98 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {u v : W.M.F} {d : ℝ}
    (h : norm_integral_eq_of_measurable_lem v ^ 2 - d * norm_integral_eq_of_measurable_lem v ≤ tensorLiouvilleDef_126 v u) : dist u v ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 - norm_integral_eq_of_measurable_lem v ^ 2 + 2 * d * norm_integral_eq_of_measurable_lem v := by
  rw [tensorLiouvilleDef_126, dist_comm] at h
  linarith

end CoreArithmeticNs3414

open CoreArithmeticNs3414 in
theorem supp_sum_mem_lem_38 : CoreArithmeticNs3414 := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo mvpoly_poly_ideal_exists_lem_42 hν E hE
  set a := norm_integral_eq_of_measurable_lem (L.G j E)
  set b := norm_integral_eq_of_measurable_lem (L'.G j E)
  have ha : a ^ 2 = j * absDef_16 η := (L.good j).finrank_abs_zmod_eq_lem h hE
  have hb : b ^ 2 = j * absDef_16 η' := (L'.good j).finrank_abs_zmod_eq_lem h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have polynomial_rings_eq_lem_496 : 0 ≤ b := dist_nonneg
  have polynomial_rings_lt_lem_106 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := convex_measure_le_lem_2856 hy (ConvexMeasureNs878.core_arithmetic_eq_lem_6528 (L.good j).convex_measure_eq_lem_1910 l) mvpoly_poly_ideal_exists_lem_42 hE
  rw [convex_measure_eq_lem_6884] at hn
  have hp0 : norm_integral_eq_of_measurable_lem (absDef_564 (y E)) ≤ ν := hν E hE
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (y E) := dist_nonneg
  have hp1 : 0 ≤ norm_integral_eq_of_measurable_lem (absDef_564 (y E)) := dist_nonneg
  have hip := convex_measure_le_lem_2224 (ConvexMeasureNs878.core_arithmetic_eq_lem_6528 (L'.good j).convex_measure_eq_lem_1910 l) (((L'.good j).abs_eq_lem_1510 h').smul l) hE.1
    (f := id) hE (hy.polynomial_rings_exists_lem hE) (convex_measure_iff_lem_148.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ norm_integral_eq_of_measurable_lem (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, convex_measure_eq_lem_6884] using card_prop_lem_98 hip
  obtain ⟨E', h_exp_le_hyp_114, ind⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) hE.1
  have core_arithmetic_exists_lem_828 : 0 ≤ d := dist_nonneg.trans (hlo E' E (convex_measure_iff_lem_102.2 ⟨h_exp_le_hyp_114, hE, ind⟩))
  have hsq : norm_integral_eq_of_measurable_lem (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ core_arithmetic_le_lem_1142 (by linarith) 2
  have linear_recurrence_eq_lem_486 : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have linear_recurrence_eq_lem_500 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl core_arithmetic_exists_lem_828) (by linarith)
  have linear_recurrence_eq_lem_320 : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end Arithmetic2.E.CoreArithmeticNs4020
