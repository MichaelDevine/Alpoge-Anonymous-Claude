module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs2560

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem core_arithmetic_ne_zero_lem_462 {k : ℕ} {ν : Fin k → ℤ} {q : ℤ × ℤ} (hq : IsInjNeZeroPred ν q) :
    (((q.1 : ℚ), (q.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
  intro h
  have h1 : (q.1 : ℚ) = 0 := congrArg Prod.fst h
  have h2 : (q.2 : ℚ) = 0 := congrArg Prod.snd h
  have e1 : q.1 = 0 := by exact_mod_cast h1
  have e2 : q.2 = 0 := by exact_mod_cast h2
  have := hq.1
  rw [e1, e2] at this
  simp at this

theorem core_arithmetic_eq_of_inj_lem_76 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt mvpoly_poly_eq_zero_lem_82 : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (h_step_hyp_36812 : IsInjNeZeroPred ν mvpoly_poly_eq_zero_lem_82)
    (t : ℝ≥0) (R : ℕ) (z : Fin k → ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) :
    norm_integral_eq_of_measurable_lem ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254 =
      norm_integral_eq_of_measurable_lem ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 ((mvpoly_poly_eq_zero_lem_82.1 : ℚ), (mvpoly_poly_eq_zero_lem_82.2 : ℚ))).matrix_linear_eq_lem_3254 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  set D := injDef_34 hν t R z X
  have s1 := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have s2 := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((mvpoly_poly_eq_zero_lem_82.1 : ℚ), (mvpoly_poly_eq_zero_lem_82.2 : ℚ)))
  rw [← ConvexMeasureNs2026.CoreArithmeticNs2430.matrix_linear_le_lem_1108 _ (core_arithmetic_ne_zero_lem_462 matrix_linear_exists_lem_288), ConvexMeasureNs2026.Data2.sum_eq_lem_2154 D (core_arithmetic_ne_zero_lem_462 matrix_linear_exists_lem_288)] at s1
  rw [← ConvexMeasureNs2026.CoreArithmeticNs2430.matrix_linear_le_lem_1108 _ (core_arithmetic_ne_zero_lem_462 h_step_hyp_36812), ConvexMeasureNs2026.Data2.sum_eq_lem_2154 D (core_arithmetic_ne_zero_lem_462 h_step_hyp_36812)] at s2
  have hsq : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254 ^ 2 =
      norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((mvpoly_poly_eq_zero_lem_82.1 : ℚ), (mvpoly_poly_eq_zero_lem_82.2 : ℚ))).matrix_linear_eq_lem_3254 ^ 2 := by rw [s1, s2]
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 hsq

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs2560
