module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.CoreArithmeticNs2560CoreArithmeticNe

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs2560

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem core_arithmetic_eq_of_inj_lem_4 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt mvpoly_poly_eq_zero_lem_82 : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (h_step_hyp_36812 : IsInjNeZeroPred ν mvpoly_poly_eq_zero_lem_82) (t : ℝ≥0) (R : ℕ) (z : Fin k → ConvexMeasureNs1988 w Γ)
    (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X) = norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hν mvpoly_poly_eq_zero_lem_82 t R z).Y X) := by
  change norm_integral_eq_of_measurable_lem (injDef_54 hν pt t R z X) = norm_integral_eq_of_measurable_lem (injDef_54 hν mvpoly_poly_eq_zero_lem_82 t R z X)
  simp only [injDef_54]
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, core_arithmetic_eq_of_inj_lem_76 hν matrix_linear_exists_lem_288 h_step_hyp_36812 t R z X]

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs2560
