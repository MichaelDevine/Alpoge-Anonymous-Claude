import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1960CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs1706DerivLogNe
import Proofs.ComplexAnalytic.ComplexAnalyticNs32MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs1450SumEq1438
import Proofs.MatrixLinear.MatrixLinearNs2896MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs608MvpolyPolyEq
import Proofs.ConvexMeasure.ConvexMeasureNs1566ContEq50
import Proofs.ConvexMeasure.ConvexMeasureNs1178MvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs2606MatrixLinearEq
import Proofs.ConvexMeasure.ConvexMeasureNs594NormNeZero
import Proofs.ComplexAnalytic.ComplexAnalyticNs54ComplexAnalyticLe

noncomputable section

open MeasureTheory Metric Set

namespace Arithmetic2.Hyperbolic.Log2

open PolynomialRingsNs1960

variable {N : ℕ}

private theorem convex_measure_le_lem_4350 (X : ℂ → Space2 N) : 0 ≤ derivIntegralDef X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem convex_measure_eq_lem_4802 : IsCoreArithmeticEqPred2756 := by
  intro hL hG h_eq_hyp_4872 h_step_hyp_47220 h_step_hyp_45532 h_finrank_hyp_62 hPL _ h_step_hyp_21358 N n C δ φ hφ
  obtain ⟨h, hc⟩ := h_step_hyp_21358 N n C δ φ hφ
  obtain ⟨β, h_le_hyp_2972, hβ⟩ := MatrixLinearNs1706.deriv_log_ne_zero_of_mvpoly_poly_lem h_eq_hyp_4872 h_step_hyp_47220 h_finrank_hyp_62 hc
  obtain ⟨A₀, hA₀⟩ := MatrixLinearNs2606.matrix_linear_exists_of_mvpoly_poly_lem_12 h_step_hyp_47220 C.toCone C.field h
  obtain ⟨A₁, hA₁⟩ := ConvexMeasureNs594.analytic_norm_ne_zero_of_mvpoly_poly_lem hL C.field C.degrees.1 h h_le_hyp_2972
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := ConvexMeasureNs1178.analytic_matrix_exists_of_mvpoly_poly_lem_2 hL hG C.toPair h β T
  refine ⟨T', fun X c L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := ComplexAnalyticNs32.analytic_matrix_mem_of_mvpoly_poly_lem_2 h_step_hyp_47220 hc hX
  obtain ⟨U, h_analytic_hyp_24, diff_det_eq_of_matrix_lem_6, h_mem_hyp_4184⟩ := h_step_hyp_45532 n (mvpolyPolyDef_576 C.value h L X) han
    fun z hz => hpd z (sphere_subset_closedBall hz)
  obtain ⟨hbasis, h_step_hyp_41202⟩ := PolynomialRingsNs1450.polynomial_rings_prop_of_mvpoly_poly_lem_656 hPL hc hX hX1 diff_det_eq_of_matrix_lem_6 h_mem_hyp_4184
  have hcmp := MatrixLinearNs608.matrix_linear_prop_of_mvpoly_poly_lem_486 hL hG h_eq_hyp_4872 hβ hX hX1 hpd h_analytic_hyp_24 diff_det_eq_of_matrix_lem_6 h_mem_hyp_4184
  refine ⟨finrankSubmoduleSubmoduleDef U c, hT' X c L U hX hX1 h_analytic_hyp_24 h_mem_hyp_4184 hcmp, hbasis, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_step_hyp_41202 z hz
    refine ⟨h1, ?_, h2⟩
    rw [MatrixLinearNs2896.matrix_linear_prop_of_mvpoly_poly_lem_138 hPL hX (sphere_subset_closedBall hz) (h_mem_hyp_4184 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1 (hX1 z hz)).trans (le_max_left _ _)
  · have h_val_hyp_138 := ComplexAnalyticNs54.complex_analytic_le_of_analytic_lem hL hG h_eq_hyp_4872 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1) hX1
    refine (ConvexMeasureNs1566.convex_measure_prop_of_mvpoly_poly_lem hG h hX h_analytic_hyp_24
      (fun z hz => MatrixLinearNs2896.matrix_linear_prop_of_mvpoly_poly_lem_54 hPL hX (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        MatrixLinearNs2896.matrix_linear_prop_of_mvpoly_poly_lem_138 hPL hX (sphere_subset_closedBall hz) (h_mem_hyp_4184 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1, h_val_hyp_138 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [convex_measure_le_lem_4350 X])

end Arithmetic2.Hyperbolic.Log2
