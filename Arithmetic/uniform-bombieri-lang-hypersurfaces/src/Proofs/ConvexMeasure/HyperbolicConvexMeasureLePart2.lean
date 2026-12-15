import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1354MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1330Sum80
import Proofs.ComplexAnalytic.ComplexAnalyticNs54ComplexAnalyticLe
import Proofs.MatrixLinear.MatrixLinearNs480NormLe182
import Proofs.MatrixLinear.MatrixLinearNs2606MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2384MvpolyPolyEq
import Proofs.ConvexMeasure.ConvexMeasureNs788ContEq50
import Proofs.ConvexMeasure.ConvexMeasureNs594NormNeZero
import Proofs.ConvexMeasure.ConvexMeasureNs528EuclidEqMvpoly

noncomputable section

open MeasureTheory Metric Set

namespace Arithmetic2.Hyperbolic

open PolynomialRingsNs1856 PolynomialRingsNs668 MatrixLinearNs480 MatrixLinearNs2606 MatrixLinearNs2384 ConvexMeasureNs788 ConvexMeasureNs594
  ConvexMeasureNs528 MatrixLinearNs1354 MatrixLinearNs1330 ComplexAnalyticNs54

private theorem convex_measure_le_lem_4350 {N : ℕ} (X : ℂ → Space2 N) : 0 ≤ derivIntegralDef X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem convex_measure_eq_lem_1034 : IsCoreArithmeticEqPred558 := by
  intro hL hG h_eq_hyp_4872 h_step_hyp_47220 _ h_step_hyp_45532 h_step_hyp_21358 h_finrank_hyp_62 N n C δ φ hφ
  obtain ⟨R, e, σ, c, hc⟩ := h_step_hyp_21358 N n C δ φ hφ
  obtain ⟨β, h_le_hyp_2972, hβ⟩ := deriv_log_ne_zero_of_mvpoly_poly_lem h_eq_hyp_4872 h_step_hyp_47220 h_finrank_hyp_62 hc
  obtain ⟨A₀, hA₀⟩ := matrix_linear_exists_of_mvpoly_poly_lem_12 h_step_hyp_47220 C.toCone σ c
  obtain ⟨A₁, hA₁⟩ := analytic_norm_ne_zero_of_mvpoly_poly_lem hL σ hc.1 c h_le_hyp_2972
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := analytic_matrix_exists_of_mvpoly_poly_lem (C := C.toCone) hL hG σ c β T
  refine ⟨T', fun X B L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := analytic_matrix_mem_of_mvpoly_poly_lem hc hX hX1
  obtain ⟨U, h_analytic_hyp_24, diff_det_eq_of_matrix_lem_6, h_mem_hyp_4184⟩ := h_step_hyp_45532 n (mvpolyPolyDef_576 σ c L X) han hpd
  obtain ⟨hframe, h_step_hyp_41202⟩ := analytic_matrix_ne_zero_of_mvpoly_poly_lem h_step_hyp_47220 hc hX hX1 h_analytic_hyp_24 diff_det_eq_of_matrix_lem_6 h_mem_hyp_4184
  have hσ := mvpoly_poly_mem_lem_28 h_step_hyp_47220 hc
  have hcmp := matrix_linear_prop_of_mvpoly_poly_lem_486 (C := C.toCone) hL hG h_eq_hyp_4872 hβ hX hX1
    (fun z hz => matrix_prop_of_mvpoly_poly_lem_4 h_step_hyp_47220 hc hX hz) h_analytic_hyp_24 diff_det_eq_of_matrix_lem_6 h_mem_hyp_4184
  refine ⟨finPlaceAbsDef U B, hT' X B L U hX hX1 h_analytic_hyp_24 h_mem_hyp_4184 hcmp, hframe, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_step_hyp_41202 z hz
    refine ⟨h1, ?_, h2⟩
    rw [matrix_linear_prop_of_mvpoly_poly_lem_138 c hσ h_step_hyp_47220 hX.1 (sphere_subset_closedBall hz) (h_mem_hyp_4184 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1.1 (hX1 z hz)).trans (le_max_left _ _)
  · have h_val_hyp_138 := complex_analytic_le_of_analytic_lem hL hG h_eq_hyp_4872 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1.1) hX1
    refine (convex_measure_prop_of_mvpoly_poly_lem hG c hX h_analytic_hyp_24
      (fun z hz => matrix_linear_prop_of_mvpoly_poly_lem_54 c hσ h_step_hyp_47220 hX.1 (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        matrix_linear_prop_of_mvpoly_poly_lem_138 c hσ h_step_hyp_47220 hX.1 (sphere_subset_closedBall hz) (h_mem_hyp_4184 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1.1, h_val_hyp_138 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [convex_measure_le_lem_4350 X])

end Arithmetic2.Hyperbolic
