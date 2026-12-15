import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_25586 : IsCoreArithmeticEqPred2834 := by
  intro h_step_hyp_55342 h_le_hyp_5486 h_step_hyp_29500 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_step_hyp_55342 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.card_exists_fld (L.and (L.and hR hR') (h_le_hyp_5486 S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.primeDef_126 P y') (S.IsConvexMeasureExistsPred2 w b P E) ≤ e' := h2.2 E hE
  have matrix_linear_eq_zero_lem_1192 : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_step_hyp_29500 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, matrix_linear_mem_lem_2736, val_fld_1074⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.tensor_liouville_le_lem_2 P).M.F, |norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 ((A.tensor_liouville_le_lem_2 P).M.Sub Unit) = 1 := (A.tensor_liouville_le_lem_2 P).mass
  have h_step_hyp_16176 : |norm_integral_eq_of_measurable_lem y - tac_step_4 S a 0| ≤ e := by
    rw [← A.convex_measure_eq_lem_3584 P y, ← hna]
    exact (key _ _).trans d1
  have h_eq_hyp_8354 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.IsConvexMeasureExistsPred2 w u P E).integrable_integral_eq_of_tendsto_lem = 0 →
      dist (A.primeDef_126 P x) (S.IsConvexMeasureExistsPred2 w u P E) ≤ c → |x.integrable_integral_eq_of_tendsto_lem| ≤ c := fun x c u hu hx => by
    have t := FilteredRingGrading.abs_le_lem_2170 h_sum_hyp_258 (A.primeDef_126 P x) (S.IsConvexMeasureExistsPred2 w u P E)
    rw [A.convex_measure_eq_lem_1674, hu, sub_zero] at t
    exact t.trans hx
  have h_step_hyp_56996 := h_eq_hyp_8354 y e a matrix_linear_mem_lem_2736 d1
  have h_eq_hyp_6142 := h_eq_hyp_8354 y' e' b hmb d2
  have IsSumZmodLePred8 : dist (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ dist y y' := by
    simpa using (A.convex_measure_le_lem_2554 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_step_hyp_16176, h_step_hyp_56996⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.primeDef_126 P y) (A.primeDef_126 P y') (S.IsConvexMeasureExistsPred2 w a P E) (S.IsConvexMeasureExistsPred2 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have h_eq_hyp_6284 := A.convex_measure_le_lem_922 P y y'
    rw [FilteredRingGrading.convex_measure_eq_lem_3122 (show PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 from A.mass_2), ← val_fld_1074]
    have core_arithmetic_le_lem_4728 := abs_le_lem_896 (A.primeDef_126 P y) (A.primeDef_126 P y') (S.IsConvexMeasureExistsPred2 w b P E)
    have core_arithmetic_le_lem_2850 := abs_le_lem_896 (S.IsConvexMeasureExistsPred2 w b P E) (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E)
    rw [convex_measure_eq_lem_500 (S.IsConvexMeasureExistsPred2 w b P E) (A.primeDef_126 P y), convex_measure_eq_lem_500 (S.IsConvexMeasureExistsPred2 w b P E) (S.IsConvexMeasureExistsPred2 w a P E), hnb] at core_arithmetic_le_lem_2850
    rw [A.convex_measure_eq_lem_3584] at core_arithmetic_le_lem_4728
    have hg : 0 ≤ tac_step_4 S b 0 := Real.sqrt_nonneg _
    have m1 : norm_integral_eq_of_measurable_lem y * dist (A.primeDef_126 P y') (S.IsConvexMeasureExistsPred2 w b P E) ≤ e' * norm_integral_eq_of_measurable_lem y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (convex_measure_eq_zero_lem_728 _)
    have log_sum_prod_exists_lem : tac_step_4 S b 0 * dist (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E) ≤ e * tac_step_4 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have abelian_heights_eq_lem_2914 : e' * norm_integral_eq_of_measurable_lem y ≤ e' * (tac_step_4 S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_step_hyp_16176).2]) matrix_linear_eq_zero_lem_1192
    have mvpoly_poly_tot_deg_le_lem_206 : |y.integrable_integral_eq_of_tendsto_lem * y'.integrable_integral_eq_of_tendsto_lem| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul h_step_hyp_56996 h_eq_hyp_6142 (abs_nonneg _) ((abs_nonneg _).trans h_step_hyp_56996)
    have mvpolyPolyDef_950 := abs_le.1 core_arithmetic_le_lem_4728
    have core_arithmetic_eq_lem_9840 := abs_le.1 core_arithmetic_le_lem_2850
    have prop_fld_68 := abs_le.1 mvpoly_poly_tot_deg_le_lem_206
    rw [abs_le]
    constructor <;> nlinarith [mvpolyPolyDef_950.1, mvpolyPolyDef_950.2, core_arithmetic_eq_lem_9840.1, core_arithmetic_eq_lem_9840.2, prop_fld_68.1, prop_fld_68.2]
  · have hc : A.primeDef_126 P y.matrix_linear_eq_lem_3254 = (A.primeDef_126 P y).matrix_linear_eq_lem_3254 := by
      rw [show y.matrix_linear_eq_lem_3254 = y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem) from rfl, A.convex_measure_eq_lem_7690, ← A.convex_measure_eq_lem_1674 P y]
      rfl
    have hz : (S.IsConvexMeasureExistsPred2 w a P E).matrix_linear_eq_lem_3254 = S.IsConvexMeasureExistsPred2 w a P E := by
      rw [show (S.IsConvexMeasureExistsPred2 w a P E).matrix_linear_eq_lem_3254 = (S.IsConvexMeasureExistsPred2 w a P E).convex_measure_eq_lem_126 (-(S.IsConvexMeasureExistsPred2 w a P E).integrable_integral_eq_of_tendsto_lem) from rfl, matrix_linear_mem_lem_2736,
        neg_zero]
      simp
    rw [← A.convex_measure_eq_lem_3584 P y.matrix_linear_eq_lem_3254, hc, ← hna, ← hz]
    exact (key _ _).trans ((FilteredRingGrading.abs_le_lem_1176 h_sum_hyp_258 _ _).trans d1)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
