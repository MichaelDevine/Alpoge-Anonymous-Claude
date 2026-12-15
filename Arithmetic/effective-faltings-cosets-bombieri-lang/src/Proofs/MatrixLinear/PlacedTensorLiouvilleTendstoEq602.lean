module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart23
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart39

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section WittSubspaceNs806
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) (c c' : CoreArithmeticNs2430 M)
include hg
variable [Infinite K]
omit hg in
theorem CoreArithmeticNs2430.tendsto_eq_lem_602 :
    Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (c'.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 (c.convexMeasureDef_492 c')) :=
  c.convex_measure_eq_lem_5642 c' ▸ c.tendsto_eq_lem_230 c'
omit hg in
theorem CoreArithmeticNs2430.matrix_linear_ne_zero_lem_422 {p : K × K} (hp : p ≠ 0) : c.convexMeasureDef_492 c' ≤ tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 p) (c'.convex_measure_eq_lem_120 p) := by
  rw [c.convex_measure_eq_lem_5642, ← one_mul (c.convexMeasureDef_688 c')]
  exact (matrix_det_ne_zero_lem_90 hp).convex_measure_le_lem_3224 (fun _ => rfl) fun _ => rfl
omit hg in
theorem CoreArithmeticNs2430.matrix_linear_le_lem_1108 {p : K × K} (hp : p ≠ 0) : c.convexMeasureDef_492 c = norm_integral_eq_of_measurable_lem (c.convex_measure_eq_lem_120 p) ^ 2 := by
  rw [c.convex_measure_eq_lem_5642, ← one_mul (c.convexMeasureDef_688 c)]
  exact (matrix_det_ne_zero_lem_90 hp).tendsto_abs_eq_lem_6 fun _ => rfl
theorem CoreArithmeticNs2430.matrix_linear_le_lem_578 (q : ℕ) : q * c.convexMeasureDef_492 c' ≤ tensorLiouvilleDef_126 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (c'.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) :=
  c.convex_measure_eq_lem_5642 c' ▸ (convex_measure_eq_of_matrix_det_lem_10 hg q).convex_measure_le_lem_3224 (fun _ => rfl) fun _ => rfl
theorem CoreArithmeticNs2430.convex_measure_le_lem_1336 (q : ℕ) : norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) ^ 2 = q * c.convexMeasureDef_492 c :=
  c.convex_measure_eq_lem_5642 c ▸ ((convex_measure_eq_of_matrix_det_lem_10 hg q).tendsto_abs_eq_lem_6 fun _ => rfl).symm
private theorem CoreArithmeticNs2430.sqrt_le_lem_110 (q : ℕ) : norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) = √q * √(c.convexMeasureDef_492 c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.convex_measure_le_lem_1336 hg, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
private theorem CoreArithmeticNs2430.tendsto_sqrt_exists_lem (q : ℕ) : dist (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (c'.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) ≤ √q * c.matrixDef_626 c' := by
  rw [CoreArithmeticNs2430.matrixDef_626, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [abs_le_lem_16, c.convex_measure_le_lem_1336 hg, c'.convex_measure_le_lem_1336 hg]
  linarith [CoreArithmeticNs2430.matrix_linear_le_lem_578 hg c c' q]
omit hg in
theorem CoreArithmeticNs2430.tendsto_exists_lem_30 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 r) := c.tendsto_exists_lem_38 z
theorem CoreArithmeticNs2430.matrix_linear_le_of_tendsto_lem_6 (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 z' (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 r)) :
    c.convex_measure_le_lem_46 g z + r ≤ c.convex_measure_le_lem_46 g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (ConvexMeasureNs1432.tendsto_prop_lem_24 r) (c.tendsto_eq_lem_220 hg z _) fun q => ?_)
  have := convex_measure_le_lem_3684 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_428 z q) (convexMeasureDef_684 fun _ => z')
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_368, matrix_linear_eq_lem_8456, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (convexMeasureDef_428 z q)]
  linarith [c.convex_measure_le_of_matrix_det_lem hg hr q]
set_option linter.unusedSectionVars false in
theorem CoreArithmeticNs2430.convex_measure_le_lem_3826 (z : M.F) : c.convex_measure_le_lem_46 g z ≤ tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) := by
  have hp : matrixMatrixDef_62 g ≠ 0 := fun h => hg (by
    rw [matrixMatrixDef_62, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (MatrixLinearNs1896.const S).convex_measure_le_lem_46 g z = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((MatrixLinearNs1896.const S).convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z := fun S => by
    rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 hg, MatrixLinearNs1896.convex_measure_eq_lem_1444]
  have bot : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((MatrixLinearNs1896.const ⊥).convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z = 0 := by rw [MatrixLinearNs1896.convex_measure_eq_lem_1444, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]
  rw [c.convex_measure_eq_of_matrix_lem_148 (by rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 hg, FilteredRingGrading.convex_measure_eq_lem_2104]), convex_measure_eq_lem_500,
    (matrix_det_ne_zero_lem_90 hp).convex_measure_eq_lem_508 (c := c) (fun _ => rfl)]
  exact c.convex_measure_le_lem_2158 ((const _).trans bot) bot (const _) fun a => (c.step a).convex_measure_le_lem_3826 hg z
theorem CoreArithmeticNs2430.matrix_linear_le_lem_486 (z z' : M.F) :
    (c.convex_measure_le_lem_46 g z - c.convex_measure_le_lem_46 g z') - (c'.convex_measure_le_lem_46 g z - c'.convex_measure_le_lem_46 g z') ≤ dist z z' * c.matrixDef_626 c' := by
  refine ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (u := fun q => c.convex_measure_eq_lem_368 hg z' z q - c'.convex_measure_eq_lem_368 hg z' z q) ?_ (ConvexMeasureNs1432.tendsto_prop_lem_24 _) fun q => ?_
  · simpa only [sub_div] using (c.tendsto_eq_lem_220 hg z' z).sub (c'.tendsto_eq_lem_220 hg z' z)
  have := (convex_measure_le_lem_486 (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (CoreArithmeticNs2430.tendsto_sqrt_exists_lem hg c c' q) dist_nonneg)
  rw [sqrt_eq_lem_28, ConvexMeasureNs1432.convex_measure_eq_lem_7582] at this
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_368, CoreArithmeticNs2430.convex_measure_eq_lem_368]
  linarith
theorem CoreArithmeticNs2430.matrix_linear_le_lem_2242 (z z' : M.F) : c.convex_measure_le_lem_46 g z - c.convex_measure_le_lem_46 g z' ≤ dist z z' * √(c.convexMeasureDef_492 c) := by
  refine ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (c.tendsto_eq_lem_220 hg z' z) (ConvexMeasureNs1432.tendsto_prop_lem_24 _) fun q => ?_
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_368, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (convexMeasureDef_428 z' q), ← ConvexMeasureNs1432.convex_measure_eq_lem_7582, ← sqrt_eq_lem_28, ← c.sqrt_le_lem_110 hg, mul_comm]
  exact convex_measure_le_lem_66 _ _ _
set_option linter.unusedSectionVars false in
theorem CoreArithmeticNs2430.matrix_linear_eq_lem_7412 : IsConvexMeasureLePred68 (c.convex_measure_le_lem_46 g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendsto_eq_lem_384 hg z).const_mul _).add ((c.tendsto_eq_lem_384 hg z').const_mul _))
    (c.tendsto_eq_lem_384 hg _) fun q => ?_
  have := cont_eq_lem_76 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) t ht
  simp only [← mul_div_assoc, ← add_div, matrix_linear_eq_lem_8654 z z' q ht, convex_measure_eq_lem_500 _ (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem CoreArithmeticNs2430.matrix_linear_le_lem_1874 (z z' : M.F) :
    c.convexMeasureDef_492 c' - √(dist z z' ^ 2 + c.convexMeasureDef_492 c - 2 * (c.convex_measure_le_lem_46 g z' - c.convex_measure_le_lem_46 g z)) * √(c'.convexMeasureDef_492 c') ≤
      c'.convex_measure_le_lem_46 g z' - c'.convex_measure_le_lem_46 g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendsto_eq_lem_220 hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendsto_eq_lem_220 hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have convex_measure_eq_lem_4730 := ConvexMeasureNs1432.convex_measure_eq_lem_7652 (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (c'.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
  have root : dist (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) ^ 2 + norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) ^ 2 - 2 * c.convex_measure_eq_lem_368 hg z z' q =
      q * (dist z z' ^ 2 + c.convexMeasureDef_492 c - 2 * (c.convex_measure_eq_lem_368 hg z z' q / q)) := by
    rw [matrix_linear_mem_lem_226, c.convex_measure_le_lem_1336 hg]
    field_simp
  rw [← CoreArithmeticNs2430.convex_measure_eq_lem_368, ← CoreArithmeticNs2430.convex_measure_eq_lem_368, root, Real.sqrt_mul pos.le, c'.sqrt_le_lem_110 hg, ConvexMeasureNs1432.convex_measure_eq_lem_7582] at convex_measure_eq_lem_4730
  rw [le_div_iff₀' pos]
  linarith [CoreArithmeticNs2430.matrix_linear_le_lem_578 hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem MatrixLinearNs1896.matrix_linear_le_lem_660 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) (z : M.F) :
    𝔟.convex_measure_le_lem_46 g z - h_step_hyp_22880.convex_measure_le_lem_46 g z ≤ norm_integral_eq_of_measurable_lem z * √(𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - 2 * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56) := by
  refine ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (u := fun q => 𝔟.matrixMatrixDef_154 g z q - h_step_hyp_22880.matrixMatrixDef_154 g z q) ?_ (ConvexMeasureNs1432.tendsto_prop_lem_24 _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendsto_eq_lem_204 hg z).sub (h_step_hyp_22880.tendsto_eq_lem_204 hg z)
  have sum_ne_zero_of_abs_lem : dist (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) (FilteredRingGrading.propIndicator (h_step_hyp_22880.mvpoly_poly_ideal_eq_zero_lem_10 g q)) ≤ √q * √(𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - 2 * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [abs_le_lem_16, FilteredRingGrading.integral_eq_lem_300, FilteredRingGrading.integral_eq_lem_300, FilteredRingGrading.convex_measure_eq_lem_1918, (convex_measure_eq_of_matrix_det_lem_10 hg q).val_eq,
      (convex_measure_eq_of_matrix_det_lem_10 hg q).val_eq]
    linarith [(convex_measure_eq_of_matrix_det_lem_10 hg q).convex_measure_le_lem_3798 𝔟 h_step_hyp_22880]
  have := (convex_measure_le_lem_486 (convexMeasureDef_428 z q) (convexMeasureDef_428 0 q) _ _).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem dist_nonneg)
  rw [sqrt_eq_lem_28, ConvexMeasureNs1432.convex_measure_eq_lem_7582] at this
  rw [MatrixLinearNs1896.matrixMatrixDef_154, MatrixLinearNs1896.matrixMatrixDef_154, norm_integral_eq_of_measurable_lem]
  linarith
theorem matrix_linear_le_lem_220 (c : CoreArithmeticNs2430 M) (z : M.F) (R : ℕ) (hz : ConvexMeasureNs836 z R) :
    limUnder cofinite (fun s : K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (s, 1))) ≤ c.matrixDef_630 g z R ∧
      c.matrixDef_630 g z R ≤ tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.tendsto_exists_lem_30 z
  have zero : c.convex_measure_le_lem_46 g 0 = 0 := by simp [CoreArithmeticNs2430.convex_measure_le_lem_46, MatrixLinearNs1896.matrix_linear_eq_zero_lem_292 hg, FilteredRingGrading.convex_measure_eq_zero_lem_854]
  rw [← c.matrix_linear_eq_lem_8522 hg hz, (tendsto_eq_lem_456 (F := fun p => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, convex_measure_eq_lem_2438] using c.matrix_linear_le_of_tendsto_lem_6 hg 0 z hr, c.convex_measure_le_lem_3826 hg z⟩
end WittSubspaceNs806
end ConvexMeasureNs2026
end PlacedTensorLiouville
