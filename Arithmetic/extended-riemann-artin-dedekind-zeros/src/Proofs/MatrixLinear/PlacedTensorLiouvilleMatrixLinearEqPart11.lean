module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart12
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart7
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart84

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
private theorem matrix_linear_eq_lem_994 (p : K × K) (a : ℝ) : (c.convex_measure_eq_lem_120 p).step a = (c.step a).convex_measure_eq_lem_120 p := ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
private theorem matrix_linear_eq_lem_12222 (q : ℕ) (a : ℝ) : (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).step a = (c.step a).mvpoly_poly_ideal_eq_zero_lem_10 g q := ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
private theorem tendsto_sqrt_eq_lem (z z' : M.F) (q : ℕ) : dist (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, matrix_linear_mem_lem_226, Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]
variable [Infinite K]
theorem CoreArithmeticNs2430.tendsto_eq_lem_602 :
    Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (c'.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 (c.convexMeasureDef_492 c')) :=
  c.convex_measure_eq_lem_5642 c' ▸ c.tendsto_eq_lem_230 c'
theorem CoreArithmeticNs2430.matrix_linear_ne_zero_lem_422 {p : K × K} (hp : p ≠ 0) : c.convexMeasureDef_492 c' ≤ tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 p) (c'.convex_measure_eq_lem_120 p) := by
  simpa [← c.convex_measure_eq_lem_5642] using (matrix_det_ne_zero_lem_90 (M := M) hp).convex_measure_le_lem_3224 (matrix_linear_eq_lem_994 c p) (matrix_linear_eq_lem_994 c' p)
theorem CoreArithmeticNs2430.matrix_linear_le_lem_1108 {p : K × K} (hp : p ≠ 0) : c.convexMeasureDef_492 c = norm_integral_eq_of_measurable_lem (c.convex_measure_eq_lem_120 p) ^ 2 := by
  simpa [← c.convex_measure_eq_lem_5642] using (matrix_det_ne_zero_lem_90 (M := M) hp).tendsto_abs_eq_lem_6 (matrix_linear_eq_lem_994 c p)
theorem CoreArithmeticNs2430.tendsto_exists_lem_30 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 r) := c.tendsto_exists_lem_38 z
include hg
theorem CoreArithmeticNs2430.matrix_linear_le_lem_578 (q : ℕ) : q * c.convexMeasureDef_492 c' ≤ tensorLiouvilleDef_126 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (c'.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) :=
  c.convex_measure_eq_lem_5642 c' ▸ (convex_measure_eq_of_matrix_det_lem_10 hg q).convex_measure_le_lem_3224 (matrix_linear_eq_lem_12222 hg c q) (matrix_linear_eq_lem_12222 hg c' q)
theorem CoreArithmeticNs2430.convex_measure_le_lem_1336 (q : ℕ) : norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) ^ 2 = q * c.convexMeasureDef_492 c :=
  c.convex_measure_eq_lem_5642 c ▸ ((convex_measure_eq_of_matrix_det_lem_10 hg q).tendsto_abs_eq_lem_6 (matrix_linear_eq_lem_12222 hg c q)).symm
private theorem CoreArithmeticNs2430.sqrt_le_lem_110 (q : ℕ) : norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) = √q * √(c.convexMeasureDef_492 c) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q), ← c.convex_measure_le_lem_1336 hg q, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
private theorem CoreArithmeticNs2430.tendsto_sqrt_exists_lem (q : ℕ) : dist (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (c'.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) ≤ √q * c.matrixDef_626 c' := by
  rw [CoreArithmeticNs2430.matrixDef_626, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [abs_le_lem_16, c.convex_measure_le_lem_1336 hg, c'.convex_measure_le_lem_1336 hg]
  nlinarith [c.matrix_linear_le_lem_578 hg c' q]
theorem CoreArithmeticNs2430.matrix_linear_le_of_tendsto_lem_6 (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 z' (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 r)) :
    c.convex_measure_le_lem_46 g z + r ≤ c.convex_measure_le_lem_46 g (z ⊞₂ z') := by
  refine ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (((c.tendsto_eq_lem_384 hg z).add (ConvexMeasureNs1432.tendsto_prop_lem_24 r)).congr
    fun q => (add_div _ _ _).symm) (c.tendsto_eq_lem_384 hg (z ⊞₂ z')) fun q => ?_
  simp only [matrix_linear_eq_lem_8456, convex_measure_eq_lem_500 _ (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)]
  linarith [c.convex_measure_le_of_matrix_det_lem hg hr q, convex_measure_le_lem_3684 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_428 z q) (convexMeasureDef_684 fun _ => z')]
set_option linter.unusedSectionVars false in
theorem CoreArithmeticNs2430.convex_measure_le_lem_3826 (z : M.F) : c.convex_measure_le_lem_46 g z ≤ tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) := by
  have R := matrix_det_ne_zero_lem_90 (M := M) (p := matrixMatrixDef_62 g) fun h => hg <| by
    simp_all [matrixMatrixDef_62, Prod.ext_iff, Matrix.det_fin_two]
  rw [c.convex_measure_eq_of_matrix_lem_148 (z := z) (by rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 hg, FilteredRingGrading.convex_measure_eq_lem_2104]), convex_measure_eq_lem_500, R.convex_measure_eq_lem_508 (matrix_linear_eq_lem_994 c _)]
  refine c.convex_measure_le_lem_2158 ?_ ?_ ?_ fun a => MatrixLinearNs1896.convex_measure_le_lem_3826 _ hg z <;>
    simp [MatrixLinearNs1896.matrix_linear_eq_lem_1028 hg, FilteredRingGrading.convex_measure_eq_zero_lem_478, tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm,
      R.IsWittSubspaceLePred2, R.top]
theorem CoreArithmeticNs2430.matrix_linear_le_lem_486 (z z' : M.F) :
    (c.convex_measure_le_lem_46 g z - c.convex_measure_le_lem_46 g z') - (c'.convex_measure_le_lem_46 g z - c'.convex_measure_le_lem_46 g z') ≤ dist z z' * c.matrixDef_626 c' := by
  refine ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (((c.tendsto_eq_lem_220 hg z' z).sub (c'.tendsto_eq_lem_220 hg z' z)).congr
    fun q => (sub_div _ _ _).symm) (ConvexMeasureNs1432.tendsto_prop_lem_24 _) fun q => ?_
  have hq := convex_measure_le_lem_486 (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (c'.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
  rw [tendsto_sqrt_eq_lem] at hq
  have := mul_le_mul_of_nonneg_left (c.tendsto_sqrt_exists_lem hg c' q) (by positivity : 0 ≤ √q * dist z z')
  simp only [CoreArithmeticNs2430.convex_measure_eq_lem_368]
  linarith [ConvexMeasureNs1432.convex_measure_eq_lem_7582 q (dist z z') (c.matrixDef_626 c')]
theorem CoreArithmeticNs2430.matrix_linear_le_lem_2242 (z z' : M.F) : c.convex_measure_le_lem_46 g z - c.convex_measure_le_lem_46 g z' ≤ dist z z' * √(c.convexMeasureDef_492 c) := by
  refine ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (c.tendsto_eq_lem_220 hg z' z) (ConvexMeasureNs1432.tendsto_prop_lem_24 _) fun q => ?_
  have h := convex_measure_le_lem_66 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q)
  rw [c.sqrt_le_lem_110 hg, tendsto_sqrt_eq_lem] at h
  simp only [CoreArithmeticNs2430.convex_measure_eq_lem_368, convex_measure_eq_lem_500 _ (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)]
  linarith [ConvexMeasureNs1432.convex_measure_eq_lem_7582 q (dist z z') √(c.convexMeasureDef_492 c)]
set_option linter.unusedSectionVars false in
theorem CoreArithmeticNs2430.matrix_linear_eq_lem_7412 : IsConvexMeasureLePred68 (c.convex_measure_le_lem_46 g) := fun x y t ht => by
  refine ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (u := fun q => (1 - t) * c.convex_measure_eq_lem_368 hg 0 x q + t * c.convex_measure_eq_lem_368 hg 0 y q)
    ((((c.tendsto_eq_lem_384 hg x).const_mul (1 - t)).add ((c.tendsto_eq_lem_384 hg y).const_mul t)).congr fun q => by
      unfold CoreArithmeticNs2430.convex_measure_eq_lem_368; ring)
    (c.tendsto_eq_lem_384 hg (polynomial_rings_eq_lem_2166 x y t)) fun q => ?_
  have h := cont_eq_lem_76 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_428 x q) (convexMeasureDef_428 y q) t ht
  rw [← matrix_linear_eq_lem_8654 x y q ht] at h
  simp only [CoreArithmeticNs2430.convex_measure_eq_lem_368, convex_measure_eq_lem_500 _ (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)]
  linarith
theorem CoreArithmeticNs2430.matrix_linear_le_lem_1874 (z z' : M.F) :
    c.convexMeasureDef_492 c' - √(dist z z' ^ 2 + c.convexMeasureDef_492 c - 2 * (c.convex_measure_le_lem_46 g z' - c.convex_measure_le_lem_46 g z)) * √(c'.convexMeasureDef_492 c') ≤
      c'.convex_measure_le_lem_46 g z' - c'.convex_measure_le_lem_46 g z := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((c.tendsto_eq_lem_220 hg z z').const_mul 2)).sqrt).mul_const _)) (c'.tendsto_eq_lem_220 hg z z') ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := ConvexMeasureNs1432.convex_measure_eq_lem_7652 (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (c'.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
  have e : dist (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) ^ 2 + norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) ^ 2 -
      2 * (tensorLiouvilleDef_126 (convexMeasureDef_428 z' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) =
      q * (dist z z' ^ 2 + c.convexMeasureDef_492 c - 2 * (c.convex_measure_eq_lem_368 hg z z' q / q)) := by
    rw [matrix_linear_mem_lem_226, c.convex_measure_le_lem_1336 hg, CoreArithmeticNs2430.convex_measure_eq_lem_368]; field_simp
  rw [e, Real.sqrt_mul hq'.le, c'.sqrt_le_lem_110 hg, ConvexMeasureNs1432.convex_measure_eq_lem_7582] at key
  rw [le_div_iff₀ hq']
  simp only [CoreArithmeticNs2430.convex_measure_eq_lem_368] at key ⊢
  nlinarith [c.matrix_linear_le_lem_578 hg c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem MatrixLinearNs1896.matrix_linear_le_lem_660 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) (z : M.F) :
    𝔟.convex_measure_le_lem_46 g z - h_step_hyp_22880.convex_measure_le_lem_46 g z ≤ norm_integral_eq_of_measurable_lem z * √(𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - 2 * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56) := by
  refine ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 (((𝔟.tendsto_eq_lem_384 hg z).sub (h_step_hyp_22880.tendsto_eq_lem_384 hg z)).congr
    fun q => (sub_div _ _ _).symm) (ConvexMeasureNs1432.tendsto_prop_lem_24 _) fun q => ?_
  have R := convex_measure_eq_of_matrix_det_lem_10 (M := M) hg q
  have matrix_eq_zero_lem_168 : dist (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) (FilteredRingGrading.propIndicator (h_step_hyp_22880.mvpoly_poly_ideal_eq_zero_lem_10 g q)) ≤
      √q * √(𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - 2 * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [abs_le_lem_16, FilteredRingGrading.integral_eq_lem_300, FilteredRingGrading.integral_eq_lem_300, FilteredRingGrading.convex_measure_eq_lem_1918]
    nlinarith [R.val_eq 𝔟, R.val_eq h_step_hyp_22880, R.convex_measure_le_lem_3798 𝔟 h_step_hyp_22880]
  have hq := convex_measure_le_lem_486 (convexMeasureDef_428 z q) (convexMeasureDef_428 0 q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) (FilteredRingGrading.propIndicator (h_step_hyp_22880.mvpoly_poly_ideal_eq_zero_lem_10 g q))
  rw [show dist (convexMeasureDef_428 z q) (convexMeasureDef_428 (0 : M.F) q) = √q * norm_integral_eq_of_measurable_lem z from tendsto_sqrt_eq_lem z 0 q] at hq
  have := mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (convex_measure_eq_zero_lem_728 z))
  linarith [ConvexMeasureNs1432.convex_measure_eq_lem_7582 q (norm_integral_eq_of_measurable_lem z) √(𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - 2 * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56)]
theorem matrix_linear_le_lem_220 (c : CoreArithmeticNs2430 M) (z : M.F) (R : ℕ) (hz : ConvexMeasureNs836 z R) :
    limUnder cofinite (fun s : K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (s, 1))) ≤ c.matrixDef_630 g z R ∧
      c.matrixDef_630 g z R ≤ tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (-g 0 1, g 0 0)) := by
  rw [← c.matrix_linear_eq_lem_8522 hg hz]
  obtain ⟨r, hr⟩ := c.tendsto_exists_lem_30 z
  have h0 : c.convex_measure_le_lem_46 g 0 = 0 := tendsto_nhds_unique (c.tendsto_eq_lem_384 hg 0) (by simp)
  refine ⟨((tendsto_eq_lem_456 (F := fun p => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 p)) hr).limUnder_eq).trans_le ?_, c.convex_measure_le_lem_3826 hg z⟩
  have := c.matrix_linear_le_of_tendsto_lem_6 hg 0 z hr
  rwa [h0, zero_add, convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_136, FilteredRingGrading.convex_measure_eq_lem_4738, FilteredRingGrading.convex_measure_eq_lem_2798] at this
end WittSubspaceNs806
end ConvexMeasureNs2026
end PlacedTensorLiouville
