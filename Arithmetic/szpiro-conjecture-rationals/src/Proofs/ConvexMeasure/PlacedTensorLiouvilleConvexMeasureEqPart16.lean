module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M)

theorem convex_measure_eq_lem_4690 (y : M.F) : ConvexMeasureNs1122 c.z c.z' (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) := (c.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 fun _ => c.convex_measure_eq_lem_4312 _

theorem convex_measure_eq_lem_3264 (y : M.F) : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') :=
  (c.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.box c.matrix_linear_eq_lem_3368 (convex_measure_eq_lem_4690 c y) (convex_measure_eq_lem_1828 (swap c).matrix_linear_eq_lem_3368).symm)

theorem core_arithmetic_prop_lem_1526 {y : M.F} {S : ℕ} (hy : ConvexMeasureNs836 y S) : ConvexMeasureNs836 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) S :=
  ⟨fun a => congrArg (c.convexMeasureDef_810 Unit) (hy.1 a), (congrArg (c.convexMeasureDef_810 Unit) hy.2.1).trans (c.convex_measure_eq_lem_4608 _),
    (congrArg (c.convexMeasureDef_810 Unit) hy.2.2).trans (c.matrix_le_lem_14 _)⟩

private theorem convex_measure_prop_lem_894 {U : M.Sub Unit} (hU : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' U) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (abs_le_lem_6 𝔟 g c ⊓ U) ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convexMeasureDef_436 g c ⊓ U) := by
  rw [← (swap c).convex_measure_eq_lem_7348, matrix_linear_eq_of_matrix_lem_126]
  refine ConvexMeasureNs826.core_arithmetic_le_lem_1328 (le_inf ((swap c).mono_eq_lem_50 _ inf_le_left) ?_)
  exact ((swap c).mono_eq_lem_50 _ inf_le_right).trans ((swap c).convex_measure_eq_lem_7164 (matrix_linear_iff_lem_330.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem convex_measure_eq_lem_5180 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) - ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n (N + 1)) = 𝔟.artinGaloisDef_56 := by
  rw [← matrix_linear_eq_lem_5562 𝔟 hg c, ← matrix_linear_eq_lem_8474 𝔟 hg h₀ h₁, matrix_linear_eq_lem_958 (det_iff_lem_12 _ _), coeffSumDef_2, inf_assoc,
    inf_eq_right.2 (matrix_linear_le_lem_844 (matrix_linear_eq_lem_5722 _) _ _), coeffSumDef_2]

private theorem convex_measure_eq_lem_728 (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) - ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n (N + D)) = D * 𝔟.artinGaloisDef_56 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := convex_measure_eq_lem_5180 hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem convex_measure_prop_lem_976 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g n L ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N) -
        ConvexMeasureNs826.matrixLinearDef_900 (M := M) (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g n L ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convexMeasureDef_436 g c ⊓ matrix_linear_le_lem_32 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') (L - N)) := by
  have abs_exists_lem_108 := matrix_linear_eq_lem_958 (S := coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g n L ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (matrix_linear_le_lem_844 (matrix_linear_eq_lem_5722 _) _ _)] at abs_exists_lem_108
  rw [← abs_exists_lem_108]
  refine (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (le_inf ?_ ?_)).trans (convex_measure_prop_lem_894 𝔟 c (convex_measure_eq_lem_3264 c y _))
  · exact (matrix_linear_iff_lem_1124 (inf_le_inf_right _ inf_le_left)).trans (matrix_linear_eq_lem_8474 𝔟 hg h₀ h₁).le
  · refine matrix_linear_iff_lem_1138 fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (matrix_linear_iff_lem_970 inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := FilteredRingGrading.convex_measure_le_lem_2472 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact matrix_linear_le_lem_818 box (matrix_linear_iff_lem_482.2 ⟨submodule_mem_lem_436 (matrix_linear_mem_lem_464.1 hx.1.2 i) (matrix_linear_mem_lem_464.1 hx.2 i), matrix_linear_ne_lem_130 c _ _⟩)

omit hg in
private theorem convex_measure_le_lem_1226 {y y' : M.F} {S S' : ℕ} (hy : ConvexMeasureNs836 y S) (hy' : ConvexMeasureNs836 y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : coreArithmeticDef_804 (matrix_linear_le_lem_32 y) n N ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 y') n N' := matrix_linear_le_lem_1770 fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [matrix_linear_eq_lem_12420 hy hi]; exact bot_le
  · rw [matrix_linear_lt_lem_64 hy' (by omega)]; exact le_top

theorem convex_measure_le_lem_764 {y : M.F} {S : ℕ} (hy : ConvexMeasureNs836 y S) :
    𝔟.convex_measure_le_lem_46 g y - 𝔟.convex_measure_le_lem_46 g c.z ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g (2 * L) L ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) (2 * L) (L - D + i))
  have first : F 0 = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g (2 * L) L) :=
    congrArg ConvexMeasureNs826.matrixLinearDef_900 (inf_eq_left.2 ((det_iff_lem_12 _ _).trans (convex_measure_le_lem_1226 hy c.int (by omega))))
  have last : F (2 * D) = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, coeffSumDef_2]
    rw [inf_assoc, inf_eq_right.2 (convex_measure_le_lem_1226 c.int hy (by omega))]
  have polynomialRingsDef_610 : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convexMeasureDef_436 g c ⊓ (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [matrix_linear_le_lem_1516 _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact convex_measure_prop_lem_976 hg 𝔟 c y (by omega) (by omega)
  have steps := convex_measure_eq_lem_728 hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := ConvexMeasureNs836.sum_mem_lem_1380 (hD ▸ (core_arithmetic_prop_lem_1526 c hy).box c.convex_measure_eq_lem_2568) (𝔟.convexMeasureDef_436 g c)
  rw [matrix_eq_of_det_lem_4 hg] at total
  rw [𝔟.matrix_linear_eq_lem_8522 hg (hy.mono (R' := L) (by omega)), 𝔟.matrix_linear_eq_lem_8522 hg (c.int.mono (R' := L) (by omega)),
    MatrixLinearNs1896.matrixDef_630, MatrixLinearNs1896.matrixDef_630, matrix_linear_eq_lem_5870, matrix_linear_eq_lem_5870]
  simp only [coeffSumDef_2] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem convex_measure_le_lem_1922 (y y' : M.F) : 𝔟.convex_measure_le_lem_46 g y - 𝔟.convex_measure_le_lem_46 g y' ≤ √𝔟.artinGaloisDef_56 * dist y y' := by
  have hr : 0 ≤ 𝔟.artinGaloisDef_56 := matrix_linear_eq_lem_5562 𝔟 hg ⟨0, 0, 0, convex_measure_eq_lem_2852 0, ConvexMeasureNs836.mvpoly_poly_eq_lem_20⟩ ▸ ConvexMeasureNs826.matrix_le_lem_220 _
  refine le_of_tendsto ((𝔟.tendsto_eq_lem_384 hg y).sub (𝔟.tendsto_eq_lem_384 hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) * dist (convexMeasureDef_428 y q) (convexMeasureDef_428 y' q) = √𝔟.artinGaloisDef_56 * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (convex_measure_eq_zero_lem_728 _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, FilteredRingGrading.integral_eq_lem_300, ConvexMeasureNs826.convex_measure_eq_lem_1920, 𝔟.convex_measure_eq_lem_3672 hg, matrix_linear_mem_lem_226, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (convexMeasureDef_428 y' q)]
  exact convex_measure_le_lem_66 _ _ _

private theorem cont_integrable_eq_lem_2 : Continuous (𝔟.convex_measure_le_lem_46 g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.artinGaloisDef_56 fun y y' => sub_le_iff_le_add'.1 (convex_measure_le_lem_1922 hg 𝔟 y y')).continuous

private theorem integrable_eq_lem_230 (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.convex_measure_le_lem_46 g ((x.convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.matrix_linear_le_lem_8 hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem convex_measure_prop_lem_1510 (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ConvexMeasureNs836 (((y.convex_measure_le_lem_8 A).convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.convex_measure_le_lem_8 A).convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos).step m = (y.convex_measure_le_lem_8 A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, FilteredRingGrading.convex_measure_le_lem_2954, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, FilteredRingGrading.convex_measure_le_lem_2954, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem convex_measure_eq_lem_388 (y : M.F) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') =
    (MatrixLinearNs1896.const (𝔟.convexMeasureDef_436 g c)).convex_measure_le_lem_46 g (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) + tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) c.z' := by
  rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 hg]
  exact ConvexMeasureNs1122.convex_measure_le_lem_3684 (swap c).matrix_linear_eq_lem_3368 (convex_measure_eq_lem_4690 c y).symm (ConvexMeasureNs1122.symm (convex_measure_eq_zero_lem_156 𝔟 g c))

private theorem convex_measure_le_lem_518 (y : M.F) (A : ℕ) :
    𝔟.convex_measure_le_lem_46 g (y.convex_measure_le_lem_8 A) - 𝔟.convex_measure_le_lem_46 g c.z ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (y.convex_measure_le_lem_8 A) ⊞₂ c.z') := by
  have int := integrable_eq_lem_230 hg (MatrixLinearNs1896.const (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (y.convex_measure_le_lem_8 A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (integrable_eq_lem_230 hg 𝔟 (y.convex_measure_le_lem_8 A))
    (int.add (intervalIntegrable_const (c := tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) c.z' + 𝔟.convex_measure_le_lem_46 g c.z))) fun θ hθ => by
      have := convex_measure_le_lem_764 hg 𝔟 c (convex_measure_prop_lem_1510 y A hθ)
      rw [convex_measure_eq_lem_388 hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← MatrixLinearNs1896.integral_eq_lem_246 hg,
    ← MatrixLinearNs1896.integral_eq_lem_246 hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [convex_measure_eq_lem_388 hg]
  linarith

theorem convex_measure_le_lem_3764 (y : M.F) :
    𝔟.convex_measure_le_lem_46 g y - 𝔟.convex_measure_le_lem_46 g c.z ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.convex_measure_le_lem_8 A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using FilteredRingGrading.tendsto_abs_integral_eq_lem_2 y)
  have matrixLinearDef_1292 : Continuous c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 :=
    (FilteredRingGrading.convex_measure_eq_lem_5148 _ (c.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 Unit) (c.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_4392 Unit)).continuous
  have right : Continuous fun y => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') :=
    cont_eq_lem_206.comp (continuous_const.prodMk (convex_measure_le_of_cont_lem_2.comp (matrixLinearDef_1292.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((cont_integrable_eq_lem_2 hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (convex_measure_le_lem_518 hg 𝔟 c y)

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
