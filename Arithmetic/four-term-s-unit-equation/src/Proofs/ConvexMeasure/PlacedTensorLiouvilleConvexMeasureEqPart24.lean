module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrable
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixCoeffMatrix

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_4880 {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    polynomial_rings_eq_lem_2166 (convexMeasureDef_684 x) (convexMeasureDef_684 y) t = convexMeasureDef_684 fun j => polynomial_rings_eq_lem_2166 (x j) (y j) t := by
  simp only [convex_measure_eq_lem_7098 _ _ ht, convex_measure_eq_lem_344, convex_measure_eq_lem_5040]

theorem convex_measure_ne_zero_lem_158 (z : M.F) (a : ℝ) (q : ℕ) : convexMeasureDef_428 (z.convex_measure_eq_lem_126 a) q = (convexMeasureDef_428 z q).convex_measure_eq_lem_126 a := by
  ext1
  funext b
  simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, convex_measure_eq_lem_6914, sub_right_comm]

namespace MatrixLinearNs1896
variable (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K}

theorem convex_measure_eq_of_det_lem_4 (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrixMatrixDef_154 g (z.convex_measure_eq_lem_126 a) q = 𝔟.matrixMatrixDef_154 g z q + a * 𝔟.artinGaloisDef_56 * q := by
  rw [matrixMatrixDef_154, matrixMatrixDef_154, convex_measure_ne_zero_lem_158, FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_3758, ConvexMeasureNs826.convex_measure_eq_lem_1920, 𝔟.convex_measure_eq_lem_3672 hg]
  ring

theorem convex_measure_eq_of_det_lem_10 (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrixMatrixDef_154 g z q = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z * q := by
  rw [matrixMatrixDef_154, convex_measure_eq_of_matrix_det_lem_18 S hg, convex_measure_eq_lem_958, convexMeasureDef_428, convexMeasureDef_428, sum_eq_lem_264, sum_eq_lem_264, ← Finset.sum_sub_distrib]
  simp [FilteredRingGrading.convex_measure_eq_lem_1172, convex_measure_eq_lem_500 z, mul_comm]

theorem convex_measure_le_lem_656 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.integrableMatrixMatrixDef g q z a ≤ 𝔟.integrableMatrixMatrixDef g q z' a :=
  ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_inf_left _ (convex_measure_le_lem_480 fun _ => h _))

theorem convex_measure_le_lem_4020 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrixMatrixDef_154 g z q ≤ 𝔟.matrixMatrixDef_154 g z' q := by
  rw [← sub_nonneg, integral_eq_of_matrix_lem_2]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.convex_measure_le_lem_656 q h a)

theorem convex_measure_le_lem_3918 (h_eq_hyp_258 : h_step_hyp_22880 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    h_step_hyp_22880.matrixMatrixDef_154 g z' q - h_step_hyp_22880.matrixMatrixDef_154 g z q ≤ 𝔟.matrixMatrixDef_154 g z' q - 𝔟.matrixMatrixDef_154 g z q := by
  rw [integral_eq_of_matrix_lem_2, integral_eq_of_matrix_lem_2]
  refine integral_mono (h_step_hyp_22880.integrable_eq_of_matrix_lem g q z' z) (𝔟.integrable_eq_of_matrix_lem g q z' z) fun a => ?_
  have le := ConvexMeasureNs2062.convex_measure_le_lem_2076 (inf_le_inf_left (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) ((convex_measure_le_lem_480 fun _ => h _ :
    (convexMeasureDef_428 z q).step a ≤ (convexMeasureDef_428 z' q).step a))) (h_step_hyp_22880.mvpoly_poly_ideal_eq_zero_lem_10 g q)
  simp only [ConvexMeasureNs2062.rel, inf_right_comm _ _ (h_step_hyp_22880.mvpoly_poly_ideal_eq_zero_lem_10 g q), inf_eq_right.2 (matrix_det_tendsto_ne_zero_lem h_eq_hyp_258 g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem convex_measure_eq_of_matrix_det_lem_8 {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrixMatrixDef_154 g' z q = 𝔟.matrixMatrixDef_154 g z q := by
  have step : ∀ (y : M.F) b, 𝔟.integrableMatrixMatrixDef g' q y b = 𝔟.integrableMatrixMatrixDef g q y b := fun y b =>
    𝔟.matrix_linear_eq_of_matrix_det_lem_142 hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [integral_eq_of_matrix_lem, step]

theorem convex_measure_prop_lem_486 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrixMatrixDef_154 g (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z) q = 𝔟.matrixMatrixDef_154 g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).integrableMatrixMatrixDef g q (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) b = 𝔟.integrableMatrixMatrixDef g q y b := fun y b =>
    𝔟.matrix_linear_prop_lem_1738 φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ 0 := (FilteredRingGrading.convex_measure_eq_lem_3900 _ _ _ 0).symm
  simp only [integral_eq_of_matrix_lem, zero, step]

theorem convex_measure_prop_of_sum_lem_36 (Λ : ConvexMeasureNs412 K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).integrableMatrixMatrixDef (matrixDef_26 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.integrableMatrixMatrixDef (matrixDef_26 (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [integrableMatrixMatrixDef, matrix_linear_eq_of_sum_lem_40]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem convex_measure_eq_lem_802 (Λ : ConvexMeasureNs412 K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrixMatrixDef_154 (matrixDef_26 s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrixMatrixDef_154 (matrixDef_26 (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrable_eq_of_matrix_lem (matrixDef_26 (Λ.up 1 s)) m z 0
  rw [integral_eq_of_matrix_lem, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 (X := M.F) (Λ.q : ℝ≥0)]
  simp only [convex_measure_prop_of_sum_lem_36, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.integrableMatrixMatrixDef (matrixDef_26 (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.integrableMatrixMatrixDef (matrixDef_26 (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.integrableMatrixMatrixDef (matrixDef_26 (Λ.up 1 s)) m z a - 𝔟.integrableMatrixMatrixDef (matrixDef_26 (Λ.up 1 s)) m 0 a,
    ← integral_eq_of_matrix_lem]
  simp

theorem convex_measure_eq_of_matrix_det_lem_28 {N : ConvexMeasureNs826.{0} K} {𝔠 : MatrixLinearNs1896 N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrixMatrixDef_154 g' z' q = 𝔟.matrixMatrixDef_154 g z q + m * q) :
    𝔠.convex_measure_le_lem_46 g' z' = 𝔟.convex_measure_le_lem_46 g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_eq_lem_204 hg' z') (((𝔟.tendsto_eq_lem_204 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem convex_measure_le_lem_2882 : 𝔟.artinGaloisDef_56 ≤ M.mass_2 := by
  rw [← 𝔟.convex_measure_ne_zero_lem_90 (p := (1, 0)) (by simp)]
  exact ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
