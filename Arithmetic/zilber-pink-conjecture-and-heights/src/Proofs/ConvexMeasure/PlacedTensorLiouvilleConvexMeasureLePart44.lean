module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixCoeffMatrixPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem convex_measure_le_lem_4050 {ι : Type} [Fintype ι] {J J' X X' : M.Sub ι} (matrix_eq_zero_lem_168 : J' ≤ J) (hX : X ≤ X') :
    ConvexMeasureNs826.matrixLinearDef_900 (J' ⊓ X') - ConvexMeasureNs826.matrixLinearDef_900 (J' ⊓ X) ≤ ConvexMeasureNs826.matrixLinearDef_900 (J ⊓ X') - ConvexMeasureNs826.matrixLinearDef_900 (J ⊓ X) := by
  have hm := ConvexMeasureNs826.convex_measure_eq_lem_6674 (J ⊓ X) (J' ⊓ X')
  rw [inf_inf_inf_comm, inf_eq_right.2 matrix_eq_zero_lem_168, inf_eq_left.2 hX] at hm
  linarith [ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (sup_le (inf_le_inf_left J hX) (inf_le_inf_right X' matrix_eq_zero_lem_168))]

theorem convex_measure_eq_lem_4880 {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    polynomial_rings_eq_lem_2166 (convexMeasureDef_684 x) (convexMeasureDef_684 y) t = convexMeasureDef_684 fun j => polynomial_rings_eq_lem_2166 (x j) (y j) t := by
  have hD (u v : J → M.F) : dist (convexMeasureDef_684 u) (convexMeasureDef_684 v) = √(∑ j, dist (u j) (v j) ^ 2) := by
    rw [← sum_eq_lem_1996, Real.sqrt_sq dist_nonneg]
  refine (convex_measure_eq_lem_4812 ht (le_of_eq ?_) (le_of_eq ?_)).symm <;>
    simp only [hD, convex_measure_mem_lem_296 _ _ ht, convex_measure_eq_lem_434 _ _ ht, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1, Real.sqrt_sq (sub_nonneg.2 ht.2)]

theorem convex_measure_ne_zero_lem_158 (z : M.F) (a : ℝ) (q : ℕ) : convexMeasureDef_428 (z.convex_measure_eq_lem_126 a) q = (convexMeasureDef_428 z q).convex_measure_eq_lem_126 a :=
  FilteredRingGrading.ext (funext fun b => by simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, convex_measure_eq_lem_6914, sub_right_comm])

namespace MatrixLinearNs1896
variable (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K}

theorem convex_measure_eq_of_det_lem_4 (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrixMatrixDef_154 g (z.convex_measure_eq_lem_126 a) q = 𝔟.matrixMatrixDef_154 g z q + a * 𝔟.artinGaloisDef_56 * q := by
  simp only [matrixMatrixDef_154, convex_measure_ne_zero_lem_158, FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_3758, ConvexMeasureNs826.convex_measure_eq_lem_1920, 𝔟.convex_measure_eq_lem_3672 hg]
  ring

theorem convex_measure_eq_of_det_lem_10 (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrixMatrixDef_154 g z q = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z * q := by
  simp [matrixMatrixDef_154, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 S hg, convex_measure_eq_lem_958, convexMeasureDef_428, sum_eq_lem_264, ← Finset.sum_sub_distrib, FilteredRingGrading.convex_measure_eq_lem_1172,
    convex_measure_eq_lem_500 z]
  ring

theorem convex_measure_le_lem_656 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.integrableMatrixMatrixDef g q z a ≤ 𝔟.integrableMatrixMatrixDef g q z' a :=
  ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_inf_left _ (convex_measure_le_lem_480 fun _ => h _))

theorem convex_measure_le_lem_4020 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrixMatrixDef_154 g z q ≤ 𝔟.matrixMatrixDef_154 g z' q := by
  rw [← sub_nonneg, integral_eq_of_matrix_lem_2]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.convex_measure_le_lem_656 q h a)

theorem convex_measure_le_lem_3918 (h_eq_hyp_258 : h_step_hyp_22880 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    h_step_hyp_22880.matrixMatrixDef_154 g z' q - h_step_hyp_22880.matrixMatrixDef_154 g z q ≤ 𝔟.matrixMatrixDef_154 g z' q - 𝔟.matrixMatrixDef_154 g z q := by
  rw [integral_eq_of_matrix_lem_2, integral_eq_of_matrix_lem_2]
  exact integral_mono (integrable_eq_of_matrix_lem ..) (integrable_eq_of_matrix_lem ..) fun a =>
    convex_measure_le_lem_4050 (MatrixLinearNs1896.matrix_det_tendsto_ne_zero_lem h_eq_hyp_258 g q) (convex_measure_le_lem_480 fun _ => h _)

theorem convex_measure_eq_of_matrix_det_lem_8 {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrixMatrixDef_154 g' z q = 𝔟.matrixMatrixDef_154 g z q := by
  have hX (w : M.F) (b : ℝ) : Monotone fun i : ℕ => w.step (b - i) := fun i j hij =>
    w.anti (by gcongr)
  simp only [integral_eq_of_matrix_lem, integrableMatrixMatrixDef, 𝔟.matrix_linear_eq_of_matrix_det_lem_142 hg hg' h q (hX _ _)]

theorem convex_measure_prop_lem_486 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrixMatrixDef_154 g (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z) q = 𝔟.matrixMatrixDef_154 g z q := by
  rw [← sub_zero ((𝔟.hom φ).matrixMatrixDef_154 g _ q), ← (𝔟.hom φ).matrix_integral_eq_zero_lem g q, ← ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ hφ,
    integral_eq_of_matrix_lem_2, integral_eq_of_matrix_lem]
  congr 1 with b
  exact congrArg₂ _ (𝔟.matrix_linear_prop_lem_1738 φ hφ g q _) (𝔟.matrix_linear_prop_lem_1738 φ hφ g q _)

theorem convex_measure_prop_of_sum_lem_36 (Λ : ConvexMeasureNs412 K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).integrableMatrixMatrixDef (matrixDef_26 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.integrableMatrixMatrixDef (matrixDef_26 (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  simp only [integrableMatrixMatrixDef, 𝔟.matrix_linear_eq_of_sum_lem_40 Λ s m, FilteredRingGrading.convex_measure_eq_lem_7182 (mod_cast hq : (Λ.q : ℝ≥0) ≠ 0)]
  congr! 4 with r j
  push_cast
  field_simp
  ring

theorem convex_measure_eq_lem_802 (Λ : ConvexMeasureNs412 K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrixMatrixDef_154 (matrixDef_26 s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrixMatrixDef_154 (matrixDef_26 (Λ.up 1 s)) z m) := by
  set g' := matrixDef_26 (Λ.up 1 s)
  set F : ℝ → ℝ := fun b => 𝔟.integrableMatrixMatrixDef g' m z b - 𝔟.integrableMatrixMatrixDef g' m 0 b
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hF : Integrable F := 𝔟.integrable_eq_of_matrix_lem g' m z 0
  have key : ∀ a, (𝔟.pull Λ).integrableMatrixMatrixDef (matrixDef_26 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a -
      (𝔟.pull Λ).integrableMatrixMatrixDef (matrixDef_26 s) (Λ.q * m) 0 a = ∑ r : Fin Λ.q, F ((a - (r : ℕ)) / Λ.q) := fun a => by
    simpa [F, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2] using congrArg₂ (· - ·) (𝔟.convex_measure_prop_of_sum_lem_36 Λ s m z a) (𝔟.convex_measure_prop_of_sum_lem_36 Λ s m 0 a)
  have hr : ∀ r : ℝ, ∫ a, F ((a - r) / Λ.q) = Λ.q * ∫ b, F b := fun r => by
    rw [integral_sub_right_eq_self (fun a => F (a / Λ.q)) r, Measure.integral_comp_div F, abs_of_pos hq,
      smul_eq_mul]
  rw [integral_eq_of_matrix_lem, integral_eq_of_matrix_lem]
  simp_rw [key]
  rw [integral_finsetSum _ fun r _ => (hF.comp_div hq.ne').comp_sub_right _]
  simp [hr, F]

theorem convex_measure_eq_of_matrix_det_lem_28 {N : ConvexMeasureNs826.{0} K} {𝔠 : MatrixLinearNs1896 N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrixMatrixDef_154 g' z' q = 𝔟.matrixMatrixDef_154 g z q + m * q) :
    𝔠.convex_measure_le_lem_46 g' z' = 𝔟.convex_measure_le_lem_46 g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_eq_lem_204 hg' z') (((𝔟.tendsto_eq_lem_204 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with q hq
  rw [h q, add_div, mul_div_cancel_right₀ _ (mod_cast hq)]

theorem convex_measure_le_lem_2882 : 𝔟.artinGaloisDef_56 ≤ M.mass_2 := by
  simpa [ConvexMeasureNs826.card_eq_lem_38, 𝔟.convex_measure_eq_lem_3672 (g := (1 : Matrix (Fin 2) (Fin 2) K)) (by simp)] using
                                         ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_top : 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 1 1 ≤ ⊤)

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
