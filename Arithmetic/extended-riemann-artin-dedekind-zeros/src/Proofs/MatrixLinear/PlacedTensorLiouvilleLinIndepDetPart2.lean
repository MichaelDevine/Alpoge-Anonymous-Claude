module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleLinearRecurrencePart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs2024
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem lin_indep_det_exists_of_matrix_lem (s : OnePoint K) : (matrixDef_26 s).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero

theorem matrix_linear_eq_lem_13718 (c : ConvexMeasureNs20 M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem matrix_linear_ne_zero_lem_238 (c : ConvexMeasureNs20 M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem convex_measure_eq_lem_212 {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.convex_measure_eq_lem_126 a = ((n : ℝ≥0) • x).convex_measure_eq_lem_126 (n * a) := by
  have h0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  ext b
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 h0, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 h0]
  push_cast
  field_simp

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) {c c' : ConvexMeasureNs20 M}
include hg

theorem matrix_linear_eq_lem_7520 (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.convexMeasureDef_436 g c' = 𝔟.convexMeasureDef_436 g c :=
  MatrixLinearNs1896.convex_measure_eq_lem_4138 hg 𝔟 c hg (a := 1) (one_smul _ _).symm c' 0 (by simp [hz]) (by simp [hz'])

omit hg in
theorem convex_measure_eq_lem_4794 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : ConvexMeasureNs20 M) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convexMeasureDef_436 (matrixDef_26 s) c = 𝔟.convexMeasureDef_436 (matrixDef_26 (γ • s)) c := by
  have h_le_hyp_8336 := (γ.isUnit.map Matrix.detMonoidHom).ne_zero
  have hγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two]
  have h1 : -(γ 1 0 * γ 0 1) + γ 0 0 * γ 1 1 ≠ 0 := by rwa [neg_add_eq_sub, mul_comm (γ 1 0)]
  have h2 : -(γ 1 0 * γ 0 1) + γ 1 1 * γ 0 0 ≠ 0 := by
    rwa [neg_add_eq_sub, mul_comm (γ 1 0), mul_comm (γ 1 1)]
  obtain ⟨a, ha⟩ : ∃ a : K,
      matrixDef_26 s 0 = a • (matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 := by
    cases s with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      by_cases h : γ 1 0 = 0
      · have : γ 1 1 ≠ 0 := fun h' => hγ (by simp [h, h'])
        refine ⟨(γ 1 1)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [matrixDef_26, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h, this]
      · refine ⟨-γ 1 0 / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [matrixDef_26, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        linear_combination -(mul_inv_cancel₀ h1)
    | coe k =>
      rw [OnePoint.smul_some_eq_ite]
      by_cases h : γ 1 0 * k + γ 1 1 = 0
      · have ht : γ 1 1 = -(γ 1 0 * k) := by linear_combination h
        have : γ 1 0 ≠ 0 := fun h' => hγ (by simp [ht, h'])
        refine ⟨(γ 1 0)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [matrixDef_26, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ht, this]
      · have hk : k * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
        refine ⟨(γ 1 0 * k + γ 1 1) / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [matrixDef_26, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        exacts [by linear_combination -(mul_inv_cancel₀ h2), by linear_combination k * mul_inv_cancel₀ h2]
  rw [← MatrixLinearNs1896.convex_measure_eq_lem_4794 (lin_indep_det_exists_of_matrix_lem (γ • s)) 𝔟 c γ]
  exact MatrixLinearNs1896.convex_measure_eq_lem_4138 (by rw [Matrix.det_mul]; exact mul_ne_zero (lin_indep_det_exists_of_matrix_lem _) h_le_hyp_8336) _ c (lin_indep_det_exists_of_matrix_lem s) ha c 0
    (by simp) (by simp)

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
