module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleLinearRecurrence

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
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 hn', FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) {c c' : ConvexMeasureNs20 M}
include hg

theorem matrix_linear_eq_lem_7520 (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.convexMeasureDef_436 g c' = 𝔟.convexMeasureDef_436 g c :=
  𝔟.convex_measure_eq_lem_4138 hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem convex_measure_eq_lem_4794 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : ConvexMeasureNs20 M) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convexMeasureDef_436 (matrixDef_26 s) c = 𝔟.convexMeasureDef_436 (matrixDef_26 (γ • s)) c := by
  have det : (matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (lin_indep_det_exists_of_matrix_lem _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := convex_measure_eq_lem_1706 γ s
  have zero := (matrix_linear_iff_lem_114 (γ • s) (γ • s)).2 rfl
  have matrix_det_eq_lem_252 : (matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (IsConvexMeasureExistsPred2 s).1 +
      (matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (IsConvexMeasureExistsPred2 s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination matrixDef_26 (γ • s) 0 0 * h₁ + matrixDef_26 (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • matrixDef_26 s 0 := by
    generalize matrixDef_26 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at matrix_det_eq_lem_252
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [IsConvexMeasureExistsPred2, matrixDef_26] using matrix_det_eq_lem_252, by simp [matrixDef_26]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [matrixDef_26], ?_⟩)⟩
      simpa [IsConvexMeasureExistsPred2, matrixDef_26] using eq_neg_of_add_eq_zero_right matrix_det_eq_lem_252
  rw [← 𝔟.convex_measure_eq_lem_4794 (lin_indep_det_exists_of_matrix_lem _) c γ]
  exact ((𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convex_measure_eq_lem_4138 (lin_indep_det_exists_of_matrix_lem s) c det ha c 0 (by simp) (by simp)).symm

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
