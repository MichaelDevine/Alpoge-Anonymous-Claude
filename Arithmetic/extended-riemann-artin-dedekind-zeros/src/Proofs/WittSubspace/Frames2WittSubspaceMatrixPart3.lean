module
public import Proofs.WittSubspace.Frames2WittSubspaceNs242Part2
public import Proofs.WittSubspace.Frames2WittSubspaceEqPart5
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart6
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
namespace WittSubspacePointsNs2
variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_of_matrix_det_lem {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (WittSubspaceNs46 p)}
    (hM : IsUnit M.det) : IsFrame M := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit ((WittVector.constantCoeff : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 diff_det_eq_of_matrix_lem_6)
  unfold IsFrame
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrix_prop_lem {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → WittSubspaceNs46 p} (hd : ∀ r, IsUnit (d r)) :
    IsFrame (Matrix.diagonal d) :=
  witt_subspace_prop_of_matrix_det_lem (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem witt_coeff_eq_lem_22 {v : WittSubspaceNs46 p} (core_arithmetic_eq_lem_15176 : (p : WittSubspaceNs46 p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := core_arithmetic_eq_lem_15176
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem matrix_ne_lem_14 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : core_arithmetic_eq_of_matrix_lem_476 f (m + c) ≤ core_arithmetic_eq_of_matrix_lem_476 f m := by
  unfold core_arithmetic_eq_of_matrix_lem_476
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem matrix_eq_lem_2854 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : WittSubspaceNs46 p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (WittSubspaceNs46 p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → WittSubspaceNs46 p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases h_step_hyp_21018 : l = y
      · subst h_step_hyp_21018; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, h_step_hyp_21018, Ne.symm hl, Ne.symm h_step_hyp_21018]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def matrixDef_586 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (WittSubspaceNs46 p)ˣ) : ρ → WittSubspaceNs46 p :=
  fun r => if r = x then (v : WittSubspaceNs46 p) else if r = y then ((v⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p) else 1

theorem matrix_eq_lem_2898 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (WittSubspaceNs46 p)ˣ) :
    Matrix.diagonal (matrixDef_586 x y v) = Matrix.transvection x y (v : WittSubspaceNs46 p) *
      (Matrix.transvection y x (-((v⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p)) * (Matrix.transvection x y (v : WittSubspaceNs46 p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : WittSubspaceNs46 p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have core_arithmetic_eq_lem_15176 : (v : WittSubspaceNs46 p) * ((v⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, matrixDef_586, Matrix.diagonal_apply]
    by_cases h_step_hyp_15620 : l = x
    · rw [h_step_hyp_15620]; simp [hxy.symm]
    · by_cases h_step_hyp_21018 : l = y
      · rw [h_step_hyp_21018]; simp [hxy, core_arithmetic_eq_lem_15176]
      · simp [Ne.symm h_step_hyp_15620, Ne.symm h_step_hyp_21018]
  · by_cases h_step_hyp_59334 : r = y
    · rw [h_step_hyp_59334]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, matrixDef_586, Matrix.diagonal_apply]
      by_cases h_step_hyp_15620 : l = x
      · rw [h_step_hyp_15620]; simp [hxy.symm]
      · by_cases h_step_hyp_21018 : l = y
        · rw [h_step_hyp_21018]; simp [hxy, hxy.symm]
        · simp [Ne.symm h_step_hyp_15620, Ne.symm h_step_hyp_21018]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ h_step_hyp_59334,
        matrixDef_586, Matrix.diagonal_apply, Matrix.one_apply, hrx, h_step_hyp_59334, ite_false]

end WittSubspacePointsNs2
end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
