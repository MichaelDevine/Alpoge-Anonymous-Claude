module
public import Proofs.PolynomialRings.AbelianHeightsMatrixSumMatrixPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

private lemma core_arithmetic_eq_of_matrix_lem_16 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    (fun j => (((A *ᵥ n) j : ℤ) : ℂ)) =
      A.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (n j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private lemma combinatorics_graph_eq_of_matrix_lem_32 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    (fun j => (((A *ᵥ x) j : ℝ) : ℂ)) =
      A.map (Complex.ofReal : ℝ → ℂ) *ᵥ fun j => (x j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private def matrixDef_522 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun m := (U⁻¹)ᵀ *ᵥ m
  left_inv n := by
    show (U⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ n) = n
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv m := by
    show Uᵀ *ᵥ ((U⁻¹)ᵀ *ᵥ m) = m
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

theorem core_arithmetic_eq_lem_2312 : IsMatrixDetEqPred4 := by
  intro g τ _ U hU α β
  set h_step_hyp_59750 := U.map (Int.cast : ℤ → ℝ) with h_ideal_hyp_70
  set MatrixLinearNs800 := U.map (Int.cast : ℤ → ℂ) with h_det_ne_zero_hyp_60
  have h_step_hyp_58062 : h_step_hyp_59750.map (Complex.ofReal : ℝ → ℂ) = MatrixLinearNs800 := by
    simp [h_ideal_hyp_70, h_det_ne_zero_hyp_60, Matrix.map_map, Function.comp_def]
  have diff_det_eq_of_matrix_lem_6 : IsUnit h_step_hyp_59750.det := by
    have h := hU.map (Int.castRingHom ℝ)
    rw [RingHom.map_det] at h
    exact h
  have hβ : h_step_hyp_59750 *ᵥ (h_step_hyp_59750⁻¹ *ᵥ β) = β := by
    rw [mulVec_mulVec, mul_nonsing_inv h_step_hyp_59750 diff_det_eq_of_matrix_lem_6, one_mulVec]
  unfold matrixSumMatrixDef_32
  conv_rhs => rw [← (matrixDef_522 U hU).tsum_eq]
  congr 1
  funext n
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  have hshift : (fun j => ((((matrixDef_522 U hU) n) j : ℤ) : ℂ) +
      (((h_step_hyp_59750ᵀ *ᵥ α) j : ℝ) : ℂ)) = MatrixLinearNs800ᵀ *ᵥ u := by
    have h1 := core_arithmetic_eq_of_matrix_lem_16 Uᵀ n
    have h2 := combinatorics_graph_eq_of_matrix_lem_32 h_step_hyp_59750ᵀ α
    rw [transpose_map] at h1 h2
    rw [← h_det_ne_zero_hyp_60] at h1
    rw [h_step_hyp_58062] at h2
    change (fun j => (((Uᵀ *ᵥ n) j : ℤ) : ℂ) + (((h_step_hyp_59750ᵀ *ᵥ α) j : ℝ) : ℂ)) = _
    funext j
    rw [congrFun h1 j, congrFun h2 j, ← Pi.add_apply, ← mulVec_add]
    rfl
  have matrixLinearDef_1242 : MatrixLinearNs800 *ᵥ (fun j => (((h_step_hyp_59750⁻¹ *ᵥ β) j : ℝ) : ℂ)) = fun j => (β j : ℂ) := by
    have h3 := combinatorics_graph_eq_of_matrix_lem_32 h_step_hyp_59750 (h_step_hyp_59750⁻¹ *ᵥ β)
    rw [h_step_hyp_58062, hβ] at h3
    exact h3.symm
  have hq : u ⬝ᵥ (MatrixLinearNs800 * τ * MatrixLinearNs800ᵀ) *ᵥ u = (MatrixLinearNs800ᵀ *ᵥ u) ⬝ᵥ τ *ᵥ (MatrixLinearNs800ᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hl : (MatrixLinearNs800ᵀ *ᵥ u) ⬝ᵥ (fun j => (((h_step_hyp_59750⁻¹ *ᵥ β) j : ℝ) : ℂ)) =
      u ⬝ᵥ fun j => (β j : ℂ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, matrixLinearDef_1242]
  rw [hshift, hq, hl]

end Arithmetic2.AbelianHeights
