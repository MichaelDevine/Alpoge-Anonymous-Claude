module
public import Proofs.MatrixLinear.PolynomialRingsNs260AbsLeMatrix
public import Proofs.CoreArithmetic.PolynomialRingsNs260MatrixMatrix68
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs260

open Matrix

private theorem sum_eq_of_matrix_lem_74 {n : Type*} [Fintype n] (U : Matrix n n ℤ) (Y : Matrix n n ℝ) (i j : n) :
    matrixMatrixDef_88 U Y i j = ∑ l, (∑ k, (U k i : ℝ) * Y k l) * (U l j : ℝ) := by
  simp [matrixMatrixDef_88, mul_apply]

theorem matrix_linear_prop_of_matrix_det_lem_62 {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef)
    {U : Matrix n n ℤ} (hU : IsUnit U.det) : (matrixMatrixDef_88 U Y).PosDef := by
  have diff_det_eq_of_matrix_lem_6 : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) U).symm
  have coeff_ne_zero_of_val_lem : (U.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
    rw [diff_det_eq_of_matrix_lem_6]
    exact Int.cast_ne_zero.mpr hU.ne_zero
  unfold Arithmetic2.PolynomialRingsNs260.matrixMatrixDef_88
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hY.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero coeff_ne_zero_of_val_lem)

private theorem matrix_eq_lem_1768 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (Y : Matrix n n ℝ) (a b : n) :
    matrixMatrixDef_88 (M * (Equiv.swap a b).permMatrix ℤ) Y a a = matrixMatrixDef_88 M Y b b := by
  rw [matrix_linear_eq_of_matrix_lem_824, sum_eq_of_matrix_lem_74]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_eq_iff]

theorem matrix_det_prop_lem {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ MatrixLinearNs1880 (matrixMatrixDef_88 U Y) := by
  induction g with
  | zero =>
    refine ⟨1, by simp, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ g ih =>
    obtain ⟨U₁, hU₁, artin_galois_exists_of_submodule_matrix_lem⟩ := matrix_det_le_lem_40 hY 0
    have h_eq_hyp_166 : (matrixMatrixDef_88 U₁ Y).PosDef := matrix_linear_prop_of_matrix_det_lem_62 hY hU₁
    obtain ⟨W, hW, h_step_hyp_22992⟩ := ih (TorusFourierNs2.matrixSumMatrixDef_4 h_eq_hyp_166)
    have h0 : 0 < matrixMatrixDef_88 U₁ Y 0 0 := h_eq_hyp_166.diag_pos
    obtain ⟨V, hV, -, h_step_hyp_54744, h_step_hyp_12432, h_step_hyp_29748⟩ := matrix_det_abs_eq_zero_lem_2 h_eq_hyp_166.isHermitian.isSymm h0 W hW
    have hUV : matrixMatrixDef_88 (U₁ * V) Y = matrixMatrixDef_88 V (matrixMatrixDef_88 U₁ Y) := matrix_linear_eq_of_matrix_lem_824 _ _ _
    have h_eq_hyp_428 : (matrixMatrixDef_88 V (matrixMatrixDef_88 U₁ Y)).PosDef := matrix_linear_prop_of_matrix_det_lem_62 h_eq_hyp_166 hV
    refine ⟨U₁ * V, by rw [det_mul]; exact hU₁.mul hV, ?_⟩
    rw [hUV]
    refine MatrixLinearNs1880.matrix_linear_prop_of_matrix_abs_lem h_eq_hyp_428.isHermitian.isSymm (h_step_hyp_54744 ▸ h0) (h_step_hyp_29748 ▸ h_step_hyp_22992)
      (fun j => by rw [h_step_hyp_54744]; exact h_step_hyp_12432 j) ?_
    intro hg
    have hP : IsUnit (U₁ * V * (Equiv.swap (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)).permMatrix ℤ).det := by
      rw [det_mul, det_mul, det_permutation]
      exact (hU₁.mul hV).mul (Units.isUnit _)
    have hswap := artin_galois_exists_of_submodule_matrix_lem _ hP
    rw [matrix_eq_lem_1768, hUV] at hswap
    have hsym := h_eq_hyp_428.isHermitian.isSymm.apply (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)
    have hr := h_step_hyp_12432 ⟨0, hg⟩
    have hst : matrixSumMatrixDef_4 (matrixMatrixDef_88 V (matrixMatrixDef_88 U₁ Y)) ⟨0, hg⟩ ⟨0, hg⟩ =
        matrixMatrixDef_88 V (matrixMatrixDef_88 U₁ Y) (Fin.succ ⟨0, hg⟩) (Fin.succ ⟨0, hg⟩) -
          matrixMatrixDef_88 V (matrixMatrixDef_88 U₁ Y) (Fin.succ ⟨0, hg⟩) 0 * matrixMatrixDef_88 V (matrixMatrixDef_88 U₁ Y) 0 (Fin.succ ⟨0, hg⟩) /
            matrixMatrixDef_88 V (matrixMatrixDef_88 U₁ Y) 0 0 := rfl
    rw [hst, h_step_hyp_54744]
    rw [hsym] at hst ⊢
    set a := matrixMatrixDef_88 U₁ Y 0 0
    set t := matrixMatrixDef_88 V (matrixMatrixDef_88 U₁ Y) 0 (Fin.succ ⟨0, hg⟩)
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
    have h_ne_hyp_304 : t * t / a ≤ a / 4 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith

end Arithmetic2.PolynomialRingsNs260
