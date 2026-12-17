module
public import Proofs.Matrix.MatrixDetFinsetLe11
public import Proofs.Matrix.MatrixDetFinset17
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace aux_sym_5167.AuxStruct51

open Matrix

private theorem sum_eq_of_matrix_lem_15 {n : Type*} [Fintype n] (U : Matrix n n ℤ) (Y : Matrix n n ℝ) (i j : n) :
    matrixDef_81 U Y i j = ∑ l, (∑ k, (U k i : ℝ) * Y k l) * (U l j : ℝ) := by
  simp [matrixDef_81, mul_apply]

theorem of_matrix_det_lem_48 {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef)
    {U : Matrix n n ℤ} (hU : IsUnit U.det) : (matrixDef_81 U Y).PosDef := by
  have aux_sym_6395 : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) U).symm
  have aux_sym_8036 : (U.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
    rw [aux_sym_6395]
    exact Int.cast_ne_zero.mpr hU.ne_zero
  unfold aux_sym_5167.AuxStruct51.matrixDef_81
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hY.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero aux_sym_8036)

private theorem eq_of_matrix_lem_534 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (Y : Matrix n n ℝ) (a b : n) :
    matrixDef_81 (M * (Equiv.swap a b).permMatrix ℤ) Y a a = matrixDef_81 M Y b b := by
  rw [eq_of_matrix_lem_541, sum_eq_of_matrix_lem_15]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_eq_iff]

theorem matrix_det_exists_lem_2 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ AuxNs4699 (matrixDef_81 U Y) := by
  induction g with
  | zero =>
    refine ⟨1, by simp, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ g ih =>
    obtain ⟨U₁, hU₁, aux_sym_2099⟩ := matrix_det_le_lem_29 hY 0
    have h_step_1081 : (matrixDef_81 U₁ Y).PosDef := of_matrix_det_lem_48 hY hU₁
    obtain ⟨W, hW, h_step_20367⟩ := ih (AuxNs371.matrix_aux h_step_1081)
    have h0 : 0 < matrixDef_81 U₁ Y 0 0 := h_step_1081.diag_pos
    obtain ⟨V, hV, -, h_step_48476, h_step_10972, h_step_26288⟩ := matrix_det_eq_zero_lem_11 h_step_1081.isHermitian.isSymm h0 W hW
    have hUV : matrixDef_81 (U₁ * V) Y = matrixDef_81 V (matrixDef_81 U₁ Y) := eq_of_matrix_lem_541 _ _ _
    have h_step_2773 : (matrixDef_81 V (matrixDef_81 U₁ Y)).PosDef := of_matrix_det_lem_48 h_step_1081 hV
    refine ⟨U₁ * V, by rw [det_mul]; exact hU₁.mul hV, ?_⟩
    rw [hUV]
    refine AuxNs4699.of_matrix_lem_25 h_step_2773.isHermitian.isSymm (h_step_48476 ▸ h0) (h_step_26288 ▸ h_step_20367)
      (fun j => by rw [h_step_48476]; exact h_step_10972 j) ?_
    intro hg
    have hP : IsUnit (U₁ * V * (Equiv.swap (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)).permMatrix ℤ).det := by
      rw [det_mul, det_mul, det_permutation]
      exact (hU₁.mul hV).mul (Units.isUnit _)
    have hswap := aux_sym_2099 _ hP
    rw [eq_of_matrix_lem_534, hUV] at hswap
    have hsym := h_step_2773.isHermitian.isSymm.apply (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)
    have hr := h_step_10972 ⟨0, hg⟩
    have hst : matrix_aux (matrixDef_81 V (matrixDef_81 U₁ Y)) ⟨0, hg⟩ ⟨0, hg⟩ =
        matrixDef_81 V (matrixDef_81 U₁ Y) (Fin.succ ⟨0, hg⟩) (Fin.succ ⟨0, hg⟩) -
          matrixDef_81 V (matrixDef_81 U₁ Y) (Fin.succ ⟨0, hg⟩) 0 * matrixDef_81 V (matrixDef_81 U₁ Y) 0 (Fin.succ ⟨0, hg⟩) /
            matrixDef_81 V (matrixDef_81 U₁ Y) 0 0 := rfl
    rw [hst, h_step_48476]
    rw [hsym] at hst ⊢
    set a := matrixDef_81 U₁ Y 0 0
    set t := matrixDef_81 V (matrixDef_81 U₁ Y) 0 (Fin.succ ⟨0, hg⟩)
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
    have h_step_36891 : t * t / a ≤ a / 4 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith

end aux_sym_5167.AuxStruct51
