module
public import Proofs.AbelianHeights.MatrixLinearNs326MatrixLinearNs724

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open Function Matrix

namespace MatrixLinearNs724

variable {F : Type} [Field F] {κ : Type} {n : ℕ}

def matrixDetDef_22 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → F) j (I i)

theorem det_eq_lem_224 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) :
    (matrixDetDef_22 z y I).det = matrixDetDef_16 z y I :=
  rfl

omit [Field F] in
theorem matrix_linear_eq_lem_1690 [CommRing F] [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (i : Fin (n + 1)) (l : κ) :
    (matrixDetDef_22 z y I).updateCol i (fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) =
      matrixDetDef_22 z y (update I i l) := by
  ext j i'
  rw [Matrix.updateCol_apply]
  by_cases h : i' = i
  · subst h
    simp [matrixDetDef_22]
  · simp [matrixDetDef_22, h]

theorem matrix_linear_eq_lem_7878 [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ)
    (l : κ) (i : Fin (n + 1)) :
    ((matrixDetDef_22 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) i =
      matrixDetDef_16 z y (update I i l) / matrixDetDef_16 z y I := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, matrix_linear_eq_lem_1690, det_eq_lem_224, det_eq_lem_224, Ring.inverse_eq_inv',
    smul_eq_mul, div_eq_inv_mul]

theorem matrix_linear_eq_lem_1914 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (σ : Equiv.Perm (Fin (n + 1))) :
    matrixDetDef_16 z y (I ∘ σ) = Equiv.Perm.sign σ * matrixDetDef_16 z y I :=
  Matrix.det_permute' σ (matrixDetDef_22 z y I)

theorem matrix_linear_ne_zero_lem_376 [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (b : κ) (hp : matrixDetDef_16 z y ≠ 0)
    (hb : z b ≠ 0) : ∃ I : Fin (n + 1) → κ, I 0 = b ∧ matrixDetDef_16 z y I ≠ 0 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hp
  replace hI : matrixDetDef_16 z y I ≠ 0 := hI
  set M := matrixDetDef_22 z y I
  set u := M⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.det := (isUnit_iff_ne_zero).mpr hI
  have hu : u ≠ 0 := by
    intro h0
    have h_det_hyp_42 : M *ᵥ u = fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M diff_det_eq_of_matrix_lem_6, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h_det_hyp_42
    exact hb (by simpa using (congrFun h_det_hyp_42 0).symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : matrixDetDef_16 z y (update I j b) ≠ 0 := by
    intro h0
    apply hj
    simp only [u, M, matrix_linear_eq_lem_7878 z y I, h0, zero_div, Pi.zero_apply]
  refine ⟨update I j b ∘ Equiv.swap 0 j, by simp, ?_⟩
  rw [matrix_linear_eq_lem_1914]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with h | h <;> simp [h, hj']

theorem matrix_det_eq_lem_292 (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hM : M.det ≠ 0) :
    (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det * M.det = M 0 0 := by
  set A := M⁻¹.updateRow 0 (Pi.single 0 1)
  have h_mem_hyp_2498 : A * M = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0) := by
    ext j i
    cases j using Fin.cases with
    | zero => simp [A, Matrix.mul_apply, Pi.single_apply]
    | succ j =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero j), Matrix.mul_apply]
      simp only [A, Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul M ((isUnit_iff_ne_zero).mpr hM)]
  have hA : A.det = (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, Fin.succ_ne_zero, Matrix.submatrix]
  have hB : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0)).det = M 0 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h1 : (Matrix.of fun i j : Fin n => if i = j then (1 : F) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp [Matrix.one_apply, Fin.succ_ne_zero, Matrix.submatrix, h1]
  rw [← hA, ← Matrix.det_mul, h_mem_hyp_2498, hB]

end MatrixLinearNs724

open MatrixLinearNs724

theorem MatrixLinearNs66 : MatrixLinearNs724 := by
  intro F _ v r n z y b hp hb
  obtain ⟨I₁, h_step_hyp_28028, hI₁⟩ := matrix_linear_ne_zero_lem_376 z y b hp hb
  have : Nonempty {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} := ⟨⟨I₁, h_step_hyp_28028⟩⟩
  obtain ⟨⟨I, h_le_hyp_2164⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} => v (matrixDetDef_16 z y J)
  have hpos : 0 < v (matrixDetDef_16 z y I) :=
    (v.pos hI₁).trans_le (hmax ⟨I₁, h_step_hyp_28028⟩)
  have hI : matrixDetDef_16 z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (matrixDetDef_22 z y I)⁻¹ j.succ k.succ, fun j => (matrixDetDef_22 z y I)⁻¹ j.succ 0, fun j l => ?_, ?_⟩
  · have artin_galois_le_lem_3434 : ∑ k, (Matrix.of fun j k : Fin n => (matrixDetDef_22 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (matrixDetDef_22 z y I)⁻¹ j.succ 0 * z l =
        ((matrixDetDef_22 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [artin_galois_le_lem_3434, matrix_linear_eq_lem_7878 z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, h_le_hyp_2164]⟩
  · have diff_det_eq_of_matrix_lem_6 := matrix_det_eq_lem_292 (matrixDetDef_22 z y I) (by rwa [det_eq_lem_224])
    have h_det_hyp_6 : matrixDetDef_22 z y I 0 0 = z b := by simp [matrixDetDef_22, h_le_hyp_2164]
    rw [det_eq_lem_224, h_det_hyp_6] at diff_det_eq_of_matrix_lem_6
    rw [← diff_det_eq_of_matrix_lem_6, map_mul]
    exact mul_le_mul_of_nonneg_left 
      (le_ciSup (Set.finite_range fun J => v (matrixDetDef_16 z y J)).bddAbove I) (v.nonneg _)

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
