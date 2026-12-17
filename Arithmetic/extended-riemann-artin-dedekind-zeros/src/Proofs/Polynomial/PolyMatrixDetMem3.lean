module

public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Polynomial.PolyMatrixSubmoduleEq3
public import Proofs.Polynomial.PolyMatrixZmodEq3
public import Proofs.Polynomial.PolyMatrixFinset8

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.PolyMatrixNs25

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {A : aux_sym_279} {k : ℕ}

theorem mem_of_matrix_lem_44 (z : A.M.F) (R : ℕ) (U : Matrix (Fin (2 * R)) (Fin (2 * R)) ℚ)
    (hU : ∀ i j, i < j → U i j = 0) (x : Fin (2 * R) → A.M.W) (hx : x ∈ (aux_sym_640 z R).1) :
    aux_sym_47 A.M.W U x ∈ (aux_sym_640 z R).1 := by
  unfold aux_sym_640 at hx ⊢
  rw [aux_sym_10033.aux_iff_lem_857] at hx ⊢
  intro i
  have e : (fun _ : Unit => aux_sym_47 A.M.W U x i) = ∑ j, U i j • (fun _ : Unit => x j) := by
    funext _
    simp [aux_sym_9294, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hij : i < j
  · rw [hU i j hij, zero_smul]
    exact Submodule.zero_mem _
  · have hle : ((R : ℝ) - (i : ℕ)) ≤ (R : ℝ) - (j : ℕ) := by
      have : (j : ℕ) ≤ (i : ℕ) := not_lt.mp hij
      have : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact Submodule.smul_mem _ _ (AuxStruct26.Sub.aux_iff_lem_969.mp (z.anti hle) _ (hx j))

theorem matrix_eq_zero_lem_9 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i ≠ 0) : ∃ U : Matrix (Fin n) (Fin n) ℚ, (∀ i j, i < j → U i j = 0) ∧ U * M = 1 := by
  have hB : M.BlockTriangular OrderDual.toDual := fun i j h => hM i j (OrderDual.toDual_lt_toDual.mp h)
  have aux_sym_6395 : IsUnit M.det := by
    rw [Matrix.det_of_lowerTriangular M hB]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  letI := M.invertibleOfIsUnitDet aux_sym_6395
  refine ⟨M⁻¹, fun i j hij => ?_, Matrix.nonsing_inv_mul M aux_sym_6395⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hB (OrderDual.toDual_lt_toDual.mpr hij)

theorem aux_eq_lem_1039 (F : AuxNs5834 A k) :
    (F.S.map (aux_sym_9362 ℚ F.AuxNs51) : A.M.Sub (Fin (k * (2 * F.aux_sym_7579)))) = F.E.aux_decl_973 (k * (2 * F.aux_sym_7579)) := by
  have aux_sym_1172 : ∀ {m n o : Type} [Fintype n] (P : Matrix m n ℤ) (Q : Matrix n o ℤ),
      aux_sym_9362 ℚ (P * Q) = aux_sym_9362 ℚ P * aux_sym_9362 ℚ Q := fun P Q => by
    ext i j
    simp [aux_sym_9362, Matrix.mul_apply]
  have aux_sym_4279 : ∀ v : Fin k,
      aux_sym_9362 ℚ (aux_sym_10991 ℤ fun j : Fin (2 * F.aux_sym_7579) => (j, v)) = aux_sym_10991 ℚ fun j : Fin (2 * F.aux_sym_7579) => (j, v) := by
    intro v
    ext i j
    simp only [aux_sym_9362, Matrix.map_apply, aux_sym_10991]
    split_ifs <;> simp
  have hs : ∀ c : ℤ, aux_sym_9362 ℚ (aux_sym_10207.aux_sym_4778.aux_sym_3825 c) = !![1, -(c : ℚ); 0, 1] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aux_sym_10207.aux_sym_4778.aux_sym_3825, aux_sym_9362]
  have hG : F.E.aux_decl_973 (k * (2 * F.aux_sym_7579)) = ⨅ v, (aux_sym_640 (F.E.z v) F.aux_sym_7579).aux_sym_254
      (aux_sym_9362 ℚ (aux_sym_10207.aux_sym_4778.AuxNs2875.matrixDef_289 (F.node v) (2 * F.aux_sym_7579) (k * (2 * F.aux_sym_7579)))) := by
    rw [aux_sym_10033.AuxStruct29.i_inf_eq_lem_3]
    refine iInf_congr fun v => ?_
    rw [F.aux_sym_3438 v, F.E.cast v, F.fld_1395 v, hs, aux_sym_10207.aux_sym_4778.AuxNs2875.aux_eq_lem_889]
  obtain ⟨L, hL⟩ := aux_sym_10207.aux_sym_4778.PolyMatrixNs6.matrix_eq_lem_289 F
  have hR : aux_sym_9362 ℚ F.AuxNs51 * L = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      ((finCongr (Nat.mul_comm k (2 * F.aux_sym_7579))).trans finProdFinEquiv.symm).symm).mp hL
  choose T h_step_16490 h_step_23456 h_step_13802 using fun v => aux_sym_10207.aux_sym_4778.PolyMatrixNs2.matrix_eq_zero_lem_11 F v
  have aux_sym_5952 : ∀ v, aux_sym_9362 ℚ (aux_sym_10207.aux_sym_4778.AuxNs2875.matrixDef_289 (F.node v) (2 * F.aux_sym_7579) (k * (2 * F.aux_sym_7579))) *
      aux_sym_9362 ℚ F.AuxNs51 = aux_sym_9362 ℚ (T v) * aux_sym_10991 ℚ (fun j : Fin (2 * F.aux_sym_7579) => (j, v)) := by
    intro v
    rw [← aux_sym_1172, h_step_13802 v, aux_sym_1172, aux_sym_4279]
  have h_step_44264 : ∀ v (i j : Fin (2 * F.aux_sym_7579)), i < j → aux_sym_9362 ℚ (T v) i j = 0 := by
    intro v i j hij
    simp [aux_sym_9362, h_step_16490 v i j hij]
  rw [hG]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [AuxStruct26.Sub.aux_iff_lem_969]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.mp hy
    rw [AuxStruct26.Sub.iff_of_matrix_lem, ← aux_sym_10662, aux_sym_5952 v, aux_sym_10662, aux_eq_lem_8387]
    rw [AuxNs5834.S, AuxStruct26.Sub.aux_sym_46] at hx
    exact mem_of_matrix_lem_44 _ _ _ (h_step_44264 v) _ (hx v)
  · rw [AuxStruct26.Sub.aux_iff_lem_969]
    intro y hy
    refine AuxStruct26.Sub.aux_sym_206.mpr ⟨aux_sym_47 A.M.W L y, ?_, by rw [← aux_sym_10662, hR, aux_sym_324]⟩
    rw [AuxNs5834.S, AuxStruct26.Sub.aux_sym_46]
    intro v
    have hyv := AuxStruct26.Sub.iff_of_matrix_lem.mp (AuxStruct26.Sub.aux_iff_lem_969.mp (iInf_le _ v) y hy)
    have hy' : y = aux_sym_47 A.M.W (aux_sym_9362 ℚ F.AuxNs51) (aux_sym_47 A.M.W L y) := by rw [← aux_sym_10662, hR, aux_sym_324]
    rw [hy', ← aux_sym_10662, aux_sym_5952 v, aux_sym_10662, aux_eq_lem_8387] at hyv
    obtain ⟨U, h_step_40779, h_step_54534⟩ := matrix_eq_zero_lem_9 (aux_sym_9362 ℚ (T v)) (h_step_44264 v) fun i => by
      simp only [aux_sym_9362, Matrix.map_apply, h_step_23456 v i]
      exact_mod_cast pow_ne_zero _ (aux_sym_10207.aux_sym_4778.PolyMatrixNs6.aux_ne_zero_lem_217 F v)
    have h := mem_of_matrix_lem_44 _ _ U h_step_40779 _ hyv
    rwa [← aux_sym_10662, h_step_54534, aux_sym_324] at h

end aux_sym_10207.aux_sym_4778.PolyMatrixNs25
