module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.MatrixLinear.MatrixLinearNs688MatrixEq982
public import Proofs.CombinatoricsGraph.WittSubspaceNs470PolyCoeffEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs118PolyCoeffEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs1870

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ}

theorem matrix_linear_mem_of_matrix_lem_60 (z : A.M.F) (R : ℕ) (U : Matrix (Fin (2 * R)) (Fin (2 * R)) ℚ)
    (hU : ∀ i j, i < j → U i j = 0) (x : Fin (2 * R) → A.M.W) (hx : x ∈ (matrixDef_52 z R).1) :
    arithmeticAction A.M.W U x ∈ (matrixDef_52 z R).1 := by
  unfold matrixDef_52 at hx ⊢
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx ⊢
  intro i
  have e : (fun _ : Unit => arithmeticAction A.M.W U x i) = ∑ j, U i j • (fun _ : Unit => x j) := by
    funext _
    simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hij : i < j
  · rw [hU i j hij, zero_smul]
    exact Submodule.zero_mem _
  · have hle : ((R : ℝ) - (i : ℕ)) ≤ (R : ℝ) - (j : ℕ) := by
      have : (j : ℕ) ≤ (i : ℕ) := not_lt.mp hij
      have : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact Submodule.smul_mem _ _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.mp (z.anti hle) _ (hx j))

theorem matrix_eq_zero_lem_108 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i ≠ 0) : ∃ U : Matrix (Fin n) (Fin n) ℚ, (∀ i j, i < j → U i j = 0) ∧ U * M = 1 := by
  have hB : M.BlockTriangular OrderDual.toDual := fun i j h => hM i j (OrderDual.toDual_lt_toDual.mp h)
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.det := by
    rw [Matrix.det_of_lowerTriangular M hB]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  letI := M.invertibleOfIsUnitDet diff_det_eq_of_matrix_lem_6
  refine ⟨M⁻¹, fun i j hij => ?_, Matrix.nonsing_inv_mul M diff_det_eq_of_matrix_lem_6⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hB (OrderDual.toDual_lt_toDual.mpr hij)

theorem matrix_linear_eq_lem_832 (F : WittSubspaceNs1028 A k) :
    (F.S.map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16) : A.M.Sub (Fin (k * (2 * F.MatrixLinearNs1918)))) = F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918)) := by
  have matrix_eq_lem_312 : ∀ {m n o : Type} [Fintype n] (P : Matrix m n ℤ) (Q : Matrix n o ℤ),
      matrixMatrixDef_262 ℚ (P * Q) = matrixMatrixDef_262 ℚ P * matrixMatrixDef_262 ℚ Q := fun P Q => by
    ext i j
    simp [matrixMatrixDef_262, Matrix.mul_apply]
  have matrix_linear_eq_lem_5248 : ∀ v : Fin k,
      matrixMatrixDef_262 ℚ (IsCoreArithmeticExistsPred526 ℤ fun j : Fin (2 * F.MatrixLinearNs1918) => (j, v)) = IsCoreArithmeticExistsPred526 ℚ fun j : Fin (2 * F.MatrixLinearNs1918) => (j, v) := by
    intro v
    ext i j
    simp only [matrixMatrixDef_262, Matrix.map_apply, IsCoreArithmeticExistsPred526]
    split_ifs <;> simp
  have hs : ∀ c : ℤ, matrixMatrixDef_262 ℚ (ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306 c) = !![1, -(c : ℚ); 0, 1] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306, matrixMatrixDef_262]
  have hG : F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918)) = ⨅ v, (matrixDef_52 (F.E.z v) F.MatrixLinearNs1918).tensorLiouvilleDef_10
      (matrixMatrixDef_262 ℚ (ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470.matrixDef_772 (F.node v) (2 * F.MatrixLinearNs1918) (k * (2 * F.MatrixLinearNs1918)))) := by
    rw [ConvexMeasureNs2026.Data2.det_eq_lem_26]
    refine iInf_congr fun v => ?_
    rw [F.witt_subspace_eq_lem_1032 v, F.E.cast v, F.prop_fld_1092 v, hs, ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470.combinatorics_graph_eq_lem_274]
  obtain ⟨L, hL⟩ := ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs688.matrix_eq_lem_2542 F
  have hR : matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * L = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      ((finCongr (Nat.mul_comm k (2 * F.MatrixLinearNs1918))).trans finProdFinEquiv.symm).symm).mp hL
  choose T h_mem_hyp_1354 h_step_hyp_26526 h_step_hyp_15638 using fun v => ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphNs118.matrix_eq_zero_lem_120 F v
  have matrix_eq_zero_lem_168 : ∀ v, matrixMatrixDef_262 ℚ (ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470.matrixDef_772 (F.node v) (2 * F.MatrixLinearNs1918) (k * (2 * F.MatrixLinearNs1918))) *
      matrixMatrixDef_262 ℚ F.MatrixLinearNs16 = matrixMatrixDef_262 ℚ (T v) * IsCoreArithmeticExistsPred526 ℚ (fun j : Fin (2 * F.MatrixLinearNs1918) => (j, v)) := by
    intro v
    rw [← matrix_eq_lem_312, h_step_hyp_15638 v, matrix_eq_lem_312, matrix_linear_eq_lem_5248]
  have h_step_hyp_50030 : ∀ v (i j : Fin (2 * F.MatrixLinearNs1918)), i < j → matrixMatrixDef_262 ℚ (T v) i j = 0 := by
    intro v i j hij
    simp [matrixMatrixDef_262, h_mem_hyp_1354 v i j hij]
  rw [hG]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hy
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, ← core_arithmetic_eq_lem_24950, matrix_eq_zero_lem_168 v, core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_7196]
    rw [WittSubspaceNs1028.S, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6] at hx
    exact matrix_linear_mem_of_matrix_lem_60 _ _ _ (h_step_hyp_50030 v) _ (hx v)
  · rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580]
    intro y hy
    refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨arithmeticAction A.M.W L y, ?_, by rw [← core_arithmetic_eq_lem_24950, hR, core_arithmetic_eq_lem_248]⟩
    rw [WittSubspaceNs1028.S, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
    intro v
    have hyv := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mp (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.mp (iInf_le _ v) y hy)
    have hy' : y = arithmeticAction A.M.W (matrixMatrixDef_262 ℚ F.MatrixLinearNs16) (arithmeticAction A.M.W L y) := by rw [← core_arithmetic_eq_lem_24950, hR, core_arithmetic_eq_lem_248]
    rw [hy', ← core_arithmetic_eq_lem_24950, matrix_eq_zero_lem_168 v, core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_7196] at hyv
    obtain ⟨U, h_log_le_hyp_854, h_step_hyp_61630⟩ := matrix_eq_zero_lem_108 (matrixMatrixDef_262 ℚ (T v)) (h_step_hyp_50030 v) fun i => by
      simp only [matrixMatrixDef_262, Matrix.map_apply, h_step_hyp_26526 v i]
      exact_mod_cast pow_ne_zero _ (ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs688.polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 F v)
    have h := matrix_linear_mem_of_matrix_lem_60 _ _ U h_log_le_hyp_854 _ hyv
    rwa [← core_arithmetic_eq_lem_24950, h_step_hyp_61630, core_arithmetic_eq_lem_248] at h

end ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs1870
