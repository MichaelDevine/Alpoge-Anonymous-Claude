module

public import Proofs.CoreArithmetic.CoreArithmeticNs2144Matrix712
public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffDvd
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoeffSum2Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950

variable {A : MatrixLinearNs110} {k : ℕ}

theorem abelian_heights_eq_lem_672 (c : ℤ) : (matrixMatrixDef_262 ℚ (convexMeasureDef_306 c))⁻¹ = !![1, (c : ℚ); 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [convexMeasureDef_306, matrixMatrixDef_262, Matrix.mul_apply, Fin.sum_univ_two]

theorem combinatorics_graph_eq_zero_lem_94 (c : ℤ) (e : ℕ) : matrixDef_736 !![1, (c : ℚ); 0, 1] e = matrixMatrixDef_262 ℚ (sumDef_528 c e) := by
  ext m n
  rw [CoreArithmeticNs1568.matrix_linear_eq_lem_1254]
  simp [sumDef_528, matrixMatrixDef_262]

theorem combinatorics_graph_eq_lem_354 {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (hd : d < N) (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin (d + 1)) :
    arithmeticAction W (matrixMatrixDef_262 ℚ (sumDef_528 c N)) y (Fin.castLE hd m) =
      arithmeticAction W (matrixMatrixDef_262 ℚ (sumDef_528 c (d + 1))) (fun n => y (Fin.castLE hd n)) m := by
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, PlacedTensorLiouville.matrix_sum_iff_lem_12,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hd))), Finset.sum_map]
  · simp [sumDef_528, matrixMatrixDef_262]
  · intro n _ hn
    have hdn : d < (n : ℕ) := by
      by_contra h
      exact hn (Finset.mem_map.2 ⟨⟨n, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hy n hdn]

theorem combinatorics_graph_eq_zero_lem_606 {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin N) (hm : d < (m : ℕ)) :
    arithmeticAction W (matrixMatrixDef_262 ℚ (sumDef_528 c N)) y m = 0 := by
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases h : d < (n : ℕ)
  · simp [hy n h]
  · simp [sumDef_528, matrixMatrixDef_262, Nat.choose_eq_zero_of_lt (show (n : ℕ) < m by omega)]

theorem matrix_linear_iff_lem_268 (E : WittSubspaceNs624 A k) (node : Fin k → ℤ) (hg : ∀ v, E.submoduleZmodDef_2 v = convexMeasureDef_306 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) (e : ℕ) (y : Fin e → A.M.W) :
    y ∈ (E.polynomialRingsDef_1168 e).1 ↔ ∀ v (m : Fin e),
      (fun _ : Unit => arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (sumDef_528 (node v) e)) y m) ∈ ((E.z v).step ((R : ℝ) - (m : ℕ))).1 := by
  rw [CoreArithmeticNs1568.core_arithmetic_eq_of_det_lem_14, ConvexMeasureNs2026.MatrixLinearNs254.matrix_linear_iff_lem_2]
  refine forall_congr' fun v => ?_
  rw [CoreArithmeticNs1568.coreArithmeticDef_22, ConvexMeasureNs2026.MatrixLinearNs2790.matrix_linear_eq_of_det_lem_10 (E.det v), CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs1568.mvpoly_poly_tot_deg_exists_lem,
    ConvexMeasureNs2026.matrix_linear_iff_lem_502, hR v, E.cast v, hg v, abelian_heights_eq_lem_672, combinatorics_graph_eq_zero_lem_94]

theorem combinatorics_graph_iff_lem_330 (E : WittSubspaceNs624 A k) (node : Fin k → ℤ) (hg : ∀ v, E.submoduleZmodDef_2 v = convexMeasureDef_306 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) {N d : ℕ} (hd : d < N) (y : Fin N → A.M.W) (hy : ∀ n : Fin N, d < n → y n = 0) :
    y ∈ (E.polynomialRingsDef_1168 N).1 ↔ (fun m : Fin (d + 1) => y (Fin.castLE hd m)) ∈ (E.polynomialRingsDef_1168 (d + 1)).1 := by
  rw [matrix_linear_iff_lem_268 E node hg hR, matrix_linear_iff_lem_268 E node hg hR]
  refine forall_congr' fun v => ⟨fun h m => ?_, fun h m => ?_⟩
  · have hm := h (Fin.castLE hd m)
    rwa [combinatorics_graph_eq_lem_354 _ hd y hy] at hm
  · by_cases h_finrank_le_hyp_74 : (m : ℕ) ≤ d
    · have hm := h ⟨m, by omega⟩
      rw [← combinatorics_graph_eq_lem_354 _ hd y hy] at hm
      exact hm
    · rw [combinatorics_graph_eq_zero_lem_606 _ y hy m (by omega)]
      exact zero_mem _


end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144
