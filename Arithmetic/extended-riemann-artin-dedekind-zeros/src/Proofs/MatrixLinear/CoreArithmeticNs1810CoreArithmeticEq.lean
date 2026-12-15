module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810Tor
public import Proofs.WittSubspace.PlacedTensorLiouvilleWittSubspaceEqPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem core_arithmetic_eq_lem_24606 {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℚ) (t' : Matrix μ κ ℚ) :
    tor d S (t' * t) + tor d (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' * t) ⊥) t =
      tor d S t + tor d (S.map t : A.M.Sub κ) t' := by
  have core_arithmetic_eq_lem_15176 := d.matrix_linear_eq_of_matrix_lem_1330 hS t' t
  have hc : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' * t) (⊥ : A.M.Sub μ) = CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t' ⊥) :=
    (CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem t' t ⊥).symm
  have hle : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t (⊥ : A.M.Sub κ) ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' * t) ⊥ := by
    rw [hc]; exact CoreArithmeticNs170.Sub.matrix_le_lem_8 t bot_le
  have det_exists_lem_30 : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' * t) ⊥ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ := by
    rw [inf_assoc, inf_eq_right.mpr hle]
  have mvpoly_poly_coeff_eq_lem_106 : (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' * t) ⊥).map t = (S.map t : A.M.Sub κ) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t' ⊥ := by
    rw [hc, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]
  have hmm : (S.map (t' * t) : A.M.Sub μ) = (S.map t : A.M.Sub κ).map t' := (CoreArithmeticNs170.Sub.matrix_eq_lem_46 t' t S).symm
  simp only [tor, det_exists_lem_30, mvpoly_poly_coeff_eq_lem_106, hmm]
  linarith

theorem matrix_linear_eq_of_matrix_lem_1204 {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) :
    tor d S (matrixMatrixDef_262 ℚ t) = A.tau_2 t S := by
  simp only [tor, d.matrix_linear_eq_of_matrix_lem_1194 hS, ConvexMeasureNs62.convex_measure_eq_lem_7024, MatrixLinearNs110.card_eq_lem_12, MatrixLinearNs110.IsAbsExistsPred156]
  ring

theorem CoreArithmeticNs88.matrix_le_lem_216 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.tau_2 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

theorem matrix_linear_le_of_matrix_lem_94 {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) :
    0 ≤ tor d S (matrixMatrixDef_262 ℚ t) := by
  rw [matrix_linear_eq_of_matrix_lem_1204 d hS]
  exact CoreArithmeticNs88.matrix_le_lem_216 t S

theorem CoreArithmeticNs88.core_arithmetic_eq_of_matrix_lem_658 (s t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (s - t) = matrixMatrixDef_262 ℚ s - matrixMatrixDef_262 ℚ t := by
  ext i j
  simp [matrixMatrixDef_262]

theorem CoreArithmeticNs88.matrix_inj_exists_lem_8 [DecidableEq ι] : matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j
  simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem CoreArithmeticNs88.matrix_eq_lem_312 (u : Matrix ι κ ℤ) (t : Matrix κ ι ℤ) :
    matrixMatrixDef_262 ℚ (u * t) = matrixMatrixDef_262 ℚ u * matrixMatrixDef_262 ℚ t := by
  ext i j
  simp [matrixMatrixDef_262, Matrix.mul_apply]

theorem CoreArithmeticNs88.matrix_linear_eq_of_matrix_lem_222 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ) (u : Matrix ι κ ℤ)
    (h : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (u * t - 1)) ⊥) {x : ι → A.M.W} (hx : x ∈ S.1) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ u) (PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) x) = x := by
  have h2 := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mp ((CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp h) hx)
  rw [CoreArithmeticNs88.core_arithmetic_eq_of_matrix_lem_658, CoreArithmeticNs88.matrix_inj_exists_lem_8, PlacedTensorLiouville.matrix_eq_lem_788, PlacedTensorLiouville.core_arithmetic_eq_lem_248, CoreArithmeticNs88.matrix_eq_lem_312, PlacedTensorLiouville.core_arithmetic_eq_lem_24950] at h2
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at h2
  exact sub_eq_zero.mp h2

theorem CoreArithmeticNs88.matrix_linear_eq_of_matrix_lem_1362 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (u * t - 1)) ⊥) :
    MatrixLinearNs110.card_eq_lem_12 (u * t) S = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf] at hx
  have h1 := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mp hx.2
  rw [CoreArithmeticNs88.matrix_eq_lem_312, PlacedTensorLiouville.core_arithmetic_eq_lem_24950, CoreArithmeticNs88.matrix_linear_eq_of_matrix_lem_222 t u h hx.1] at h1
  simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem_10] using h1

theorem CoreArithmeticNs88.matrix_linear_eq_of_matrix_lem_1156 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (u * t - 1)) ⊥) :
    MatrixLinearNs110.card_eq_lem_12 u (MatrixLinearNs110.IsAbsExistsPred156 t S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf] at hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hy.1
  have h1 := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mp hy.2
  rw [CoreArithmeticNs88.matrix_linear_eq_of_matrix_lem_222 t u h hx] at h1
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at h1 ⊢
  rw [h1, map_zero]

theorem matrix_linear_eq_zero_of_matrix_lem_90 [DecidableEq ι] {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (u * t - 1)) ⊥) :
    A.tau_2 t S = 0 ∧ A.tau_2 u (MatrixLinearNs110.IsAbsExistsPred156 t S) = 0 := by
  have hl : ∀ ℓ, A.matrixMatrixPrimeDef ℓ u (MatrixLinearNs110.IsAbsExistsPred156 t S) = 0 ∧ A.matrixMatrixPrimeDef ℓ t S = 0 := by
    intro ℓ
    have hm := MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_18 ℓ u t S
    rw [CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_prime_lem_2 ℓ (t' := 1) (by rw [← CoreArithmeticNs88.core_arithmetic_eq_of_matrix_lem_658]; exact h),
      MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 ℓ (mul_one (1 : Matrix ι ι ℤ)) S, CoreArithmeticNs88.matrix_linear_eq_of_matrix_lem_1362 t u h,
      CoreArithmeticNs88.matrix_linear_eq_of_matrix_lem_1156 t u h, MatrixLinearNs110.matrix_eq_lem_1346,
      (A.pl ℓ).T.convex_measure_eq_zero_lem_766 bot_le, add_zero] at hm
    exact add_eq_zero.mp hm.symm
  exact ⟨CombinatoricsGraphNs838.matrix_eq_zero_lem_16 fun ℓ => (hl ℓ).2, CombinatoricsGraphNs838.matrix_eq_zero_lem_16 fun ℓ => (hl ℓ).1⟩

theorem matrix_eq_zero_lem_156 [DecidableEq ι] {S : A.M.Sub ι} {S' : A.M.Sub κ} (hS : A.ConvexMeasureNs104 S)
    (hS' : A.ConvexMeasureNs104 S') (t' : Matrix ι κ ℤ) (h : MatrixLinearNs110.IsAbsExistsPred156 t' S' ≤ S) :
    A.tau_2 (Matrix.fromCols (1 : Matrix ι ι ℤ) t') (matrix_linear_prop_lem_1388 S S') = 0 := by
  classical
  have h_step_hyp_6472 : MatrixLinearNs110.IsAbsExistsPred156 (1 : Matrix ι ι ℤ) S = S := by
    simp only [MatrixLinearNs110.IsAbsExistsPred156, CoreArithmeticNs88.matrix_inj_exists_lem_8, CoreArithmeticNs170.Sub.matrix_eq_lem]
  apply CombinatoricsGraphNs838.matrix_eq_zero_lem_16
  intro ℓ
  have hp := CombinatoricsGraphNs838.matrix_eq_of_prime_lem_32 ℓ (S := S) (S' := S') (t := (1 : Matrix ι ι ℤ)) (t' := t')
    (by rw [h_step_hyp_6472]; exact h)
  rw [MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 ℓ (mul_one (1 : Matrix ι ι ℤ)) S] at hp
  exact (add_eq_zero.mp hp.symm).1

end ArtinDedekindLSeries.CoreArithmeticNs1810
