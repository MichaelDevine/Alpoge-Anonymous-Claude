module
public import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmetic740
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908.MatrixLinearNs712

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_linear_le_lem_566 (n q : ℕ) :
    (⊥ : M.Sub (Fin n)).tensorLiouvilleDef_10 (trunc K n q) ≤ (convexMeasureDef_428 (0 : M.F) q).step (n : ℝ) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at hx
  rw [convex_measure_eq_lem_6914, matrix_linear_iff_lem_502]
  intro j
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  by_cases hj : (n : ℝ) - ((j : ℕ) : ℝ) ≤ 0
  · rw [if_pos hj, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212]
    exact Submodule.mem_top
  · rw [if_neg hj, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot]
    have hjn : (j : ℕ) < n := by
      push_neg at hj
      exact_mod_cast (by linarith : ((j : ℕ) : ℝ) < n)
    have h := congrFun hx ⟨j, hjn⟩
    rw [matrix_sum_iff_lem_12] at h
    simp only [trunc, Fin.val_mk, Fin.val_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Pi.zero_apply] at h
    funext u
    simp [h]

theorem matrix_linear_le_of_matrix_det_lem_32 (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {i n q : ℕ}
    (core_arithmetic_prop_lem_2620 : i ≤ n) (hnq : n ≤ q) :
    (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g i).map (matrixCoeffDef_6 ((X : K[X]) ^ (n - i)) i q) ≤ 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q ⊔ (convexMeasureDef_428 (0 : M.F) q).step (n : ℝ) := by
  rw [MatrixLinearNs254.exp_norm_sum_eq_lem 𝔟 hg, MatrixLinearNs254.exp_norm_sum_eq_lem 𝔟 hg]
  have h1 : (MatrixLinearNs254.det_eq_of_coeff_lem (MatrixLinearNs254.artin_galois_eq_lem_7100 𝔟 hg) i).map (matrixCoeffDef_6 ((X : K[X]) ^ (n - i)) i n) ≤
      MatrixLinearNs254.det_eq_of_coeff_lem (MatrixLinearNs254.artin_galois_eq_lem_7100 𝔟 hg) n := by
    have h := MatrixLinearNs254.matrix_linear_le_lem_468 (MatrixLinearNs254.artin_galois_eq_lem_7100 𝔟 hg) (1 : K[X]) (i := n - i) (q := i) (n := n)
      (by omega)
    rwa [one_mul] at h
  have h2 : trunc K n q * matrixCoeffDef_6 ((X : K[X]) ^ (n - i)) i q = matrixCoeffDef_6 ((X : K[X]) ^ (n - i)) i n :=
    MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_2 (by rw [natDegree_X_pow]; omega) n
  have h3 : ((MatrixLinearNs254.det_eq_of_coeff_lem (MatrixLinearNs254.artin_galois_eq_lem_7100 𝔟 hg) i).map (matrixCoeffDef_6 ((X : K[X]) ^ (n - i)) i q)).map
      (trunc K n q) ≤ (MatrixLinearNs254.det_eq_of_coeff_lem (MatrixLinearNs254.artin_galois_eq_lem_7100 𝔟 hg) q).map (trunc K n q) := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h2, MatrixLinearNs254.matrix_linear_le_lem_2398 _ hnq]
    exact h1
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem] at h3
  exact h3.trans (sup_le_sup_left (matrix_linear_le_lem_566 n q) _)

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908.MatrixLinearNs712
