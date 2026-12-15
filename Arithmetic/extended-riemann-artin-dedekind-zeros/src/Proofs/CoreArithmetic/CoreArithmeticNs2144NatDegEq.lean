module

public import Proofs.CoreArithmetic.CoreArithmeticNs2144Matrix712
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950

variable {k : ℕ} (node : Fin k → ℤ)

private theorem nat_deg_eq_lem_192 : (polyProdDef_16 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _

private theorem poly_nat_deg_eq_lem_6 : (polyProdDef_16 node).natDegree = k := by
  unfold polyProdDef_16
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (node w)]
  simp

private theorem poly_nat_deg_eq_lem_20 (i j : ℕ) : (Polynomial.X ^ i * polyProdDef_16 node ^ j : ℤ[X]).Monic :=
  (monic_X_pow i).mul ((nat_deg_eq_lem_192 node).pow j)

private theorem poly_nat_deg_eq_lem_4 (i j : ℕ) : (Polynomial.X ^ i * polyProdDef_16 node ^ j : ℤ[X]).natDegree = i + k * j := by
  rw [(monic_X_pow i).natDegree_mul ((nat_deg_eq_lem_192 node).pow j), natDegree_X_pow,
    (nat_deg_eq_lem_192 node).natDegree_pow, poly_nat_deg_eq_lem_6, Nat.mul_comm]

private theorem core_arithmetic_eq_lem_12722 {R : ℕ} (p : Fin (2 * R) × Fin k) :
    (matrixDef_712 R p : ℕ) = p.2 + k * p.1 := rfl

theorem core_arithmetic_eq_zero_lem_234 {R : ℕ} {n : Fin (2 * R * k)} {p : Fin (2 * R) × Fin k} (h : (matrixDef_712 R p : ℕ) < n) :
    matrixDef_336 node R n p = 0 := by
  simp only [matrixDef_336, Matrix.of_apply]
  apply coeff_eq_zero_of_natDegree_lt
  rw [poly_nat_deg_eq_lem_4]
  rw [core_arithmetic_eq_lem_12722] at h
  exact h

theorem matrix_coeff_nat_deg_exists_lem {R : ℕ} (p : Fin (2 * R) × Fin k) : matrixDef_336 node R (matrixDef_712 R p) p = 1 := by
  simp only [matrixDef_336, Matrix.of_apply]
  rw [core_arithmetic_eq_lem_12722, ← poly_nat_deg_eq_lem_4]
  apply Monic.coeff_natDegree
  exact poly_nat_deg_eq_lem_20 ..

theorem core_arithmetic_eq_zero_lem_110 {W : Type} [AddCommGroup W] [Module ℚ W] {R : ℕ} (y : Fin (2 * R * k) → W) (d : ℕ)
    (hy : ∀ n : Fin (2 * R * k), d < (n : ℕ) → y n = 0) :
    ∃ x : Fin (2 * R) × Fin k → W, arithmeticAction W (matrixMatrixDef_262 ℚ (matrixDef_336 node R)) x = y ∧
      ∀ p, d < (matrixDef_712 R p : ℕ) → x p = 0 := by
  classical
  set B : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℚ := matrixMatrixDef_262 ℚ (matrixDef_336 node R) with hB
  set e : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := matrixDef_712 R with he
  set B' : Matrix (Fin (2 * R * k)) (Fin (2 * R * k)) ℚ := B.submatrix id e.symm with hB'
  have hentry : ∀ a b, B' a b = ((matrixDef_336 node R a (e.symm b) : ℤ) : ℚ) := fun a b => rfl
  have h_eq_hyp_6180 : B'.IsUpperTriangular := by
    intro a b hab
    rw [hentry, core_arithmetic_eq_zero_lem_234 node (by rw [he, Equiv.apply_symm_apply]; exact hab), Int.cast_zero]
  have hdiag : ∀ a, B' a a = 1 := by
    intro a
    have h1 := matrix_coeff_nat_deg_exists_lem node (e.symm a)
    rw [← he, Equiv.apply_symm_apply] at h1
    rw [hentry, h1, Int.cast_one]
  have diff_det_eq_of_matrix_lem_6 : B'.det = 1 := by
    rw [det_of_isUpperTriangular h_eq_hyp_6180]
    simp [hdiag]
  have : Invertible B'.det := invertibleOfNonzero (by rw [diff_det_eq_of_matrix_lem_6]; exact one_ne_zero)
  have : Invertible B' := Matrix.invertibleOfDetInvertible B'
  have hmul : B' * B'⁻¹ = 1 := Matrix.mul_inv_of_invertible B'
  have h_eq_hyp_1658 : B'⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular h_eq_hyp_6180
  refine ⟨fun p => arithmeticAction W B'⁻¹ y (e p), ?_, ?_⟩
  · have h2 : arithmeticAction W B' (arithmeticAction W B'⁻¹ y) = arithmeticAction W B (fun p => arithmeticAction W B'⁻¹ y (e p)) := by
      rw [hB', matrix_linear_eq_of_matrix_lem_92]
      rfl
    rw [← h2, ← core_arithmetic_eq_lem_24950, hmul, core_arithmetic_eq_lem_248]
  · intro p hp
    show arithmeticAction W B'⁻¹ y (e p) = 0
    rw [matrix_sum_iff_lem_12]
    apply Finset.sum_eq_zero
    intro n _
    by_cases hn : d < (n : ℕ)
    · rw [hy n hn, _root_.smul_zero]
    · have hlt : n < e p := by
        rw [Fin.lt_def]
        omega
      rw [h_eq_hyp_1658 hlt, _root_.zero_smul]


end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs2144
