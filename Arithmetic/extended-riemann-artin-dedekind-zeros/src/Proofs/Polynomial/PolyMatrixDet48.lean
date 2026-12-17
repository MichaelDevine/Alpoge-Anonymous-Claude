module

public import Proofs.Polynomial.PolyMatrixCoeff3
public import Proofs.Measure.MeasureMatrixSubmoduleIff2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778 aux_sym_10207.aux_sym_4778.AuxNs6776

variable {k : ℕ} (node : Fin k → ℤ)

private theorem poly_lem_156 : (polyProdDef_9 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _

private theorem poly_eq_lem_35 : (polyProdDef_9 node).natDegree = k := by
  unfold polyProdDef_9
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (node w)]
  simp

private theorem poly_lem_89 (i j : ℕ) : (Polynomial.X ^ i * polyProdDef_9 node ^ j : ℤ[X]).Monic :=
  (monic_X_pow i).mul ((poly_lem_156 node).pow j)

private theorem poly_eq_lem_34 (i j : ℕ) : (Polynomial.X ^ i * polyProdDef_9 node ^ j : ℤ[X]).natDegree = i + k * j := by
  rw [(monic_X_pow i).natDegree_mul ((poly_lem_156 node).pow j), natDegree_X_pow,
    (poly_lem_156 node).natDegree_pow, poly_eq_lem_35, Nat.mul_comm]

private theorem aux_eq_lem_8226 {R : ℕ} (p : Fin (2 * R) × Fin k) :
    (aux_sym_8052 R p : ℕ) = p.2 + k * p.1 := rfl

theorem aux_eq_zero_lem_469 {R : ℕ} {n : Fin (2 * R * k)} {p : Fin (2 * R) × Fin k} (h : (aux_sym_8052 R p : ℕ) < n) :
    matrixDef_123 node R n p = 0 := by
  simp only [matrixDef_123, Matrix.of_apply]
  apply coeff_eq_zero_of_natDegree_lt
  rw [poly_eq_lem_34]
  rw [aux_eq_lem_8226] at h
  exact h

theorem aux_eq_lem_9144 {R : ℕ} (p : Fin (2 * R) × Fin k) : matrixDef_123 node R (aux_sym_8052 R p) p = 1 := by
  simp only [matrixDef_123, Matrix.of_apply]
  rw [aux_eq_lem_8226, ← poly_eq_lem_34]
  apply Monic.coeff_natDegree
  exact poly_lem_89 ..

theorem aux_eq_zero_lem_227 {W : Type} [AddCommGroup W] [Module ℚ W] {R : ℕ} (y : Fin (2 * R * k) → W) (d : ℕ)
    (hy : ∀ n : Fin (2 * R * k), d < (n : ℕ) → y n = 0) :
    ∃ x : Fin (2 * R) × Fin k → W, aux_sym_47 W (aux_sym_9362 ℚ (matrixDef_123 node R)) x = y ∧
      ∀ p, d < (aux_sym_8052 R p : ℕ) → x p = 0 := by
  classical
  set B : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℚ := aux_sym_9362 ℚ (matrixDef_123 node R) with hB
  set e : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := aux_sym_8052 R with he
  set B' : Matrix (Fin (2 * R * k)) (Fin (2 * R * k)) ℚ := B.submatrix id e.symm with hB'
  have hentry : ∀ a b, B' a b = ((matrixDef_123 node R a (e.symm b) : ℤ) : ℚ) := fun a b => rfl
  have h_step_35581 : B'.IsUpperTriangular := by
    intro a b hab
    rw [hentry, aux_eq_zero_lem_469 node (by rw [he, Equiv.apply_symm_apply]; exact hab), Int.cast_zero]
  have hdiag : ∀ a, B' a a = 1 := by
    intro a
    have h1 := aux_eq_lem_9144 node (e.symm a)
    rw [← he, Equiv.apply_symm_apply] at h1
    rw [hentry, h1, Int.cast_one]
  have aux_sym_6395 : B'.det = 1 := by
    rw [det_of_isUpperTriangular h_step_35581]
    simp [hdiag]
  have : Invertible B'.det := invertibleOfNonzero (by rw [aux_sym_6395]; exact one_ne_zero)
  have : Invertible B' := Matrix.invertibleOfDetInvertible B'
  have hmul : B' * B'⁻¹ = 1 := Matrix.mul_inv_of_invertible B'
  have h_step_9563 : B'⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular h_step_35581
  refine ⟨fun p => aux_sym_47 W B'⁻¹ y (e p), ?_, ?_⟩
  · have h2 : aux_sym_47 W B' (aux_sym_47 W B'⁻¹ y) = aux_sym_47 W B (fun p => aux_sym_47 W B'⁻¹ y (e p)) := by
      rw [hB', aux_sym_831]
      rfl
    rw [← h2, ← aux_sym_10662, hmul, aux_sym_324]
  · intro p hp
    show aux_sym_47 W B'⁻¹ y (e p) = 0
    rw [aux_sym_9294]
    apply Finset.sum_eq_zero
    intro n _
    by_cases hn : d < (n : ℕ)
    · rw [hy n hn, _root_.smul_zero]
    · have hlt : n < e p := by
        rw [Fin.lt_def]
        omega
      rw [h_step_9563 hlt, _root_.zero_smul]


end aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676
