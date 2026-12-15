module
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEqPart4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Matrix Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private noncomputable def matrixDetZmodDef_6 (d : ZMod p) : ℕ → Polynomial (ZMod p) × Polynomial (ZMod p)
  | 0 => (1, 0)
  | k + 1 => (X * (matrixDetZmodDef_6 d k).1 + C d * (matrixDetZmodDef_6 d k).2, (matrixDetZmodDef_6 d k).1 + X * (matrixDetZmodDef_6 d k).2)

private theorem matrix_det_zmod_eq_lem_12 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (k : ℕ) (t : ZMod p) :
    (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k =
      (matrixDetZmodDef_6 (-J.det) k).1.eval t • 1 + (matrixDetZmodDef_6 (-J.det) k).2.eval t • J := by
  induction k with
  | zero => simp [matrixDetZmodDef_6]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [matrixDetZmodDef_6, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      MatrixLinearNs2686.matrix_linear_eq_of_matrix_lem_8 matrix_eq_zero_lem_168, smul_smul, eval_add, eval_mul, eval_X, eval_C]
    module

private theorem coeff_nat_deg_le_of_zmod_lem (d : ZMod p) (k : ℕ) :
    (matrixDetZmodDef_6 d k).1.natDegree ≤ k ∧ (matrixDetZmodDef_6 d k).1.coeff k = 1 ∧
      (matrixDetZmodDef_6 d k).2.natDegree ≤ k - 1 ∧ (matrixDetZmodDef_6 d k).2.coeff (k - 1) = k := by
  induction k with
  | zero => simp [matrixDetZmodDef_6]
  | succ k ih =>
    obtain ⟨hP, hPc, hQ, matrix_linear_eq_lem_12664⟩ := ih
    rcases k with _ | m
    · simp [matrixDetZmodDef_6]
    · have hX : ∀ f : Polynomial (ZMod p), (X * f).natDegree ≤ f.natDegree + 1 := fun f =>
        (natDegree_mul_le).trans (by have := natDegree_X_le (R := ZMod p); omega)
      simp only [Nat.add_sub_cancel] at hQ matrix_linear_eq_lem_12664 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact natDegree_add_le_of_degree_le ((hX _).trans (by omega))
          ((natDegree_C_mul_le _ _).trans (by omega))
      · rw [matrixDetZmodDef_6, coeff_add, coeff_X_mul, hPc, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
      · exact natDegree_add_le_of_degree_le hP ((hX _).trans (by omega))
      · rw [matrixDetZmodDef_6, coeff_add, coeff_X_mul, hPc, matrix_linear_eq_lem_12664]
        push_cast
        ring

theorem MatrixLinearNs2686.mvpoly_poly_sum_exists_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (k : ℕ) :
    ∃ P Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 ∧ Q.coeff (k - 1) = k ∧
      ∀ t : ZMod p, (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k = P.eval t • 1 + Q.eval t • J :=
  ⟨_, _, (coeff_nat_deg_le_of_zmod_lem _ k).2.2.1, (coeff_nat_deg_le_of_zmod_lem _ k).2.2.2, matrix_det_zmod_eq_lem_12 matrix_eq_zero_lem_168 k⟩

end Corollaries.ConvexMeasureNs62
