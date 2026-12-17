module
public import Proofs.Matrix.MatrixDetZmodEq10

@[expose] public section

namespace AuxNs3019.AuxNs273

open Matrix Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private noncomputable def polyZmodDef (d : ZMod p) : ℕ → Polynomial (ZMod p) × Polynomial (ZMod p)
  | 0 => (1, 0)
  | k + 1 => (X * (polyZmodDef d k).1 + C d * (polyZmodDef d k).2, (polyZmodDef d k).1 + X * (polyZmodDef d k).2)

private theorem matrix_det_lem_28 (aux_sym_5952 : AuxNs6298 J) (k : ℕ) (t : ZMod p) :
    (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k =
      (polyZmodDef (-J.det) k).1.eval t • 1 + (polyZmodDef (-J.det) k).2.eval t • J := by
  induction k with
  | zero => simp [polyZmodDef]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [polyZmodDef, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      AuxNs6298.aux_eq_lem_225 aux_sym_5952, smul_smul, eval_add, eval_mul, eval_X, eval_C]
    module

private theorem poly_coeff_le_of_zmod_lem (d : ZMod p) (k : ℕ) :
    (polyZmodDef d k).1.natDegree ≤ k ∧ (polyZmodDef d k).1.coeff k = 1 ∧
      (polyZmodDef d k).2.natDegree ≤ k - 1 ∧ (polyZmodDef d k).2.coeff (k - 1) = k := by
  induction k with
  | zero => simp [polyZmodDef]
  | succ k ih =>
    obtain ⟨hP, hPc, hQ, aux_sym_9943⟩ := ih
    rcases k with _ | m
    · simp [polyZmodDef]
    · have hX : ∀ f : Polynomial (ZMod p), (X * f).natDegree ≤ f.natDegree + 1 := fun f =>
        (natDegree_mul_le).trans (by have := natDegree_X_le (R := ZMod p); omega)
      simp only [Nat.add_sub_cancel] at hQ aux_sym_9943 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact natDegree_add_le_of_degree_le ((hX _).trans (by omega))
          ((natDegree_C_mul_le _ _).trans (by omega))
      · rw [polyZmodDef, coeff_add, coeff_X_mul, hPc, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
      · exact natDegree_add_le_of_degree_le hP ((hX _).trans (by omega))
      · rw [polyZmodDef, coeff_add, coeff_X_mul, hPc, aux_sym_9943]
        push_cast
        ring

theorem AuxNs6298.aux_lem_346 (aux_sym_5952 : AuxNs6298 J) (k : ℕ) :
    ∃ P Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 ∧ Q.coeff (k - 1) = k ∧
      ∀ t : ZMod p, (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k = P.eval t • 1 + Q.eval t • J :=
  ⟨_, _, (poly_coeff_le_of_zmod_lem _ k).2.2.1, (poly_coeff_le_of_zmod_lem _ k).2.2.2, matrix_det_lem_28 aux_sym_5952 k⟩

end AuxNs3019.AuxNs273
