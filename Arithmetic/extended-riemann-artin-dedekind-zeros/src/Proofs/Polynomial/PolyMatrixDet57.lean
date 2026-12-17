module

public import Proofs.Polynomial.PolyMatrixDetEq34
public import Proofs.Matrix.MatrixSubmoduleFinsetEq5
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq11

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

variable {A : aux_sym_279} {k : ℕ} (node : Fin k → ℤ)

namespace AuxNs8

def aux_sym_55 (b : ℕ) (v : Fin k) : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ :=
  polyMatrixCoeffDef_3 (Polynomial.taylor (node v) (auxDef_5833 node v ^ (2 * b))) (2 * b) (2 * b)

theorem matrix_eq_lem_232 (b : ℕ) : aux_sym_2849 node b * aux_sym_5800 node b = Matrix.blockDiagonal (aux_sym_55 node b) := by
  rw [poly_matrix_eq_lem_3]
  ext ⟨m, v⟩ ⟨m', v'⟩
  simp [Matrix.blockDiagonal_apply, aux_sym_55]

theorem aux_eq_zero_lem_59 (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) : aux_sym_55 node b v i j = 0 := by
  simp only [aux_sym_55, polyMatrixCoeffDef_3]
  rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (show (i : ℕ) < j from h))]

theorem eval_eq_lem_115 (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    aux_sym_55 node b v i i = (auxDef_5833 node v).eval (node v) ^ (2 * b) := by
  simp only [aux_sym_55, polyMatrixCoeffDef_3]
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.taylor_coeff_zero,
    Polynomial.eval_pow]

theorem eval_ne_zero_lem_16 (hinj : Function.Injective node) (v : Fin k) : (auxDef_5833 node v).eval (node v) ≠ 0 := by
  simp only [auxDef_5833, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem aux_ne_zero_lem_1038 (hinj : Function.Injective node) (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    aux_sym_9362 ℚ (aux_sym_55 node b v) i i ≠ 0 := by
  simp only [aux_sym_9362, Matrix.map_apply, eval_eq_lem_115]
  exact_mod_cast pow_ne_zero _ (eval_ne_zero_lem_16 node hinj v)

theorem aux_eq_zero_lem_733 (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) :
    aux_sym_9362 ℚ (aux_sym_55 node b v) i j = 0 := by
  simp [aux_sym_9362, Matrix.map_apply, aux_eq_zero_lem_59 node b v i j h]

theorem matrix_eq_lem_191 (b : ℕ) :
    aux_sym_9362 ℚ (aux_sym_2849 node b) * aux_sym_9362 ℚ (aux_sym_5800 node b) = Matrix.blockDiagonal fun v => aux_sym_9362 ℚ (aux_sym_55 node b v) := by
  have h : aux_sym_9362 ℚ (aux_sym_2849 node b * aux_sym_5800 node b) = aux_sym_9362 ℚ (aux_sym_2849 node b) * aux_sym_9362 ℚ (aux_sym_5800 node b) :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [← h, matrix_eq_lem_232]
  exact Matrix.blockDiagonal_map _ _ Int.cast_zero

theorem det_lem (hinj : Function.Injective node) (b : ℕ) :
    IsUnit (aux_sym_9362 ℚ (aux_sym_2849 node b) * aux_sym_9362 ℚ (aux_sym_5800 node b)).det := by
  rw [matrix_eq_lem_191, Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Matrix.det_of_isLowerTriangular _ fun i j h => aux_eq_zero_lem_733 node b v i j (OrderDual.toDual_lt_toDual.mp h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => aux_ne_zero_lem_1038 node hinj b v i

theorem aux_eq_lem_3456 (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    (auxDef_7028 U).aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2849 node b) * aux_sym_9362 ℚ (aux_sym_5800 node b)) = auxDef_7028 U := by
  rw [matrix_eq_lem_191]
  unfold auxDef_7028
  rw [AuxStruct26.Sub.matrix_eq_lem_333]
  congr 1
  funext v
  exact aux_eq_lem_8513 (hU v) (aux_eq_zero_lem_733 node b v) (aux_ne_zero_lem_1038 node hinj b v)

end AuxNs8

theorem aux_eq_lem_10930 (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    ((auxDef_7028 U).map (aux_sym_9362 ℚ (aux_sym_5800 node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = pull node b (auxDef_7028 U) ∧
      ((pull node b (auxDef_7028 U)).map (aux_sym_9362 ℚ (aux_sym_2849 node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = auxDef_7028 U := by
  have hD := AuxNs8.det_lem node hinj b
  rw [Matrix.det_mul] at hD
  have hT : IsUnit (aux_sym_9362 ℚ (aux_sym_2849 node b)).det := isUnit_of_mul_isUnit_left hD
  have hP : IsUnit (aux_sym_9362 ℚ (aux_sym_5800 node b)).det := isUnit_of_mul_isUnit_right hD
  have hV := AuxNs8.aux_eq_lem_3456 (A := A) node hinj b hU
  unfold pull
  constructor
  · rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP)]
    have h_step_39840 : aux_sym_9362 ℚ (aux_sym_2849 node b) =
        (aux_sym_9362 ℚ (aux_sym_2849 node b) * aux_sym_9362 ℚ (aux_sym_5800 node b)) * (aux_sym_9362 ℚ (aux_sym_5800 node b))⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [h_step_39840, ← AuxStruct26.Sub.aux_eq_lem_255, hV]
  · rw [AuxStruct26.Sub.aux_eq_lem_36, AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ hT) (Matrix.nonsing_inv_mul _ hT),
      AuxStruct26.Sub.eq_of_matrix_lem_10, top_inf_eq]

end AuxNs6776

end aux_sym_10207.aux_sym_4778
