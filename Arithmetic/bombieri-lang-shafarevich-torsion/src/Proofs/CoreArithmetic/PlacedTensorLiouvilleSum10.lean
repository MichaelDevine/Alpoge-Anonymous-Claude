module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370
import Proofs.PolynomialRings.MatrixLinearOneNsCoeffEq6

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs2876
variable {A : Type} [CommRing A] {μ ι κ : Type}

def sumDef_10 (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem core_arithmetic_eq_of_matrix_lem_614 {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * sumDef_10 A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [sumDef_10]
  · rw [sumDef_10, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem coeff_eq_of_matrix_lem_2 {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (sumDef_10 A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← MatrixLinearOneNs.coeff_eq_of_deg_sum_lem_10 hf, ← MatrixLinearOneNs.coeff_eq_of_deg_sum_lem_10 hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, sumDef_10]
  simp

theorem core_arithmetic_eq_of_nat_deg_lem {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : sumDef_10 A e e' n * matrixCoeffDef_6 q (d + 1) e ⊗ₖ matrixCoeffDef_6 q' (d' + 1) e' =
      matrixCoeffDef_6 (q * q') (d + d' + 1) n * sumDef_10 A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (MatrixLinearOneNs.deg_lt_of_nat_deg_lem_4 (q := q) le_rfl (MatrixLinearOneNs.deg_lt_lem_30 i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [coeff_eq_of_matrix_lem_2 _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    core_arithmetic_eq_of_matrix_lem_614 _ _ i j (by omega), matrixCoeffDef_6, mul_mul_mul_comm, pow_add]

theorem core_arithmetic_eq_of_matrix_lem_102 (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    sumDef_10 A (d + 1) (d' + 1) (d + d' + 1) * matrixDef_736 g (d + 1) ⊗ₖ matrixDef_736 g (d' + 1) =
      matrixDef_736 g (d + d' + 1) * sumDef_10 A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [coeff_eq_of_matrix_lem_2 _ _ r i j (MatrixLinearOneNs.deg_lt_of_matrix_lem g i) (MatrixLinearOneNs.deg_lt_of_matrix_lem g j) (fun _ => rfl) fun _ => rfl,
    core_arithmetic_eq_of_matrix_lem_614 _ _ i j (by omega), matrixDef_736, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem core_arithmetic_eq_lem_13434 (p : A × A) (d d' : ℕ) :
    matrixDef_770 p (d + d' + 1) * sumDef_10 A (d + 1) (d' + 1) (d + d' + 1) =
      IsCoreArithmeticExistsPred526 A (fun _ : Unit => ((), ())) * matrixDef_770 p (d + 1) ⊗ₖ matrixDef_770 p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [core_arithmetic_eq_of_matrix_lem_614 _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, matrixDef_770, matrixDef_770, matrixDef_770, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [IsCoreArithmeticExistsPred526]

end CoreArithmeticNs2876
end ConvexMeasureNs2026
end PlacedTensorLiouville
