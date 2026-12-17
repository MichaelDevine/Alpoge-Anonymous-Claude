module
public import Proofs.Measure.MeasurePolyMatrix14
import Proofs.MvPolynomial.MvpolyPolyMatrix161

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs4932
variable {A : Type} [CommRing A] {μ ι κ : Type}

def aux_sym_199 (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem eq_of_matrix_lem_644 {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * aux_sym_199 A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩] <;> simp_all [aux_sym_199, Fin.ext_iff]

theorem coeff_eq_of_poly_matrix_lem {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r :
    Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (aux_sym_199 A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← AuxNs1672.coeff_sum_eq_of_poly_lem_32 hf,
    ← AuxNs1672.coeff_sum_eq_of_poly_lem_32 hf']
  rw [Finset.sum_mul_sum, finsetSum_coeff, Matrix.mul_apply,
      Fintype.sum_prod_type]; simp only [finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow]
  simp only [aux_sym_199, Matrix.kroneckerMap_apply, ht, ht']; split_ifs <;> ring_nf

theorem of_poly_lem_55 {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree
    + d' < e')
    (n : ℕ) : aux_sym_199 A e e' n * polyMatrixCoeffDef_3 q (d + 1) e ⊗ₖ polyMatrixCoeffDef_3 q' (d' + 1) e' =
      polyMatrixCoeffDef_3 (q * q') (d + d' + 1) n * aux_sym_199 A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  have deg {p : A[X]} {c e : ℕ} (k : Fin (c + 1)) (h : p.natDegree + c < e) :
      (p * X ^ (k : ℕ)).degree < ((e : ℕ) : WithBot ℕ) :=
    (AuxNs1672.lt_of_poly_lem_7 le_rfl (AuxNs1672.poly_lt_lem_22 k)).trans_le
      (by exact_mod_cast (show c + 1 + p.natDegree ≤ e by omega))
  rw [eq_of_matrix_lem_644 _ _ _ _ (by omega),
    coeff_eq_of_poly_matrix_lem _ _ _ _ _ (deg i hq) (deg j hq') (fun _ => rfl) (fun _ => rfl)]
  simp only [polyMatrixCoeffDef_3, pow_add]; ring_nf

theorem of_matrix_lem_40 (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    aux_sym_199 A (d + 1) (d' + 1) (d + d' + 1) * matrixDef_277 g (d + 1) ⊗ₖ matrixDef_277 g (d' + 1) =
      matrixDef_277 g (d + d' + 1) * aux_sym_199 A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [eq_of_matrix_lem_644 _ _ _ _ (by omega), coeff_eq_of_poly_matrix_lem _ _ _ _ _
      (AuxNs1672.lt_of_matrix_lem_2 g i)
    (AuxNs1672.lt_of_matrix_lem_2 g j) (fun _ => rfl) (fun _ => rfl)]
  simp only [matrixDef_277]
  rw [show d + d' + 1 - 1 - (i + j : ℕ) = (d + 1 - 1 - i) + (d' + 1 - 1 - j) by omega]
  congr 1; ring_nf

theorem aux_lem_17340 (p : A × A) (d d' : ℕ) :
    aux_sym_8762 p (d + d' + 1) * aux_sym_199 A (d + 1) (d' + 1) (d + d' + 1) =
      aux_sym_10991 A (fun _ : Unit => ((), ())) * aux_sym_8762 p (d + 1) ⊗ₖ aux_sym_8762 p (d' + 1) := by
  ext r ⟨i, j⟩
  rw [eq_of_matrix_lem_644 _ _ _ _ (by omega)]; simp [Matrix.mul_apply, aux_sym_10991, aux_sym_8762,
      Matrix.kroneckerMap_apply]
  rw [show d + d' - (i + j : ℕ) = (d - i) + (d' - j) by omega]; ring_nf

end AuxNs4932
end aux_sym_10033
end aux_sym_4249
