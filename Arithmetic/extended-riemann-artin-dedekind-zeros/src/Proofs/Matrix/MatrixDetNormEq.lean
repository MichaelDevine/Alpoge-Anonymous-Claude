module
public import Proofs.NumberField.NumberFieldMatrixFinrank49

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs2852

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem matrix_det_eq_lem_97 (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) :
    (aux_decl_305 ω (a • (1 : Matrix κ κ O))).det = Algebra.norm ℤ a ^ Fintype.card κ := by
  have h : aux_decl_305 ω (a • (1 : Matrix κ κ O)) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ κ ℤ) (Algebra.leftMulMatrix ω a) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    rw [Matrix.kroneckerMap_apply, Algebra.leftMulMatrix_eq_repr_mul]
    by_cases hki : k = i
    · subst hki
      simp [aux_decl_305]
    · simp [aux_decl_305, hki]
  rw [h, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Algebra.norm_eq_matrix_det ω]

end aux_sym_9833.Field.AuxNs2852
