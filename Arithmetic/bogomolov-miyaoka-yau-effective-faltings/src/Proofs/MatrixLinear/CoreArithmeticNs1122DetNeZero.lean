module
public import Proofs.CoreArithmetic.CoreArithmeticNs1122MatrixLinearNs2904

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.CutOutInWeight.CoreArithmeticNs1122
open Matrix Module

namespace MatrixLinearNs2904

variable {F ι β : Type} [Field F]

theorem det_ne_zero_of_lin_indep_matrix_lem_2 [Fintype ι] [Fintype β] [DecidableEq β] (A : Matrix ι β F)
    (hA : A.rank = Fintype.card β) : ∃ f : β → ι, (A.submatrix f id).det ≠ 0 := by
  have htop : Submodule.span F (Set.range A.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_row, hA, Module.finrank_fintype_fun_eq_card])
  obtain ⟨κ, a, -, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' F A.row
  let b : Basis κ F (β → F) := Basis.mk hli (h_mem_hyp_2074.trans htop).ge
  let e : κ ≃ β := b.indexEquiv (Pi.basisFun F β)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent F fun i => (A.submatrix (a ∘ e.symm) id) i :=
    hli.comp e.symm e.symm.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp h_lin_indep_hyp_58)).ne_zero

theorem inj_prop_of_matrix_det_lem_2 [Fintype β] [DecidableEq β] (A : Matrix ι β F) (f : β → ι)
    (hf : (A.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro j k hjk
  by_contra coeff_ne_zero_of_val_lem
  exact hf (det_zero_of_row_eq coeff_ne_zero_of_val_lem (by ext l; simp [hjk]))

theorem det_eq_of_matrix_lem_56 [Fintype β] [DecidableEq β] (A : Matrix ι β F) (M : Matrix β β F) (i : ι) (j : β) :
    (A * M⁻¹) i j = (M.updateRow j (A i)).det / M.det := by
  have h1 : (A * M.adjugate) i j = (M.updateRow j (A i)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1, div_eq_inv_mul]

theorem matrix_linear_le_of_matrix_det_lem_42 [Fintype β] [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F) (f : β → ι)
    (hmax : ∀ g : β → ι, w (A.submatrix g id).det ≤ w (A.submatrix f id).det)
    (coeff_ne_zero_of_val_lem : (A.submatrix f id).det ≠ 0) (i : ι) (j : β) : w ((A * (A.submatrix f id)⁻¹) i j) ≤ 1 := by
  have mvpoly_poly_ideal_exists_lem_42 : (A.submatrix f id).updateRow j (A i) = A.submatrix (Function.update f j i) id := by
    ext k l
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [det_eq_of_matrix_lem_56, map_div₀, mvpoly_poly_ideal_exists_lem_42, div_le_one (w.pos coeff_ne_zero_of_val_lem)]
  exact hmax _

end MatrixLinearNs2904

open MatrixLinearNs2904 in
theorem matrix_linear_eq_lem_3430 : MatrixLinearNs2904 := by
  intro F ι β _ _ _ _ _ w A hA
  obtain ⟨f₀, hf₀⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 A hA
  have : Nonempty (β → ι) := ⟨f₀⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : β → ι => w (A.submatrix f id).det
  have coeff_ne_zero_of_val_lem : (A.submatrix f id).det ≠ 0 := w.pos_iff.mp ((w.pos hf₀).trans_le (hf f₀))
  refine ⟨⟨f, inj_prop_of_matrix_det_lem_2 A f coeff_ne_zero_of_val_lem⟩, A * (A.submatrix f id)⁻¹, coeff_ne_zero_of_val_lem, ?_,
    matrix_linear_le_of_matrix_det_lem_42 w A f hf coeff_ne_zero_of_val_lem⟩
  change A = A * (A.submatrix f id)⁻¹ * A.submatrix f id
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr coeff_ne_zero_of_val_lem), Matrix.mul_one]

end Arithmetic2.V.SharpForm.CutOutInWeight.CoreArithmeticNs1122
