module
public import Proofs.Matrix.MatrixDetLinIndep6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix

variable {F ι κ : Type}

private def matrixDef_221 [Field F] (x : ι → F) (V : Matrix κ ι F) : Matrix κ ι F := Matrix.of fun a l => V a l / x l

private lemma eq_of_matrix_lem_909 [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) :
    matrixDef_211 x V I = (matrixDef_221 x V).submatrix id I := rfl

private lemma lin_indep_of_matrix_lem_4 [Field F] [Fintype κ] (x : ι → F) (V : Matrix κ ι F) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent F V.row) : LinearIndependent F (matrixDef_221 x V).row := by
  rw [Fintype.linearIndependent_iff] at hV ⊢
  intro g hg
  apply hV g
  funext l
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, matrixDef_221, row, of_apply] at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row]
  have : (∑ a, g a * V a l) = (∑ a, g a * (V a l / x l)) * x l := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by field_simp [hx l]
  rw [this, h, zero_mul]

private lemma aux_ne_zero_lem_465 [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (W : Matrix κ ι F) (hW : LinearIndependent F W.row) :
    ∃ I : κ → ι, (W.submatrix id I).det ≠ 0 := by
  obtain ⟨κ', a, ha, h_step_26873, hli⟩ : ∃ (κ' : Type) (a : κ' → ι), Function.Injective a ∧
      Submodule.span F (Set.range (W.col ∘ a)) = Submodule.span F (Set.range W.col) ∧
      LinearIndependent F (W.col ∘ a) := exists_linearIndependent' F W.col
  have : Fintype κ' := Fintype.ofInjective a ha
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, h_step_26873, ← rank_eq_finrank_span_cols,
      hW.rank_matrix]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent F (W.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact (isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hcols) |>.ne_zero

private lemma eq_of_matrix_lem_286 [Field F] [DecidableEq κ] (W : Matrix κ ι F) (I : κ → ι) (a : κ) (l : ι) :
    (W.submatrix id I).updateCol a (fun b => W b l) = W.submatrix id (Function.update I a l) := by
  ext b c
  by_cases h : c = a
  · subst h; simp
  · simp [updateCol_ne h, Function.update_of_ne h]

private lemma of_matrix_lem_158 [Field F] [Fintype κ] [DecidableEq κ] (W : Matrix κ ι F) (I : κ → ι) (a : κ) (l : ι) :
    ((W.submatrix id I)⁻¹ * W) a l =
      (W.submatrix id (Function.update I a l)).det / (W.submatrix id I).det := by
  have h : ((W.submatrix id I)⁻¹ * W) a l = ((W.submatrix id I)⁻¹ *ᵥ fun b => W b l) a := by
    simp [mul_apply, mulVec, dotProduct]
  rw [h, inv_def, smul_mulVec, ← cramer_eq_adjugate_mulVec, Pi.smul_apply, cramer_apply,
    eq_of_matrix_lem_286, Ring.inverse_eq_inv, smul_eq_mul, div_eq_inv_mul]

theorem aux_sym_5780 : auxDef_5383 := by
  intro F ι κ _ _ _ _ w x V hx hV
  set W := matrixDef_221 x V
  obtain ⟨I₁, hI₁⟩ := aux_ne_zero_lem_465 W (lin_indep_of_matrix_lem_4 x V hx hV)
  obtain ⟨I, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun I : κ → ι => w (W.submatrix id I).det)
    ⟨I₁, Finset.mem_univ _⟩
  have hpos : 0 < w (W.submatrix id I).det :=
    lt_of_lt_of_le (w.pos hI₁) (hmax I₁ (Finset.mem_univ _))
  have hI : (W.submatrix id I).det ≠ 0 := (w.pos_iff).mp hpos
  refine ⟨I, hI, fun a l => ?_⟩
  have hentry : ((matrixDef_211 x V I)⁻¹ * V) a l / x l = ((W.submatrix id I)⁻¹ * W) a l := by
    rw [eq_of_matrix_lem_909]
    simp only [mul_apply, Finset.sum_div, W, matrixDef_221, of_apply, mul_div_assoc]
  rw [hentry, of_matrix_lem_158, map_div₀]
  exact div_le_one_of_le₀ (hmax _ (Finset.mem_univ _)) hpos.le

end aux_sym_5167.V.AuxNs1303
