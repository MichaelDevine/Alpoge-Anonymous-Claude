import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix268

namespace Arithmetic2.FixedDegree
open Module Matrix

namespace MatrixLinearNs632

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem submodule_eq_of_matrix_inj_lem (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end MatrixLinearNs632

open MatrixLinearNs632 in
theorem matrix_linear_eq_lem_1516 : MatrixLinearNs632 := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' L M.row
  rw [submodule_eq_of_matrix_inj_lem M h] at h_mem_hyp_2074
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli h_mem_hyp_2074.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end Arithmetic2.FixedDegree
