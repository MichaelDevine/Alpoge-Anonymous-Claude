import Proofs.NumberField.NumberFieldPlaceMatrix2

namespace aux_sym_5167.AuxNs1036
open Module Matrix

namespace AuxNs1645

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem submodule_eq_of_matrix_lem_2 (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end AuxNs1645

open AuxNs1645 in
theorem aux_lem_3656 : AuxNs1645 := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' L M.row
  rw [submodule_eq_of_matrix_lem_2 M h] at h_step_26873
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli h_step_26873.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end aux_sym_5167.AuxNs1036
