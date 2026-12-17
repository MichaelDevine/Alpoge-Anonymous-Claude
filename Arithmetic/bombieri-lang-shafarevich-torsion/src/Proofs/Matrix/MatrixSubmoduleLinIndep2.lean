module
public import Proofs.WittVector.WittDerivationKaehler

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

theorem aux_lem_9601 : matrixDetLinIndepDef_5 := by
  intro S κ L _ _ _ _ v aux_sym_6589
  set A : Matrix L κ S := Matrix.of fun l j => v j l
  have hcol : LinearIndependent S A.col := aux_sym_6589
  have h_step_26873 : Submodule.span S (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Module.finrank_fintype_fun_eq_card]
  obtain ⟨ι, a, ha, aux_sym_2720, hli⟩ := exists_linearIndependent' S A.row
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  let b : Module.Basis ι S (κ → S) := Module.Basis.mk hli (by rw [aux_sym_2720, h_step_26873])
  let e : κ ≃ ι := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_fintype_fun_eq_card (R := S), Module.finrank_eq_card_basis b]
  refine ⟨a ∘ e, (Matrix.isUnit_iff_isUnit_det _).mp ?_ |>.ne_zero⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective)

end aux_sym_5167.aux_sym_6953.AuxNs60
