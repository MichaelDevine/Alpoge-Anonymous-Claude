import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_24089 : auxDef_13066 := by
  intro ρ
  refine ⟨⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)ᵒᵈ), fun i j => ?_⟩,
    ⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)), fun i j => ?_⟩⟩
  · exact (Finsupp.Lex.single_lt_iff (α := (Fin ρ)ᵒᵈ)
      (a := OrderDual.toDual j) (b := OrderDual.toDual i)).trans OrderDual.toDual_lt_toDual
  · change toLex (Finsupp.single i 1) < toLex (Finsupp.single j 1) ↔ j < i
    exact Finsupp.Lex.single_lt_iff

end aux_sym_5167.AuxNs6225.AuxNs4727
