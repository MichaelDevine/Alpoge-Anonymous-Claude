module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open NumberField Height

theorem aux_lem_18472 : AuxNs3106 := by
  intro F _ _ M y hy i
  have e : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [hy]
  rw [logHeight₁_eq_logHeight, e]
  exact logHeight_comp_le _ y

end aux_sym_5167.V.AuxNs296
