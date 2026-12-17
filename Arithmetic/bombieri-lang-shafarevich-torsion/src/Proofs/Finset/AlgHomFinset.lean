import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace26
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.Submodule.SubmoduleIdealAlgHom

set_option autoImplicit false
noncomputable section
namespace aux_sym_3197.AuxNs4613

theorem aux_sym_1588 : aux_sym_3197.auxDef_2600 := by
  intro Ω R _ _ _ _
  refine ⟨fun A q hY h => aux_lem_371 A q hY h, fun ι _ y f h => ?_⟩
  obtain ⟨T, hT⟩ := aux_decl_440 (Ω := Ω) y f fun hf O hO hlt => by
    have pos : (⊥ : O.ValueGroup) < O.valuation f :=
      lt_of_le_of_lt bot_le (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hf))
    exact absurd (h O hO) (not_le.2 ((Finset.sup_lt_iff pos).2 fun i _ => hlt i))
  exact ⟨T, fun O => hT O _ _ (aux_sym_9017.aux_le_lem_338 _ O) (fun c m => aux_sym_9017.aux_le_lem_7029 (fun c : T => algebraMap Ω R c) O ⟨c, m⟩)
    (aux_sym_9017.aux_le_lem_10472 O y)⟩

end aux_sym_3197.AuxNs4613
