import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem4
import Proofs.IntermediateField.IntermediateFieldValuationDerivation28
set_option autoImplicit false
namespace aux_sym_9017.aux_sym_7442

theorem aux_sym_8860 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (eta : aux_sym_9017.auxDef_8522) (aux_sym_4978 : aux_sym_9017.auxDef_7272) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (fin : aux_sym_9017.auxDef_5734) : aux_sym_9017.auxDef_14185 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine aux_decl_21 ?_ fin aux_sym_4751 ge fr f f' aux_sym_7649 aux_sym_1466 aux_sym_9242 eta aux_sym_4978
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => AuxNs572.aux_decl_19 r.1 r.2 t, fun _ _ d d' => AuxNs572.aux_sym_158 j t d.dual d'.dual⟩
end aux_sym_9017.aux_sym_7442
