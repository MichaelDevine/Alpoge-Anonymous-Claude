import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq11

set_option autoImplicit false
namespace aux_sym_9017.AuxNs6253
theorem aux_sym_4751 : aux_sym_9017.auxDef_5391 := by
  refine ⟨fun k F L _ _ _ _ _ _ _ _ K _ _ j fg hg fr => ?_, fun k K _ _ _ _ fg F _ _ => ?_⟩
  · obtain ⟨σ, _, z, hz⟩ := aux_exists_lem_105 fg
    have aux_sym_5436 := aux_lem_26172 j hz fr.1 fr.2
    exact ⟨aux_sym_3431 hg j hz aux_sym_5436 fr.1, fun ι ψ h => aux_decl_142 hg j hz aux_sym_5436 h, fun F' L' _ _ _ _ _ _ j' s fr' => aux_lem_361 hg j hz aux_sym_5436 fr.1 j' s (aux_lem_26172 j' hz fr'.1 fr'.2)⟩
  · obtain ⟨σ, _, z, hz⟩ := aux_exists_lem_105 fg
    exact aux_sym_8502 hz F
end aux_sym_9017.AuxNs6253
