import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.X
open aux_sym_9078

def subgroupDef_13 : Prop := ∀ g M, 0 < M → aux_sym_5807 g ∣ M → ∀ Γ : Subgroup (aux_sym_5458 g), (∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ) →
  ∀ V, aux_sym_223 (aux_sym_4531 Γ) V → ∀ δ D K, AuxNs317 D K → complexDef_231 K M δ V → ∀ W, auxDef_1201 (aux_sym_4531 Γ) Γ V W →
    complexDef_231 Set.univ M (aux_sym_8248 12 (aux_sym_1797 g M δ 1 * D + M ^ (2 * g) + M + 65536)) W

end aux_sym_3620.X
