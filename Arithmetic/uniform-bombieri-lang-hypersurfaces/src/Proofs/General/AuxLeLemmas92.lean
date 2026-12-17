import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe5
import Proofs.Submodule.SubmoduleComputable

set_option autoImplicit false
namespace AuxNs2186.AuxNs776.W
open AuxNs2186.W AuxNs2186.AuxNs2027
theorem aux_le_lem_165 (s : ℕ) : aux_sym_135 s s s ≤ E (100 ^ 1) s := by
  unfold aux_sym_135
  exact aux_sym_5701.mono (j := 14) (.add (.mul (.add (.mul .aux_decl_256 (.add (.add (.mul (.mul .aux_decl_256 .aux_decl_256) (.mul (.mul .aux_sym_373 .aux_decl_256) .aux_decl_256))
    (.mul (.aux_decl_289 (.mul (.mul .aux_decl_256 (.mul .aux_decl_256 (.add .aux_decl_256 .aux_decl_256))) .aux_decl_256)) .aux_decl_256)) (.mul .aux_decl_256 .aux_decl_256))) (.mul .aux_decl_256 (.mul .aux_decl_256 (.add .aux_decl_256 .aux_decl_256)))) .aux_decl_256) (.mul (.aux_decl_289 .aux_decl_256) .aux_decl_256))
theorem aux_sym_4886 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_3308 : aux_sym_9017.ringHomAlgHomProdDef) (eta : aux_sym_9017.auxDef_8522) : AuxNs2186.W.auxDef_14138 := by
  refine ⟨fun s => aux_sym_135 s s s, aux_le_lem_165, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := aux_sym_9017.AuxNs5130.ne_zero_of_mvpoly_option_lem_2 aux_sym_7649 aux_sym_3308 f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => submodule_le_lem_4 _ a b (h g u)⟩
end AuxNs2186.AuxNs776.W
