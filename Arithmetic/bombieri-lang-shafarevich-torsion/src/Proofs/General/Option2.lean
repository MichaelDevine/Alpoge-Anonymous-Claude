import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe16
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_734 (he : aux_sym_3085.auxDef_260) : aux_sym_3085.auxDef_6416 := by
  intro ι _ k x fd m
  obtain ⟨N, a, b, c⟩ := aux_sym_3085.P.AuxNs5604.aux_decl_21 k (aux_sym_3085.aux_sym_62 x) none rfl (fun o => o.rec k.one_mem m) aux_sym_3085.ht fun F _ _ => he (Option ι) F
  exact ⟨N, a, b, fun v n u i => c v n u (some i)⟩
