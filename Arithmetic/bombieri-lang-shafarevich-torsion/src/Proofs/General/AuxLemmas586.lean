import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.General.AuxMonoLemmas
set_option autoImplicit false

open aux_sym_3085.P.AuxNs1814 in
theorem aux_sym_3085.P.aux_sym_7488 : aux_sym_3085.auxDef_8356 := by
  unfold aux_sym_3085.auxDef_8356 aux_sym_3085.aux_sym_8248
  exact ⟨fun _ _ _ _ a b => mono (by omega) (by omega), fun _ _ => le _ _, fun _ _ _ h => aux_sym_111 h (by omega), fun _ _ _ => aux_sym_158 _ _ (by omega),
    fun _ a _ p => aux_sym_9019 (by omega) p, fun j R a b => ⟨aux_sym_162 j R, aux_sym_843 (by omega) a b⟩⟩
