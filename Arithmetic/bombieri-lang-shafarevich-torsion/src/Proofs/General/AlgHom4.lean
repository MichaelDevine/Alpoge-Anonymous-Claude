import Proofs.General.AuxDefs6
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq6

namespace aux_sym_7646

theorem aux_lem_15801 : AuxStruct246 → auxDef_248 := by
  intro _ N n k E _ _ _ _ P x D p h hx li f hf
  exact aux_sym_3388.aux_decl_21 P x D (fun K _ _ y a b => (h K (algebraMap k K) y ⟨a, b⟩).imp fun w q v m => q.2.ge m) hx li f hf

end aux_sym_7646
