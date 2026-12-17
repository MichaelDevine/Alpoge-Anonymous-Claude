import Proofs.General.AuxLemmas835
import Proofs.General.AuxLeLemmas82
import Proofs.General.AuxLemmas844
import Proofs.General.AuxLemmas880

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_279

theorem aux_lem_5511 (p : AuxNs5867) (s : AuxNs1675) (aux_sym_4531 : intermediateFieldDerivationAlgHomDef) :
    (AuxNs5494.auxDef_10963 → AuxNs237) ∧ (AuxNs5494.auxDef_14136 → auxDef_876) :=
  have c := AuxNs6255.aux_sym_7389
  have h := aux_sym_9494 p s aux_lem_16388 c.fld_1313 (c.aux_sym_8419 AuxNs3056 aux_lem_16388
    (aux_lem_20685 AuxNs3056 aux_lem_16388) c.fld_1313 (c.aux_sym_6472 AuxNs3056)
    (c.aux_sym_3678 AuxNs3056) c.fld_346) aux_sym_4531 aux_lem_3093 aux_le_lem_7570
  ⟨fun v => h.1 v (fun g => ack 16 (g + 5)) aux_le_lem_5988,
    fun v => h.2 v (fun g => ack 16 (g + 5)) aux_le_lem_5988⟩

end aux_sym_5167.aux_sym_7962.AuxNs2938
