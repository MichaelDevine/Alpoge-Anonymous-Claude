import Proofs.General.AuxLemmas757
import Proofs.General.AuxLemmas705
import Proofs.NumberField.NumberFieldPolyFinrank9
import Proofs.General.AuxLemmas676

namespace aux_sym_5167.AuxNs2369

theorem discMordell_ack : numberFieldFinrankDef_37 fun s => ack 19 (s + 5) :=
  aux_lem_23558 (G' := fun s => ack 19 (s + 5)) finiteBad aux_lem_17466.aux_sym_5083 (fun _ => le_rfl)
    (fun s n le F E _ _ _ _ _ P u f α S deg a b c => ((aux_lem_22832 s).1 n le F E P u f α S deg a b c).trans
      (aux_lem_1077 S le_rfl (Nat.cast_le.2 (ack_mono_left _ (by norm_num)))))
    fun s g n pos le => (((aux_lem_22832 s).2 g pos).2 n le).1

theorem sharpMordellWith_ack : numberFieldFinrankDef_48 fun s => ack 19 (s + 5) := aux_lem_32263 weilOfDiscs discMordell_ack

end aux_sym_5167.AuxNs2369
