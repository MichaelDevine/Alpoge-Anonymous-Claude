import Proofs.General.AuxLemmas758
import Proofs.General.AuxLemmas853
import Proofs.General.AuxLemmas907
import Proofs.General.AuxLemmas842
import Proofs.General.AuxLemmas764
import Proofs.NumberField.NumberFieldPlacePolyLe7

namespace aux_sym_5167.aux_sym_7962.AuxNs3968
open Cone

theorem aux_lem_220 : aux_decl_618 := aux_sym_10109.aux_sym_7389.top aux_sym_8186 (AuxNs896.aux_lem_220 aux_sym_8186).aux_sym_8474 aux_sym_279.aux_lem_16388 AuxNs204.aux_decl_89

theorem aux_lem_10251 : auxDef_10378 System.algHomDef_235 :=
  aux_lem_220.2.2.1 aux_sym_8186 (AuxNs896.aux_lem_220 aux_sym_8186).aux_sym_8474 AuxNs204.aux_decl_89 aux_lem_220.1 aux_lem_19535
    (AuxNs4853.aux_sym_6954 (AuxNs896.aux_lem_220 aux_sym_8186).aux_sym_8474 AuxNs204.aux_decl_89 AuxNs5779.aux_sym_7389.aux_sym_1774 AuxNs5779.aux_sym_6138) aux_sym_916
    aux_sym_1613

theorem aux_sym_4531 : auxDef_10378 System.AuxNs5246 := fun g S Q co cell pos h =>
  aux_lem_33339 Q (aux_lem_220.1 g S Q co cell pos h) (aux_lem_10251 g S Q co cell pos h)

end aux_sym_5167.aux_sym_7962.AuxNs3968
