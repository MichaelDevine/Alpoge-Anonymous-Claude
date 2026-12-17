import Proofs.General.AuxLemmas757
import Proofs.General.AuxLemmas705
import Proofs.NumberField.NumberFieldPolyFinrank9

namespace aux_sym_5167.AuxNs2369
open aux_sym_7962

theorem aux_lem_29487 : numberFieldFinrankDef_37 (nestedBound_2 24) :=
  aux_lem_23558 finiteBad aux_lem_17466.aux_sym_5083 (aux_le_lem_4906 23) (fun s => (aux_sym_6661 s).1)
    fun s g n pos le => (((aux_sym_6661 s).2 g pos).2 n le).1

theorem aux_lem_2362 : numberFieldFinrankDef_48 (nestedBound_2 24) := aux_lem_32263 weilOfDiscs aux_lem_29487

end aux_sym_5167.AuxNs2369
