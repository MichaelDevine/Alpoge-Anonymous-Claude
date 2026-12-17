import Proofs.Padic.PadicPolyRingHomLe
import Proofs.Matrix.MatrixSubmoduleLinearMapIff3
import Proofs.Polynomial.PolyComputableList
import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealLe

namespace AuxNs4304

theorem aux_lem_16820 [Primcodable SchemeGaloisNs.aux_sym_4014] (field : computableDef_38) : SubmoduleListStruct :=
  have : aux_sym_9224.aux_sym_7783.ComputableClass := ⟨field.1, field.2⟩
  ⟨list_ne_zero_lem_2, list_mem_lem, aux_lem_28529 list_mem_lem field,
    aux_sym_9224.AuxNs810.aux_mem_lem_2240 aux_sym_9224.aux_lem_26308, list_mem_lem_11, aux_iff_lem_934⟩

end AuxNs4304
