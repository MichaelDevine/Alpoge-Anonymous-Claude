import Proofs.General.AuxLemmas703
import Proofs.Measure.MeasureComplexNhds2
import Proofs.Topology.ComplexEventuallyNhds2
import Proofs.Valuation.ValuationMvpolyAlgHomEq4
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankNonempty2

namespace aux_sym_5167.aux_sym_7962
open aux_sym_279 AuxNs2938

theorem aux_lem_3679 : intermediateFieldDerivationAlgHomDef :=
  have h := aux_sym_4310
  have aux_sym_1508 := aux_lem_1674
  have common := aux_lem_12407 aux_sym_8186
  have aux_sym_10485 := aux_lem_31369 h.aux_sym_4316 aux_lem_1690
  have proj := aux_lem_29434 aux_sym_8186 common
  have aux_sym_2006 := aux_lem_17163 aux_lem_12213 common aux_lem_1172
    (aux_lem_9207 (aux_lem_29119 aux_sym_1508) aux_lem_1172) aux_lem_1072 aux_lem_14516 proj
  aux_lem_2188 aux_sym_1508 (aux_lem_17625 h.aux_sym_3263 aux_sym_1508 (aux_lem_16400 h.aux_sym_5960) aux_lem_14925
      (AuxNs2499 aux_lem_14925) aux_lem_22780) (AuxNs3309 aux_sym_1508 aux_lem_14925 aux_lem_1858) AuxNs646
    aux_lem_17501 (aux_lem_16223 aux_sym_8186 h.cover aux_lem_1690 aux_sym_10485 (aux_lem_25889 aux_lem_1690 aux_sym_10485)
      (aux_lem_21787 h.bounded aux_lem_1690) (aux_lem_1630 h.aux_sym_1741 h.aux_sym_7218 aux_lem_1690))
    proj aux_sym_2006 aux_lem_33109 (aux_lem_1572 aux_sym_8186 (aux_lem_1455 aux_sym_8186) aux_sym_2006 aux_lem_33109)
    (aux_lem_31395 aux_sym_8186 (aux_lem_5589 aux_sym_8186 aux_sym_8431 common)) (aux_lem_16 aux_sym_8186 aux_sym_8431) positivity

end aux_sym_5167.aux_sym_7962
