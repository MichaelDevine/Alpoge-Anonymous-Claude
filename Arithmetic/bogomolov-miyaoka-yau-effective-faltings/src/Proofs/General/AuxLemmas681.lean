import Proofs.Measure.MeasureFilterContinuousExists
import Proofs.General.AuxLemmas93
import Proofs.NumberField.NumberFieldPoly2
import Proofs.NumberField.NumberFieldPolyLinearMap2
import Proofs.NumberField.NumberFieldPoly
import Proofs.Matrix.MatrixZmodPrimeEq6
import Proofs.General.AuxLemmas27
import Proofs.General.AuxLemmas190
import Proofs.General.AuxLemmas91
import Proofs.General.AuxLemmas64
import Proofs.NumberField.NumberFieldNnreal8
import Proofs.General.AuxLemmas756

namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_lem_1327 (ring : auxDef_5163) (aux_sym_654 : numberFieldDef_59) (frame : numberFieldFinrankDef_87) (basis : AuxNs1148)
    (h_step_54411 : numberFieldDef_203) (aux_sym_6199 : aux_sym_388.AuxStruct41) (aux_sym_7389 : aux_sym_388.AuxNs5867) : auxDef_7103 :=
  aux_lem_21412 ring fun F _ _ T s m J hyp one aux_sym_5952 =>
    aux_sym_388.aux_lem_1086 (aux_lem_16742 (G.aux_sym_1987.elim aux_nonempty_lem_94)) aux_sym_388.aux_lem_18198 AuxNs263.aux_lem_28236
      (aux_lem_9910 aux_lem_12615 aux_lem_23403) ring aux_sym_654 frame basis h_step_54411 (aux_lem_28008 AuxNs4129.aux_lem_17218)
      aux_sym_6199 aux_sym_7389 F T s m J hyp one (AuxNs21.finrank_log_iff_of_number_field_lem.1 aux_sym_5952)

end aux_sym_5167.Flat
