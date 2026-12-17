import Proofs.General.AuxLemmas1261
import Proofs.Polynomial.PolyZmodPrimeNeZero
import Proofs.Matrix.MatrixSubgroupZmod4
import Proofs.Matrix.MatrixSubringSubfield
import Proofs.Matrix.MatrixDetTrace27
import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealLe2
import Proofs.Matrix.MatrixDetRingHom28
import Proofs.PowerSeries.PowerSeriesMatrixDetEq3

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019

theorem aux_lem_31540 (h_step_55904 : AuxNs666) (h_step_40649 : matrixZmodPrimeDef_13)
    (h_step_709 : auxDef_1951) : numberFieldMatrixRingHomDef_3 :=
  aux_lem_28909 h_step_40649 (aux_lem_30561 h_step_40649) h_step_709
    (aux_lem_14766 (aux_lem_16947 h_step_55904) aux_lem_27579)
    aux_lem_10139 aux_lem_26193

theorem aux_lem_25786 : auxDef_7230 :=
  fun _ h_step_40649 h_step_709 => aux_lem_31540 aux_lem_13718 h_step_40649 h_step_709

end aux_sym_5167.AuxNs105.aux_sym_66
