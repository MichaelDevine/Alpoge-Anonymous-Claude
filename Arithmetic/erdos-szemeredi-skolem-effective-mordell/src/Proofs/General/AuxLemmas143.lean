import Proofs.General.AuxLemmas111
import Proofs.NumberField.NumberFieldMvpolyMatrix3
import Proofs.Measure.MeasureNumberFieldMvpoly
import Proofs.Measure.MeasureMvpolyPoly8
import Proofs.General.AuxLemmas357
import Proofs.General.AuxLemmas656
import Proofs.General.AuxLemmas523
import Proofs.Matrix.MatrixLinearMapRingHom10
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq7
import Proofs.NumberField.NumberFieldRingHomAlgHom2

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_7156 : intermediateFieldNumberFieldMvpolyDef_17 :=
  AuxNs4304.aux_lem_2412

theorem aux_lem_21350 (hP : auxDef_11304) : numberFieldMvpolyMatrixDef_29 :=
  aux_lem_10387 hP aux_lem_19140

theorem aux_lem_20354 (hC : aux_sym_5167.aux_sym_10678.Core.cardDef_28) (hP : auxDef_11304) :
    numberFieldMvpolyMatrixDef_45 :=
  aux_lem_14932 (aux_lem_9610 hC) (aux_lem_21350 hP)

theorem aux_lem_9755 (hC : aux_sym_5167.aux_sym_10678.Core.cardDef_28)
    (hP : auxDef_11304) : numberFieldMvpolyMatrixDef_30 :=
  aux_lem_25632 (aux_lem_20354 hC hP)

theorem aux_lem_19263 (hC : aux_sym_5167.aux_sym_10678.Core.cardDef_28) (hP : auxDef_11304) :
    intermediateFieldNumberFieldFinrankDef_3 :=
  aux_lem_28881 (aux_lem_20354 hC hP) AuxNs4304.aux_lem_10709
    AuxNs4304.aux_lem_712 aux_lem_7156
    AuxNs4304.aux_lem_5514

theorem aux_lem_16192 (hC : aux_sym_5167.aux_sym_10678.Core.cardDef_28) : intermediateFieldNumberFieldMatrixDef_4 :=
  aux_lem_17515 (aux_lem_9610 hC) AuxNs4304.aux_lem_32844
    aux_lem_18167

end aux_sym_5167.aux_sym_6953
