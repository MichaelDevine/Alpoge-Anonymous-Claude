import Proofs.NumberField.NumberFieldPlaceValuationIff8
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly13
import Proofs.Measure.MeasurableMeasureIntermediateFieldLe2
import Proofs.NumberField.NumberFieldKaehlerCompact
import Proofs.Scheme.MeasureSchemeIntermediateFieldDefs
import Proofs.Scheme.MeasureSchemeIntermediateFieldMem
import Proofs.Scheme.SchemeNumberFieldKaehlerEq
import Proofs.Scheme.SchemeNumberFieldKaehler10
import Proofs.NumberField.NumberFieldPlaceMatrixNeZero7
import Proofs.Matrix.MatrixDetRingHomEq9
import Proofs.Scheme.SchemeSheafNumberFieldEq5
import Proofs.Scheme.MeasureSchemeSheaf
import Proofs.Measure.MeasurableMeasureIntegral38
import Proofs.NumberField.NumberFieldSubmoduleLinearMap
import Proofs.Scheme.SchemeNumberFieldDerivation
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe3
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldBijective
import Proofs.Scheme.SchemeNumberFieldKaehler7
import Proofs.Scheme.MeasureSchemeNumberFieldNeZero
import Proofs.Scheme.MeasureSchemeIntermediateFieldEq2
import Proofs.Scheme.SchemeNumberFieldPlace3
import Proofs.Scheme.SchemeNumberFieldPlace7
import Proofs.NumberField.NumberFieldPolyMatrixEq7

namespace aux_sym_5167.AuxNs6225.aux_sym_956

theorem aux_decl_348 (k : AuxStruct41) : AuxNs2194 :=
  have int := AuxNs1534 k
  have aux_sym_5542 := AuxNs4878 k int
  have aux_sym_5928 := aux_lem_6128 k int
  have h_step_18684 := AuxNs4711 k
  have sec := AuxNs730 k AuxNs621 h_step_18684
  have aux_sym_5846 := AuxNs2669 k sec (AuxNs1450 k) (aux_sym_8487 k.aux_lem_276)
  have ind := AuxNs4876 AuxNs621
  have aux_sym_5818 := aux_lem_25012 k (AuxNs2757 k.aux_lem_276) (AuxNs1484 k.aux_lem_276)
  have h_step_2449 := AuxNs2544 k int aux_sym_5542 aux_sym_5928 sec
  ⟨k, AuxNs1481 k AuxNs621, AuxNs4791 AuxNs621 aux_sym_5818 (AuxNs5000 k),
    AuxNs5863 AuxNs621 aux_sym_5846 (aux_lem_9512 k h_step_18684 (AuxNs3257 k.aux_lem_276 AuxNs621) sec) ind aux_sym_5818 AuxNs4414 (AuxNs5000 k), h_step_2449, aux_sym_5846, ind,
    AuxNs6198 AuxNs621 ind, aux_sym_5818, AuxNs4414, AuxNs5546 k.aux_lem_276, AuxNs6064 k, aux_lem_22620 k int aux_sym_5542 aux_sym_5928 sec aux_sym_5846 h_step_2449⟩

theorem aux_sym_5091 (k : AuxStruct41) : submoduleDef_79 := (aux_decl_348 k).aux_sym_5091

theorem aux_lem_7474 (k : AuxStruct41) : finrankSubmoduleLogDef := aux_lem_23156 (aux_decl_348 k)

theorem aux_lem_23112 (k : AuxStruct41) : finrankLogNnrealDef_2 := AuxNs3242 (aux_decl_348 k)

theorem aux_lem_23819 (k : AuxStruct41) : finrankDef_70 := aux_lem_5574 (aux_decl_348 k)

end aux_sym_5167.AuxNs6225.aux_sym_956
