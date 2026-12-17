import Proofs.NumberField.NumberFieldMatrixLogLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly101
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadic
import Proofs.NumberField.NumberFieldPadicMatrixEq4
import Proofs.Padic.PadicMatrixSubgroup4
import Proofs.Padic.PadicMatrixSubgroupIff
import Proofs.Matrix.MatrixDetSubmoduleEq29
import Proofs.Matrix.MatrixSubmoduleFinset3
import Proofs.Matrix.MatrixDetFinrank21
import Proofs.Padic.PadicMatrixRingHom
import Proofs.Padic.PadicMatrixSubmoduleLe2
import Proofs.NumberField.NumberFieldMatrixSubmodule8
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq55
import Proofs.Padic.PadicPolyMatrixMem3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicEq2
import Proofs.Padic.PadicMatrixSubmodule10
import Proofs.Padic.PadicPolyMatrixLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix31
import Proofs.NumberField.NumberFieldPadicMatrixMem
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix22
import Proofs.NumberField.NumberFieldPadicMatrix5
import Proofs.Matrix.MatrixTraceComplexEq3
import Proofs.Matrix.MatrixDetTrace54
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace107
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceNeZero5
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicLe3
import Proofs.Polynomial.PolyMatrixTraceEqZero3
import Proofs.Matrix.MatrixDetTraceLe13
import Proofs.Matrix.MatrixSubmoduleLinearMapEq31
import Proofs.Matrix.MatrixDetTraceDefs6
import Proofs.Matrix.MatrixDetSubmoduleNeZero19
import Proofs.Matrix.MatrixDetTrace56
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero13
import Proofs.Matrix.MatrixSubmoduleLinearMapEq36
import Proofs.Polynomial.PolyMatrixDetEqZero5
import Proofs.Padic.PadicMatrixDetEqZero3
import Proofs.Padic.PadicMatrixFinrank
import Proofs.Matrix.MatrixSubmoduleSubgroupLe2
import Proofs.Matrix.MatrixSubmoduleSubgroup8
import Proofs.Padic.PadicMatrixDetNeZero
import Proofs.Padic.PadicMatrixSubgroup3
import Proofs.Padic.PadicMatrixSubmoduleEq

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2639.AuxNs366
open aux_sym_6929
theorem aux_sym_216 (_ : aux_sym_9078.F.auxDef_11238) (_ : aux_sym_10665.auxDef_10560) (_ : F.AuxNs5713) (_ : E.auxDef_6171) (_ : finrankSubmoduleLinearMapDef_2) (_ : auxDef_3471) (_ : complexSumDef_51) (_ : auxDef_11254) (_ : auxDef_5943) (_ : polyComplexDef_4) {S : aux_sym_10109}
    (_ : aux_sym_10278.complexLogFinsetDef_2 S) : auxDef_11668 := by
  have := aux_lem_7604; have := aux_lem_1069; have := aux_lem_30072; have := aux_lem_30181; have := aux_lem_15616; have := aux_lem_19273; have := aux_lem_32469
  have := aux_lem_10775; have := aux_lem_8173; have := aux_lem_14673; have := aux_lem_17065; have := aux_lem_1774; have := aux_lem_1330
  have := aux_sym_1633.aux_sym_1194; have := aux_sym_1633.aux_sym_2638; have := aux_sym_1633.aux_sym_6357; have := aux_sym_1633.aux_sym_2149; have := aux_sym_1633.aux_sym_6495; have := aux_sym_1633.aux_sym_205; have := aux_sym_1633.aux_sym_3042
  have := AuxNs1318.aux_sym_2094; have := AuxNs1318.set; have := AuxNs6770.aux_decl_25; have := AuxNs199.aux_sym_4759; have := aux_sym_7326.aux_sym_5452
  have : auxDef_650 := by apply aux_lem_18077 <;> with_reducible assumption
  have : auxDef_4493 := by apply AuxNs1546.aux_sym_5353 <;> with_reducible assumption
  have : auxDef_2849 := by apply AuxNs1546.aux_lem_14074 <;> with_reducible assumption
  have : auxDef_9279 := by apply aux_lem_13235 <;> with_reducible assumption
  have : auxDef_10127 := by apply aux_lem_15427 <;> with_reducible assumption
  have : aux_sym_6929.auxDef_11408 := by apply aux_lem_4492 <;> with_reducible assumption
  have : AuxNs3028 := by apply AuxNs188.aux_sym_94 <;> with_reducible assumption
  have : linearMapDef_97 := by apply AuxNs188.aux_lem_19809 <;> with_reducible assumption
  have : auxDef_4762 := by apply AuxNs188.aux_sym_5331 <;> with_reducible assumption
  have : auxDef_8735 := by apply AuxNs5395.aux_sym_18 <;> with_reducible assumption
  have : auxDef_4398 := by apply AuxNs2157.aux_sym_578 <;> with_reducible assumption
  have : aux_sym_10523 := by apply AuxNs6458.aux_sym_6786 <;> with_reducible assumption
  have : auxDef_773 := by apply aux_lem_6152 <;> with_reducible assumption
  have : AuxNs3054 := by apply AuxNs1318.aux_sym_7138 <;> with_reducible assumption
  have : auxDef_7153 := by apply AuxNs1318.aux_sym_7617 <;> with_reducible assumption
  have : complexFinsetCardDef_5 := by apply Ab.aux_sym_547 <;> with_reducible assumption
  have : complexProdDef_20 := by apply AuxNs1318.aux_sym_1361 <;> with_reducible assumption
  have : numberFieldFinrankComplexDef_4 := by apply aux_sym_4990.aux_sym_8339 <;> with_reducible assumption
  have : auxDef_12483 := by apply aux_sym_4990.aux_sym_7180 <;> with_reducible assumption
  have : aux_sym_8900 := by apply AuxNs6250.aux_sym_2003 <;> with_reducible assumption
  have : finrankDef_49 := by apply AuxNs5426.aux_sym_2970 <;> with_reducible assumption
  have : auxDef_12615 := by apply aux_sym_4990.aux_sym_2053 <;> with_reducible assumption
  have : subgroupZmodFinsetDef := by apply AuxNs5756.aux_sym_10715 <;> with_reducible assumption
  have : traceRingHomComplexDef := by apply aux_sym_8460.aux_sym_4345 <;> with_reducible assumption
  have : aux_sym_8085 := by apply aux_sym_8460.aux_sym_6198 <;> with_reducible assumption
  have : aux_sym_7659 := by apply aux_sym_5898.aux_sym_6682 <;> with_reducible assumption
  have : aux_sym_3096 := by apply aux_sym_5898.aux_sym_43 <;> with_reducible assumption
  have : auxDef_11956 := by apply AuxNs5903.aux_sym_1704 <;> with_reducible assumption
  apply AuxNs2578.aux_lem_22871 S <;> with_reducible assumption
end aux_sym_6671.aux_sym_2639.AuxNs366
