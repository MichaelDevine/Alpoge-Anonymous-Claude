import Proofs.Matrix.MatrixSubmoduleLinearMap101
import Proofs.Matrix.MatrixDetSubmoduleEqZero4
import Proofs.Matrix.MatrixTraceSubmodule22
import Proofs.Matrix.MatrixRingHomComplexDefs3
import Proofs.Matrix.MatrixFinrankSubmoduleLe5
import Proofs.Measure.MeasureMatrixFinrankEq
import Proofs.Measure.MeasureMatrixComplex15
import Proofs.Measure.MeasureMatrixDetMem
import Proofs.Matrix.MatrixSubgroupComplex14
import Proofs.Matrix.MatrixDetSubmoduleEq42
import Proofs.Matrix.MatrixDetFinrankEqZero3
import Proofs.Matrix.MatrixComplexDeriv28
import Proofs.Matrix.MatrixDetFinrankEq26
import Proofs.Matrix.MatrixDetFinrankEq27
import Proofs.Matrix.MatrixDetSubmodule52
import Proofs.Measure.MeasurableMeasureMatrix19
import Proofs.Measure.MeasurableMeasureIntegrableEq51
import Proofs.Integration.IntegralComplexDeriv
import Proofs.Matrix.MatrixSubgroupFinsetEq3
import Proofs.Matrix.MatrixSubmoduleLinearMapEq68
import Proofs.Matrix.MatrixLinearMapExpEq
import Proofs.Matrix.MatrixSubmoduleExpEqZero
import Proofs.Matrix.MatrixDetTraceEq30
import Proofs.Matrix.MatrixExpFinsetEqZero
import Proofs.Matrix.MatrixSubgroupComplex10
import Proofs.Matrix.MatrixSubmoduleSubgroupLe3
import Proofs.Matrix.MatrixDetLinearMapLe5
import Proofs.Polynomial.PolyMatrixDetEq44
import Proofs.NumberField.NumberFieldMatrixDet66
import Proofs.Matrix.MatrixDetSubmoduleEq35
import Proofs.Matrix.MatrixSubmoduleLinearMapEq64
import Proofs.Matrix.MatrixTraceFinrank17
import Proofs.Metric.ComplexDistNorm7
import Proofs.Measure.MeasurableMeasureMatrixEqZero2
import Proofs.Measure.MeasurableMatrixComplexLe
import Proofs.Matrix.MatrixSubmoduleLinearMapMem6
import Proofs.Measure.MeasurableMeasureMatrixLe4
import Proofs.Matrix.MatrixDetSubgroupIff
import Proofs.Matrix.MatrixComplexDeriv27

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_7188.AuxNs366
open aux_sym_10278

structure aux_sym_9333 : Prop where
  cn : aux_sym_10665.auxDef_10560
  aux_sym_1771 : aux_sym_298.auxDef_11976
  aux_sym_5355 : aux_sym_298.auxDef_229
  aux_sym_3836 : aux_sym_10665.AuxNs317.auxDef_7998
  aux_sym_10256 : F.aux_sym_3740
  aux_sym_3555 : aux_sym_9078.auxDef_12687
  aux_sym_1247 : aux_sym_9078.AuxNs459
  aux_sym_1289 : aux_sym_5566.aux_sym_9564
  aux_sym_1539 : aux_sym_6671.E.auxDef_6171
variable (o : aux_sym_9333)
include o
theorem aux_sym_79 : aux_sym_10769 := A.aux_sym_79 o.cn o.aux_sym_1771
theorem aux_sym_6806 : aux_sym_8323 := A.aux_lem_12616 o.cn o.aux_sym_1771
theorem aux_sym_373 : AuxNs1720 := aux_sym_9159.aux_sym_373 (aux_sym_6806 o)
theorem aux_sym_6458 : auxDef_11313 := aux_sym_9159.aux_sym_6458 (aux_sym_6806 o)
theorem aux_decl_195 : auxDef_7120 := aux_lem_25004 (aux_sym_6806 o) (aux_sym_373 o) aux_lem_17640
theorem aux_sym_10973 : W.auxDef_11092 := aux_lem_7293 (aux_sym_6806 o) (aux_sym_373 o) (aux_sym_6458 o)
theorem aux_lem_30277 : finsetCardDef_81 := U.aux_lem_30277 o.aux_sym_3555 o.aux_sym_1247 aux_lem_28336
theorem aux_sym_4473 : auxDef_5048 := U.aux_sym_4473 (aux_lem_30277 o)
theorem aux_decl_456 : auxDef_650 := aux_sym_10278.H.aux_decl_456 (aux_lem_30277 o) U.aux_lem_12391 aux_lem_16173
theorem aux_sym_8427 : compactDef_4 := aux_sym_10278.H.aux_sym_8427 o.aux_sym_1771 o.aux_sym_5355 o.aux_sym_3836 (aux_sym_373 o)
theorem aux_sym_3217 : aux_sym_6529.submoduleDef_12 := aux_sym_6529.aux_sym_7990.aux_sym_3217 (aux_sym_373 o) aux_sym_4354.aux_sym_7989
theorem aux_sym_115 : W.aux_sym_3402 := aux_sym_10278.E.aux_sym_115 (aux_sym_79 o) (aux_sym_6806 o) A.aux_decl_187 (aux_sym_373 o) (aux_sym_6458 o) (aux_lem_27533 o.aux_sym_3555 o.aux_sym_1247) (aux_sym_10278.E.aux_sym_2728 A.aux_decl_187 aux_lem_32215) aux_sym_4354.aux_sym_7989
theorem aux_sym_4037 : aux_sym_6529.auxDef_13433 := aux_sym_6529.aux_lem_23880 (aux_sym_79 o) (aux_sym_6806 o) A.aux_sym_2025 (aux_sym_115 o) (aux_sym_3217 o) aux_sym_6529.aux_sym_7990.aux_sym_1427
theorem aux_sym_302 : W.auxDef_10267 := aux_sym_3200.aux_sym_302 o.cn (aux_sym_79 o) (aux_sym_6806 o) A.aux_decl_187 (aux_sym_373 o) (aux_sym_6458 o) aux_lem_10943
  (aux_sym_3200.proj o.cn o.aux_sym_1771 (aux_sym_79 o) (aux_sym_6806 o) A.aux_decl_187 (aux_sym_373 o) (aux_sym_6458 o) aux_lem_3438 (aux_lem_18950 (aux_sym_6806 o) A.aux_decl_187 (aux_sym_373 o) aux_lem_17640))
variable (aux_sym_10937 : auxDef_4082)
include aux_sym_10937
theorem aux_sym_8905 : aux_sym_7290 := aux_lem_31589 o.cn o.aux_sym_1771 (aux_sym_6806 o) (aux_sym_373 o) (aux_decl_195 o) aux_sym_10937
theorem aux_sym_6342 : auxDef_2554 := M.aux_sym_6342 (aux_sym_6806 o) A.aux_decl_187 (aux_sym_373 o) aux_sym_10937 (AuxNs406.aux_sym_9570 A.aux_decl_187).1 (aux_sym_79 o) A.aux_sym_2025 o.aux_sym_3555 o.aux_sym_1247 (M.aux_sym_3463 A.aux_decl_187 o.aux_sym_1289) o.aux_sym_1539 (U.aux_sym_10069 (aux_lem_30277 o))
omit o in
theorem aux_sym_5198 : auxDef_11465 := U.aux_sym_5198 aux_sym_10937 aux_lem_14949 aux_sym_9159.aux_sym_1389
theorem aux_lem_32326 : auxDef_1968 := aux_sym_6529.V.aux_lem_1083 o.cn o.aux_sym_10256 (aux_sym_6806 o) (aux_sym_373 o) (aux_sym_4473 o) (U.aux_sym_4293 aux_sym_10937) (aux_decl_456 o) (aux_sym_10973 o) (aux_sym_8905 o aux_sym_10937) (aux_sym_5198 aux_sym_10937)
theorem aux_sym_4091 : auxDef_2806 := aux_sym_6529.V.aux_lem_13527 o.cn o.aux_sym_10256 (aux_sym_6806 o) (aux_sym_373 o) (aux_sym_4473 o) (U.aux_sym_4293 aux_sym_10937) (aux_decl_456 o) (aux_sym_10973 o) (aux_sym_8905 o aux_sym_10937) A.aux_decl_187 (aux_sym_6342 o aux_sym_10937) (aux_sym_5198 aux_sym_10937) (aux_sym_3217 o)
theorem aux_sym_3997 : aux_sym_6529.auxDef_11504 := aux_sym_6529.V.aux_lem_29559 o.cn o.aux_sym_10256 (aux_sym_6806 o) (aux_sym_373 o) (aux_sym_4473 o) (U.aux_sym_4293 aux_sym_10937) (aux_decl_456 o) (aux_sym_10973 o) (aux_sym_8905 o aux_sym_10937) A.aux_decl_187 (aux_sym_6342 o aux_sym_10937)
theorem low : aux_sym_6529.expLogDef_13 := aux_sym_6529.V.aux_sym_1954 o.cn (aux_sym_6806 o) (aux_sym_373 o) (aux_sym_6458 o) aux_sym_6529.aux_sym_9805 (aux_sym_4473 o) (U.aux_sym_4293 aux_sym_10937) (aux_decl_456 o) (aux_sym_10973 o) (aux_sym_8905 o aux_sym_10937) (aux_sym_4037 o) (aux_sym_3217 o)

end aux_sym_6671.aux_sym_7188.AuxNs366
