import Proofs.General.AuxDefs7
import Proofs.Matrix.MatrixMod17
import Proofs.Matrix.MatrixTraceSubmoduleEq5
import Proofs.Matrix.MatrixTraceFinrank8
import Proofs.Matrix.MatrixTraceSubmodule5
import Proofs.Matrix.MatrixTraceSubmoduleEq3
import Proofs.Matrix.MatrixDetTraceLe5
import Proofs.Polynomial.PolyMatrixSubmoduleEq2
import Proofs.Matrix.MatrixDetTraceEq8
import Proofs.Matrix.MatrixComplexDerivEq5
import Proofs.Calculus.ComplexDerivFilterEq2
import Proofs.Matrix.MatrixComplexDerivEq11
import Proofs.Submodule.FinrankSubmoduleLinearMap3
import Proofs.Matrix.MatrixSubmoduleComplexEqZero
import Proofs.General.SubgroupCardComap
import Proofs.Submodule.FinrankSubmoduleLinIndep4
import Proofs.Matrix.MatrixDetFinrank2
import Proofs.Galois.GaloisIntermediateFieldFinrankLe
import Proofs.IntermediateField.IntermediateFieldMatrixDetLe
import Proofs.Matrix.MatrixDetZmodEq4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq7
import Proofs.Matrix.MatrixZmodComplexEq4
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq4
import Proofs.Submodule.SubmoduleZmodFinsetLe
import Proofs.Galois.GaloisIntermediateFieldMatrixEq2
import Proofs.General.LogLe4
import Proofs.Submodule.FinrankSubmoduleComplex
import Proofs.Matrix.MatrixDetFinrankEq4
import Proofs.Matrix.MatrixFinrankComplexEq
import Proofs.Matrix.MatrixComplexDerivEq2
import Proofs.Matrix.MatrixRingHomComplexEq6
import Proofs.Matrix.MatrixTraceComplex2
import Proofs.Matrix.MatrixSubmoduleLinearMapLe4
import Proofs.Matrix.MatrixSubmoduleLinearMap35
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq11
import Proofs.Matrix.MatrixTraceSubmodule

set_option autoImplicit false
namespace aux_sym_9078.aux_sym_7320

theorem aux_sym_10276 : AuxNs5464 where
  hA1 := aux_sym_2859.aux_lem_1878
  hA2 := aux_sym_2859.aux_lem_5356
  aux_sym_5044 := aux_sym_2859.aux_lem_21826
  aux_sym_9466 := aux_sym_2859.aux_sym_7925
  aux_sym_1810 := aux_sym_2859.aux_lem_20589
  hB1 := aux_sym_2859.aux_lem_15057
  aux_sym_4104 := aux_sym_2859.aux_lem_22284
  aux_sym_8842 := aux_sym_2859.aux_lem_12042
  aux_sym_5852 := aux_sym_2859.aux_lem_16185
  aux_sym_4132 := aux_sym_2859.aux_lem_7387
  aux_sym_9176 := aux_sym_2859.aux_lem_7285
  aux_sym_9197 := aux_sym_2859.aux_lem_16067
  aux_sym_6985 := aux_sym_2859.aux_decl_742
  aux_sym_9870 := aux_sym_2859.aux_decl_746
  aux_sym_9118 := aux_sym_2859.aux_lem_13189
  aux_sym_2752 := aux_sym_2859.aux_lem_9553
  aux_sym_2909 := aux_sym_2859.aux_lem_12005
  aux_sym_8179 := aux_sym_2859.aux_decl_648
  aux_sym_6041 := aux_sym_2859.aux_lem_32275
  fld_2178 := aux_sym_2859.aux_lem_2849
  hD0 _ := aux_sym_2859.aux_decl_271
  aux_sym_5308 := aux_sym_2859.D.aux_lem_570
  aux_sym_1621 := aux_sym_2859.aux_sym_6133
  hR1 := aux_sym_2859.aux_decl_167
  aux_sym_1266 := aux_sym_2859.Z.aux_sym_7014
  hZ2 := aux_sym_2859.Z.aux_sym_619
  hK0 _ := aux_sym_2859.aux_sym_5270
  fld_2214 := aux_sym_2859.aux_sym_3550
  aux_sym_4735 := aux_sym_2859.aux_decl_150
  aux_sym_2947 _ _ := aux_sym_2859.e2
  aux_sym_3652 := aux_sym_2859.aux_sym_7858
  aux_sym_4384 := aux_sym_2859.aux_sym_755
  aux_sym_6491 := aux_sym_2859.aux_sym_6595
  hF0 := aux_sym_2859.aux_sym_1305
  aux_sym_2568 := aux_sym_2859.aux_decl_182
  aux_sym_4641 := aux_sym_2859.aux_decl_330
  hD1 := aux_decl_247
  fld_1702 := aux_sym_3693
  aux_sym_8433 := aux_decl_328
  aux_sym_4939 := aux_decl_137
  aux_sym_7803 := aux_decl_48
  aux_sym_7114 := aux_sym_8244
  aux_sym_4670 := aux_sym_10718
  aux_sym_6163 := aux_sym_1654
  aux_sym_9153 := aux_sym_4651
  aux_sym_8491 := aux_sym_712
  aux_sym_7004 := T.aux_sym_421
  aux_sym_1374 := T.aux_sym_9160
  aux_sym_9572 := T.aux_decl_162
  hK1 := T.aux_sym_5336
  aux_sym_10464 := T.aux_decl_177
  aux_sym_9822 := T.aux_lem_7011
  aux_sym_5705 := T.aux_lem_19356
  aux_sym_9278 := T.aux_sym_9222
  aux_sym_2708 := T.aux_sym_8421
  aux_sym_8951 := T.aux_sym_9739
  aux_sym_2979 := T.aux_sym_7625
  fld_1311 := aux_lem_30798
  fld_1348 := aux_lem_12959
  hCX := aux_lem_28396

theorem aux_lem_29062 (f : Frame) : auxDef_37 ∧ auxDef_13293 ∧ (aux_sym_6091 → aux_sym_7375) := aux_decl_351 aux_sym_10276 f

theorem aux_lem_9327 : aux_sym_2859.intermediateFieldMatrixFinrankDef_3 := aux_sym_10276.fld_2178 aux_sym_10276.hA1 (aux_sym_10276.aux_sym_2752 aux_sym_10276.hA1 (aux_sym_10276.aux_sym_5044 aux_sym_10276.hA2)
  (aux_sym_10276.aux_sym_4132 aux_sym_10276.hB1 aux_sym_10276.aux_sym_4104 aux_sym_10276.aux_sym_8842 aux_sym_10276.aux_sym_5852) aux_sym_10276.aux_sym_9197 (aux_sym_10276.aux_sym_6985 aux_sym_10276.hA1)
  (aux_sym_10276.aux_sym_9870 aux_sym_10276.aux_sym_9176 (aux_sym_10276.aux_sym_6985 aux_sym_10276.hA1)) aux_sym_10276.aux_sym_9118) aux_sym_10276.aux_sym_2909
  (aux_sym_10276.aux_sym_8179 aux_sym_10276.hA1 (aux_sym_10276.aux_sym_1810 aux_sym_10276.aux_sym_9466)) (aux_sym_10276.aux_sym_6041 aux_sym_10276.hA1)

end aux_sym_9078.aux_sym_7320
