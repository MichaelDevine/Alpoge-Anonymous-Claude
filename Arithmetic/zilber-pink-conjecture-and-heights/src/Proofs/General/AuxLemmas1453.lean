import Proofs.Padic.PadicMatrixIdeal2
import Proofs.Matrix.MatrixFinrankSubmodule42
import Proofs.Matrix.MatrixSubmoduleSubmonoid2
import Proofs.Polynomial.PolyMatrixDetEqZero5
import Proofs.Padic.PadicMatrixSubgroup3
import Proofs.Matrix.MatrixSubmoduleSubgroup11
import Proofs.Padic.PadicMatrixLinearMap
import Proofs.Matrix.MatrixFinrankSubmodule18
import Proofs.Matrix.MatrixSubmoduleSubgroup7
import Proofs.Matrix.MatrixSubgroupSubmonoid2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadic3
import Proofs.Matrix.MatrixSubmodule9
import Proofs.Matrix.MatrixSubmoduleLinearMap61
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank30
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank28
import Proofs.Matrix.MatrixDetFinrank15
import Proofs.IntermediateField.IntermediateFieldMatrixDetLe6
import Proofs.Matrix.MatrixSubgroupComplex15
import Proofs.Padic.PadicMatrixSubgroup6
import Proofs.Padic.PadicMatrixSubgroup4
import Proofs.Matrix.MatrixTraceComplexEq3
import Proofs.NumberField.NumberFieldMatrixSubmodule8
import Proofs.Polynomial.PolyMatrixFinset19
import Proofs.Matrix.MatrixSubgroupExp
import Proofs.Matrix.MatrixSubmoduleSubmonoid3
import Proofs.Matrix.MatrixFinrankSubmodule23
import Proofs.Matrix.MatrixPrime
import Proofs.Matrix.MatrixSubmoduleFinset7
import Proofs.Matrix.MatrixSubmoduleLinearMap98
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly107
import Proofs.IntermediateField.IntermediateFieldPolyMatrix35
import Proofs.NumberField.NumberFieldPlaceMatrix62
import Proofs.NumberField.NumberFieldMatrixPrime4
import Proofs.Padic.PadicMatrixSubgroup
import Proofs.NumberField.NumberFieldMatrixLog13
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq55
import Proofs.Matrix.MatrixDetFinrank27
import Proofs.Polynomial.PolyMatrixRingHom13
import Proofs.Padic.PadicMatrixSubmodule10
import Proofs.Matrix.MatrixDetSubmodule44
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix32
import Proofs.NumberField.NumberFieldMatrixTrace10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix38
import Proofs.NumberField.NumberFieldPadicMatrix6
import Proofs.Matrix.MatrixSubmoduleFinset3
import Proofs.Matrix.MatrixSubmoduleSubgroup10
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly105
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadic4
import Proofs.Padic.PadicPolyMatrix3
import Proofs.NumberField.NumberFieldMatrixDet65

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_6929
open aux_sym_1633 AuxNs1318

theorem aux_sym_2882 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] [aux_sym_4729.X.aux_sym_1382] (ty : aux_sym_2639.finrankSubmoduleLinearMapDef_2) (el : aux_sym_2639.T.auxDef_3471) (aux_sym_1303 : T.complexFinsetCardDef_5) (aux_sym_1539 : E.auxDef_6171) (aux_sym_5655 : F.AuxNs5713) (aut : aux_sym_9078.F.auxDef_11238)
    (S : aux_sym_10109) : AuxNs2578.auxDef_13576 S :=
  have aux_sym_8744 := aux_lem_20068
  have ex := aux_lem_6486
  have un := aux_lem_29126 aux_sym_8744 ex
  have fa := aux_lem_32232 aux_sym_8744 ex un
  have fb := aux_lem_21569 aux_sym_8744 ex un fa
  have de := aux_lem_32954 fb un ex aux_sym_8744
  have ap := aux_sym_7138 aux_sym_1539 aux_lem_1069
  have sp := aux_lem_22411 aux_sym_8744
  AuxNs2578.aux_lem_29052 S (AuxNs6458.aux_lem_33383 aux_lem_7131 (AuxNs2157.aux_lem_13891 ty el aux_sym_1194) (AuxNs5395.aux_decl_952 aux_lem_14673 aux_sym_5655) aux_lem_15067 aux_lem_16048 aux_sym_1194)
    (aux_lem_32749 (AuxNs188.aux_lem_28621 (AuxNs188.aux_lem_10130 aux_lem_14673 aux_lem_25135 fa un ex) (AuxNs188.aux_lem_16530 aux_lem_14673) un aux_lem_19273 aux_lem_25135 ex aux_lem_14673) aux_sym_1194 aux_lem_19273)
    (AuxNs5426.aux_lem_22005 (aux_sym_4990.aux_lem_19130 aut aux_sym_4990.aux_lem_25542) (aux_sym_4990.aux_lem_17016 aux_lem_1774) (AuxNs6250.aux_lem_4754 aux_lem_12795 aux_lem_1774 aux_sym_2094 aux_sym_1194) (AuxNs1546.aux_lem_30209 de ex aux_sym_8744)
      (aux_lem_32977 de (aux_lem_12813 ex) (aux_lem_17771 aux_sym_8744 fb un ex) (AuxNs1546.aux_lem_23260 ex aux_sym_8744 aux_lem_32469) aux_lem_26206 aux_lem_32469 ex aux_sym_8744) aux_lem_8173 (aux_lem_12813 ex) ap aux_sym_2094)
    (aux_sym_7617 ap) (aux_lem_25257 aux_sym_1303 ap) AuxNs1318.set AuxNs199.aux_lem_13671 (AuxNs5756.aux_lem_11588 AuxNs6770.aux_decl_25 (aux_sym_4990.aux_lem_26552 aux_sym_8744 aux_lem_1774) aux_lem_32469 aux_lem_1774 aux_sym_2094 aux_lem_9467)
    (AuxNs5903.aux_lem_12062 (aux_sym_8460.aux_lem_29817 aux_sym_1194 (aux_sym_8460.aux_lem_4790 aux_sym_1194 sp aux_sym_8744) aux_lem_1330 aux_sym_2638 aux_lem_14673) (aux_sym_5898.aux_lem_714 aux_lem_25480 aux_lem_14673) (aux_sym_5898.aux_decl_792 sp aux_sym_2638 aux_sym_1194 aux_lem_14673) aux_sym_7326.aux_lem_28617 aux_sym_2094
      aux_lem_1774 (aux_sym_7617 ap)) aux_lem_9467
end aux_sym_6671.aux_sym_6929
