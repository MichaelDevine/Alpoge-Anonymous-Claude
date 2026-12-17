import Mathlib
import Proofs.Matrix.MatrixComplexFilter13
import Proofs.MvPolynomial.MvpolyMatrixSubgroup14
import Proofs.Matrix.MatrixSubmonoidComplex3
import Proofs.Matrix.MatrixTraceComplex4
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq17
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq36
import Proofs.Matrix.MatrixDetSubmodule72
import Proofs.Matrix.MatrixSubmoduleLinearMapEq57
import Proofs.Matrix.MatrixSubmoduleLinearMap76
import Proofs.Matrix.MatrixTraceSubmoduleEq21
import Proofs.MvPolynomial.MvpolyMatrixTraceEq4
import Proofs.Matrix.MatrixSubmoduleLinearMap92
import Proofs.Matrix.MatrixTraceSubmoduleEq18
import Proofs.Matrix.MatrixTraceSubmoduleMem7
import Proofs.Matrix.MatrixDetTrace32
import Proofs.Matrix.MatrixTraceComplex7
import Proofs.Matrix.MatrixSubmoduleLinearMapEq54
import Proofs.Matrix.MatrixDetSubmodule70
import Proofs.MvPolynomial.MvpolyMatrixDetEq81
import Proofs.MvPolynomial.MvpolyMatrixLinearMap15
import Proofs.Matrix.MatrixSubmoduleLinearMapIff11
import Proofs.Convex.ConvexMvpolyPoly8
import Proofs.MvPolynomial.MvpolyMatrixSubmodule69
import Proofs.Matrix.MatrixSubalgebraComplex3
import Proofs.Matrix.MatrixDetLinearMapNeZero4
import Proofs.Matrix.MatrixDetComplexLe16
import Proofs.Matrix.MatrixDetSubmoduleEq47
import Proofs.Matrix.MatrixDetComplex86
import Proofs.Matrix.MatrixDetSubmodule65
import Proofs.Matrix.MatrixDetFinrank14
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq54
import Proofs.Matrix.MatrixComplexEventually8
import Proofs.MvPolynomial.MvpolyPolyMatrix248
import Proofs.MvPolynomial.MvpolyPolyMatrixMem6
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_sym_6674  : AuxNs5479 where
  aux_sym_4320 := aux_sym_2832.aux_sym_5475.P.aux_lem_11821
  aux_sym_802 := aux_sym_2832.aux_sym_5475.P.aux_sym_7886
  aux_sym_796 := aux_sym_2832.aux_sym_5475.P.aux_sym_138
  aux_sym_6172 := aux_sym_2832.aux_sym_5475.P.aux_lem_24012
  aux_sym_4534 := aux_sym_2832.aux_sym_5475.aux_lem_1130
  aux_sym_2942 := aux_sym_2832.aux_sym_5475.aux_lem_18670
  aux_sym_2352 := aux_sym_2832.aux_sym_5475.aux_lem_21195
  aux_sym_8532 := aux_sym_2832.aux_sym_5475.aux_sym_2937.aux_lem_25183
  hHT := aux_sym_2832.aux_sym_5475.aux_lem_24921
  aux_sym_1885 := aux_sym_2832.aux_sym_5475.aux_lem_11767
  aux_sym_8274 := aux_sym_2832.aux_sym_5475.aux_lem_15171
  aux_sym_10652 := aux_sym_2832.aux_sym_5475.aux_lem_26655
  aux_sym_8201 := aux_sym_2832.aux_sym_5475.aux_lem_3847
  aux_sym_9441 := aux_sym_2832.aux_sym_5475.aux_lem_667
  aux_sym_10134 := aux_sym_2832.aux_sym_5475.aux_lem_15275
  aux_sym_8237 := aux_sym_2832.aux_sym_5475.aux_sym_8961.co
  aux_sym_3451 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_27943
  aux_sym_9619 := aux_sym_2832.aux_sym_5475.aux_lem_11766
  aux_sym_6679 := aux_sym_2832.aux_sym_5475.aux_lem_14028
  aux_sym_3257 := aux_sym_2832.aux_sym_5475.aux_lem_24943
  aux_sym_950 := aux_sym_2832.aux_sym_5475.aux_lem_21593
  aux_sym_8156 := aux_sym_2832.aux_sym_5475.aux_lem_14795
  aux_sym_5546 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_sym_10413
  hD0 := aux_sym_2832.aux_sym_5475.aux_lem_22270
  aux_sym_1991 := aux_sym_2832.aux_sym_5475.aux_lem_30408
  aux_sym_6200 := aux_sym_2832.aux_sym_5475.aux_lem_9763
  aux_sym_1117 := aux_sym_2832.aux_sym_5475.aux_lem_835
  aux_sym_8933 := aux_sym_2832.aux_sym_5475.aux_lem_13059
  aux_sym_4620 := aux_sym_2832.aux_sym_5475.aux_lem_17991
  aux_sym_9051 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_12162
  aux_sym_1695 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_21410
  aux_sym_5839 := aux_sym_2832.aux_sym_5475.aux_sym_3340.aux_lem_13254
  aux_sym_9736 := aux_sym_2832.aux_sym_5475.aux_sym_3340.aux_lem_31984
  aux_sym_1221 := aux_sym_2832.aux_sym_5475.aux_sym_3340.aux_lem_28444
  aux_sym_790 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_11949
  aux_sym_5517 := aux_sym_2832.aux_sym_5475.aux_sym_3340.aux_lem_17586
  aux_sym_6567 := aux_sym_2832.aux_sym_5475.aux_sym_3340.aux_lem_22103
  aux_sym_3397 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_11789
  aux_sym_9342 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_33375
  aux_sym_2546 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_15359
  aux_sym_4190 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_8499
  aux_sym_4192 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_8953
  aux_sym_7697 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_30757
  aux_sym_4587 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_5198
  aux_sym_3565 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_29753
  aux_sym_2663 := aux_sym_2832.aux_sym_5475.P.aux_sym_196
  aux_sym_1198 := aux_sym_2832.aux_sym_5475.P.aux_sym_7554
  aux_sym_2683 := aux_sym_2832.aux_sym_5475.aux_lem_31745
  aux_sym_8470 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_23477
  aux_sym_8203 := aux_sym_2832.aux_sym_5475.aux_lem_9623
  aux_sym_1007 := aux_sym_2832.aux_sym_5475.aux_sym_3340.aux_lem_22217
  aux_sym_4455 := aux_sym_2832.aux_sym_5475.aux_sym_3340.aux_lem_25290
  aux_sym_8486 := aux_sym_2832.aux_sym_5475.P.aux_sym_5595
  aux_sym_609 := aux_sym_2832.aux_sym_5475.aux_lem_30231
  aux_sym_8273 := aux_sym_2832.aux_sym_5475.aux_lem_15617
  aux_sym_6324 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_25143
  aux_sym_6820 := aux_sym_2832.aux_sym_5475.P.aux_sym_4867
  aux_sym_5724 := aux_sym_2832.aux_sym_5475.Q.aux_sym_1335
  aux_sym_10100 := aux_sym_2832.aux_sym_5475.P.aux_sym_3622
  aux_sym_8222 := aux_sym_2832.aux_sym_5475.P.aux_sym_1794
  aux_sym_1953 := aux_sym_2832.aux_sym_5475.aux_lem_5439
  aux_sym_5983 := aux_sym_2832.aux_sym_5475.Q.aux_sym_7987
  aux_sym_1206 := aux_sym_2832.aux_sym_5475.Q.aux_sym_2375
  aux_sym_8213 := aux_sym_2832.aux_sym_5475.aux_lem_5281
  aux_sym_10899 := aux_sym_2832.aux_sym_5475.aux_lem_11861
  aux_sym_1655 := aux_sym_2832.aux_sym_5475.aux_lem_26707
  aux_sym_7153 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_24422
  aux_sym_7253 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_13970
  aux_sym_7286 := aux_sym_2832.aux_sym_5475.Q.aux_sym_3463
  aux_sym_9649 := aux_sym_2832.aux_sym_5475.Q.aux_sym_5769
  aux_sym_8514 := aux_sym_2832.aux_sym_5475.aux_lem_8398
  aux_sym_7390 := aux_sym_2832.aux_sym_5475.aux_sym_8961.aux_lem_10425

theorem aux_decl_347 (c : aux_sym_9078.aux_sym_5475.Core) (m : aux_sym_9078.aux_sym_5475.AuxNs400) (G : AuxStruct184) (fl : aux_sym_3875) (aux_sym_3939 : aux_sym_6675) (fb : aux_sym_10213) : aux_sym_4146 ∧ mvpolyComplexDef_3 ∧ auxDef_2834 ∧ auxDef_13858 :=
  aux_lem_16725 aux_sym_6674 c m G fl aux_sym_3939 fb

end aux_sym_2832.aux_sym_5475
