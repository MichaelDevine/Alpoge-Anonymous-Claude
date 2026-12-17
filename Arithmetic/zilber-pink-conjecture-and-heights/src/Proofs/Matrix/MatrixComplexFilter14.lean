import Mathlib
import Proofs.Matrix.MatrixComplexFilter12
import Proofs.Matrix.MatrixDetSubalgebra
import Proofs.MvPolynomial.MvpolyPolyMatrix25
import Proofs.MvPolynomial.MvpolyMatrixDetEq10
import Proofs.Matrix.MatrixDetSubmodule18
import Proofs.MvPolynomial.MvpolyPolyMatrix33
import Proofs.Convex.ConvexMvpolyMatrix2
import Proofs.MvPolynomial.MvpolyPolyLinearMapEq
import Proofs.MvPolynomial.MvpolyPolyComplex9
import Proofs.Analytic.ComplexAnalyticDerivEq2
import Proofs.Matrix.MatrixSubmoduleLinearMapMem2
import Proofs.Matrix.MatrixLinearMapComplexEq7
import Proofs.Matrix.MatrixSubmoduleLinearMap29
import Proofs.Matrix.MatrixSubmoduleComplex7
import Proofs.Polynomial.PolyMatrixSubmoduleEqZero
import Proofs.Matrix.MatrixTraceFinrank9
import Proofs.Matrix.MatrixFinrankSubmoduleEqZero
import Proofs.Matrix.MatrixSubmoduleLinearMapIff2
import Proofs.Matrix.MatrixComplexAnalytic4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq3
import Proofs.Matrix.MatrixDetComplexEq7
import Proofs.MvPolynomial.MvpolyMatrixDet91
import Proofs.Matrix.MatrixSubmoduleLinIndep6
import Proofs.Convex.ConvexMatrixDetEq
import Proofs.Matrix.MatrixDetComplexEq31
import Proofs.Matrix.MatrixFinrankSubmodule6
import Proofs.MvPolynomial.MvpolyPolyMatrix14
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero6
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero11
import Proofs.MvPolynomial.MvpolyPolyMatrix78
import Proofs.MvPolynomial.MvpolyMatrixDet127
import Proofs.MvPolynomial.MvpolyMatrixLinearMap3
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq10
import Proofs.Matrix.MatrixDetComplexEq8
import Proofs.Matrix.MatrixDetComplex23
import Proofs.Matrix.MatrixDetComplex25
import Proofs.Matrix.MatrixComplexEventuallyEq
import Proofs.Matrix.MatrixLinearMapComplexEq4
import Proofs.Matrix.MatrixDetTrace9
import Proofs.Matrix.MatrixDetTraceEqZero
import Proofs.Matrix.MatrixComplexAnalytic6
import Proofs.Matrix.MatrixComplexDerivLe15
import Proofs.Matrix.MatrixDetSubmoduleInjective
import Proofs.MvPolynomial.MvpolyMatrixDet76
import Proofs.Matrix.MatrixDetComplexLe10
import Proofs.MvPolynomial.MvpolyPolyMatrix34
import Proofs.MvPolynomial.MvpolyMatrixComplex8
import Proofs.Matrix.MatrixSubmoduleLinearMapEq5
import Proofs.MvPolynomial.MvpolyPolyMatrix63
import Proofs.MvPolynomial.MvpolyPolyMatrix40
import Proofs.MvPolynomial.MvpolyPolyMatrixEq40
import Proofs.MvPolynomial.MvpolyPolyMatrix61
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero4
import Proofs.Derivation.DerivationMvpolyPolyEq9
import Proofs.MvPolynomial.MvpolyPolyMatrixEq34
import Proofs.MvPolynomial.MvpolyPolyMatrixEq13
import Proofs.Matrix.MatrixDetComplex50
import Proofs.MvPolynomial.MvpolyPolyMatrix8
import Proofs.MvPolynomial.MvpolyPolyMatrix24
import Proofs.Matrix.MatrixDetSubmodule17
import Proofs.Matrix.MatrixSubmoduleAlgHom
import Proofs.Matrix.MatrixSubmoduleLinearMap11
import Proofs.Analytic.ComplexAnalyticNhds
import Proofs.MvPolynomial.MvpolyPolySubmodule13
import Proofs.Topology.ComplexNhdsFilter2
import Proofs.MvPolynomial.MvpolyComplexFinsetEq3
import Proofs.MvPolynomial.MvpolyMatrixIdealEq2
import Proofs.Matrix.MatrixFinrankSubmoduleIff
import Proofs.Calculus.ComplexDerivDist2
import Proofs.Matrix.MatrixLinearMapRingHom2
import Proofs.Matrix.MatrixComplexAnalytic3
import Proofs.Topology.ComplexTendstoEventuallyEqZero
import Proofs.Matrix.MatrixComplexDerivEq10
import Proofs.Matrix.MatrixDetComplexLe7
import Proofs.Matrix.MatrixComplexExpEq4
import Proofs.Matrix.MatrixLinearMapRingHomLt
import Proofs.Matrix.MatrixSubmoduleLinIndep12
import Proofs.Matrix.MatrixDetComplexEq11
import Proofs.General.DetCard
import Proofs.Matrix.MatrixComplexFilterEq
import Proofs.Matrix.MatrixSubmoduleLinearMap34
import Proofs.MvPolynomial.MvpolyPolyIdeal2
import Proofs.MvPolynomial.MvpolyPolyRingHom7
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_sym_216 : aux_sym_9078.aux_sym_5475.Core where
  u1 := aux_sym_9078.aux_sym_5475.aux_lem_19748
  aux_sym_8753 := aux_sym_9078.aux_sym_5475.aux_lem_30843
  aux_sym_7167 := aux_sym_9078.aux_sym_5475.aux_lem_6848
  aux_sym_4350 := aux_sym_9078.aux_sym_5475.aux_lem_4689
  aux_sym_4079 := aux_sym_9078.aux_sym_5475.aux_lem_12646
  aux_sym_725 := aux_sym_9078.aux_sym_5475.aux_lem_5226
  aux_sym_5151 := aux_sym_9078.aux_sym_5475.aux_lem_12515
  aux_sym_5150 := aux_sym_9078.aux_sym_5475.aux_lem_19581
  hsum := aux_sym_9078.aux_sym_5475.aux_lem_1394
  aux_sym_3496 := aux_sym_9078.aux_sym_5475.aux_lem_16220
  aux_sym_5336 := aux_sym_9078.aux_sym_5475.aux_lem_31613
  aux_sym_1224 := aux_sym_9078.aux_sym_5475.aux_lem_13903
  aux_sym_5555 := aux_sym_9078.aux_sym_5475.aux_lem_30427
  aux_sym_4229 := aux_sym_9078.aux_sym_5475.aux_lem_10218
  aux_sym_3657 := aux_sym_9078.aux_sym_5475.aux_lem_15911
  c0 := aux_sym_9078.aux_sym_5475.aux_lem_7285
  aux_sym_3677 := aux_sym_9078.aux_sym_5475.aux_lem_15424
  aux_sym_10257 := aux_sym_9078.aux_sym_5475.aux_lem_33077
  aux_sym_3004 := aux_sym_9078.aux_sym_5475.aux_lem_5071
  aux_sym_2445 := aux_sym_9078.aux_sym_5475.aux_lem_22425
  c1 := aux_sym_9078.aux_sym_5475.aux_lem_17509
  aux_sym_7365 := aux_sym_9078.aux_sym_5475.aux_lem_17883
  aux_sym_8034 := aux_sym_9078.aux_sym_5475.aux_lem_30511
  aux_sym_3181 := aux_sym_9078.aux_sym_5475.H.aux_lem_19551
  aux_sym_6006 := aux_sym_9078.aux_sym_5475.H.aux_lem_29322
  aux_sym_10084 := aux_sym_9078.aux_sym_5475.H.aux_lem_19336
  aux_sym_7749 := aux_sym_9078.aux_sym_5475.H.aux_lem_27338
  aux_sym_10616 := aux_sym_9078.aux_sym_5475.aux_lem_29597
  aux_sym_10527 := aux_sym_9078.aux_sym_5475.aux_lem_14097
  aux_sym_7023 := aux_sym_9078.aux_sym_5475.aux_lem_12266
  aux_sym_8262 := aux_sym_9078.aux_sym_5475.aux_lem_10763
  aux_sym_2707 := aux_sym_9078.aux_sym_5475.aux_lem_4775
  aux_sym_791 := aux_sym_9078.aux_sym_5475.aux_lem_28169
  aux_sym_9344 := aux_sym_9078.aux_sym_5475.aux_lem_22564
  aux_sym_5580 := aux_sym_9078.aux_sym_5475.aux_lem_14269
  aux_sym_4147 := aux_sym_9078.aux_sym_5475.aux_lem_9568
  aux_sym_9967 := aux_sym_9078.aux_sym_5475.aux_lem_1468
  a3 := aux_sym_9078.aux_sym_5475.aux_lem_3222
  aux_sym_5123 := aux_sym_9078.aux_sym_5475.aux_lem_19738
  aux_sym_9149 := aux_sym_9078.aux_sym_5475.aux_lem_22012
  aux_sym_6135 := aux_sym_9078.aux_sym_5475.aux_lem_31797
  n0 := aux_sym_9078.aux_sym_5475.R.aux_lem_28841
  n1 := aux_sym_9078.aux_sym_5475.aux_lem_28231
  aux_sym_3207 := aux_sym_9078.aux_sym_5475.aux_lem_1460
  aux_sym_2544 := aux_sym_9078.aux_sym_5475.aux_lem_32061
  aux_sym_8021 := aux_sym_9078.aux_sym_5475.aux_lem_10281
  aux_sym_10609 := aux_sym_9078.aux_sym_5475.aux_lem_14438
  aux_sym_9071 := aux_sym_9078.aux_sym_5475.aux_lem_14707
  aux_sym_9878 := aux_sym_9078.aux_sym_5475.aux_lem_12778
  aux_sym_4083 := aux_sym_9078.aux_sym_5475.aux_lem_23976
  aux_sym_10570 := aux_sym_9078.aux_sym_5475.aux_lem_9021
  aux_sym_4656 := aux_sym_9078.aux_sym_5475.aux_lem_31029
  aux_sym_9923 := aux_sym_9078.aux_sym_5475.aux_lem_2312
  aux_sym_3389 := aux_sym_9078.aux_sym_5475.aux_lem_18587
  aux_sym_498 := aux_sym_9078.aux_sym_5475.aux_lem_9571
  aux_sym_4234 := aux_sym_9078.aux_sym_5475.aux_lem_28168
  aux_sym_10191 := aux_sym_9078.aux_sym_5475.aux_lem_18601
  aux_sym_8407 := aux_sym_9078.aux_sym_5475.aux_lem_26989
  aux_sym_6691 := aux_sym_9078.aux_sym_5475.aux_lem_15076
  aux_sym_6995 := aux_sym_9078.aux_sym_5475.aux_lem_25446
  aux_sym_8371 := aux_sym_9078.aux_sym_5475.aux_lem_21373
  t1 := aux_sym_9078.aux_sym_5475.aux_lem_14441
  t2 := aux_sym_9078.aux_sym_5475.aux_lem_17005
  aux_sym_9222 := aux_sym_9078.aux_sym_5475.aux_lem_30714
theorem aux_decl_200 : aux_sym_9078.aux_sym_5475.AuxNs400 where
  aux_sym_581 := aux_sym_9078.aux_sym_5475.aux_lem_7513
  aux_sym_5755 := aux_sym_9078.aux_sym_5475.aux_lem_4323
  aux_sym_5948 := aux_sym_9078.aux_sym_5475.aux_lem_628
  aux_sym_4388 := aux_sym_9078.aux_sym_5475.aux_lem_23101
  aux_sym_520 := aux_sym_9078.aux_sym_5475.aux_lem_5821
  aux_sym_1753 := aux_sym_9078.aux_sym_5475.aux_lem_12748
  aux_sym_5306 := aux_sym_9078.aux_sym_5475.aux_lem_25966
  aux_sym_9997 := aux_sym_9078.aux_sym_5475.aux_lem_22762
  aux_sym_3045 := aux_sym_9078.aux_sym_5475.aux_lem_22526
  aux_sym_4520 := aux_sym_9078.aux_sym_5475.aux_lem_5161
  aux_sym_7474 := aux_sym_9078.aux_sym_5475.aux_lem_26644
  aux_sym_9946 := aux_sym_9078.aux_sym_5475.aux_lem_3260
  aux_sym_1112 := aux_sym_9078.aux_sym_5475.aux_lem_7276
  full := aux_sym_9078.aux_sym_5475.aux_lem_11432
  aux_sym_3404 := aux_sym_9078.aux_sym_5475.aux_lem_8750
  f1 := aux_sym_9078.aux_sym_5475.aux_lem_5105
  f2 := aux_sym_9078.aux_sym_5475.R.aux_lem_18222
  aux_sym_2616 := aux_sym_9078.aux_sym_5475.aux_lem_32883
  aux_sym_3991 := aux_sym_9078.aux_sym_5475.aux_lem_4796
  aux_sym_2362 := aux_sym_9078.aux_sym_5475.aux_lem_17359

theorem aux_sym_7002 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_2832.complexDef_390 := fun G l k b => (aux_decl_347 aux_sym_216 aux_decl_200 G l k b).1.aux_sym_10447
theorem aux_sym_9485 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_2832.complexDef_390 → aux_sym_2832.complexDistDef_20 := fun G l k b _ => (aux_decl_347 aux_sym_216 aux_decl_200 G l k b).1.aux_sym_3832
theorem aux_sym_2773 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_2832.complexDef_390 → aux_sym_2832.complexDistDef_20 → aux_sym_2832.complexSumDef_7 := fun G l k b _ _ => (aux_decl_347 aux_sym_216 aux_decl_200 G l k b).1.aux_sym_5454
theorem aux_sym_1640 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_2832.complexDef_390 → aux_sym_2832.complexDistDef_20 → aux_sym_2832.complexSumDef_7 → aux_sym_2832.auxDef_2462 :=
  fun G l k b _ _ _ => (aux_decl_347 aux_sym_216 aux_decl_200 G l k b).1.aux_sym_1078
theorem aux_lem_23904 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → mvpolyComplexDef_3 := fun G l k b => (aux_decl_347 aux_sym_216 aux_decl_200 G l k b).2.1
theorem aux_lem_29116 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → auxDef_2834 := fun G l k b => (aux_decl_347 aux_sym_216 aux_decl_200 G l k b).2.2.1
theorem aux_lem_1541 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 ∧ mvpolyComplexDef_3 ∧ auxDef_2834 ∧ auxDef_13858 := aux_decl_347 aux_sym_216 aux_decl_200

end aux_sym_2832.aux_sym_5475
