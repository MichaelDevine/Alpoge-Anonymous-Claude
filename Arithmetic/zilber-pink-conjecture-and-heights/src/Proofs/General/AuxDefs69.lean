import Proofs.General.AuxDefs67
import Proofs.MvPolynomial.MvpolyMatrixDet205
import Proofs.Matrix.MatrixComplexFilterLe4
import Proofs.Matrix.MatrixDetSubmoduleEq28
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists5
import Proofs.MvPolynomial.MvpolyMatrixDetEq71
import Proofs.General.AuxLemmas1494
import Proofs.Matrix.MatrixTraceSubmoduleMem6
import Proofs.MvPolynomial.MvpolyPolyMatrixLe30
import Proofs.NumberField.NumberFieldMatrixDet59
import Proofs.Matrix.MatrixSubmoduleNormLe
import Proofs.Polynomial.PolyMatrixDet77
import Proofs.Submodule.DetFinrankSubmoduleLe
import Proofs.Matrix.MatrixSubmoduleLinIndepEq8
import Proofs.Matrix.MatrixDetTrace38
import Proofs.Convex.ConvexMeasurableMeasure4
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero7
import Proofs.Convex.ConvexMeasureIntegralMem
import Proofs.Polynomial.PolyMatrixDetEqZero4
import Proofs.Matrix.MatrixDetSubmodule36
import Proofs.Polynomial.PolyMatrixFinrankEqZero
import Proofs.Matrix.MatrixTraceSubmodule13
import Proofs.Polynomial.PolyMatrixComplex4
import Proofs.Polynomial.PolyMatrixTrace6
import Proofs.NumberField.NumberFieldPolyMatrix40
import Proofs.Matrix.MatrixDetSubmoduleEq51
import Proofs.MvPolynomial.MvpolyMatrixDet253
import Proofs.MvPolynomial.MvpolyMatrixRingHom41
import Proofs.Matrix.MatrixMod43
import Proofs.MvPolynomial.MvpolyPolyMatrixLt4
import Proofs.Matrix.MatrixFinrankSubmodule28
import Proofs.Matrix.MatrixRingHomComplex18
import Proofs.NumberField.NumberFieldMatrixDet62
import Proofs.Matrix.MatrixSubgroupComplex17
import Proofs.Matrix.MatrixFinrankSubmodule35
import Proofs.Matrix.MatrixDetComplexLe14
import Proofs.Matrix.MatrixSubmoduleSubgroup9
import Proofs.MvPolynomial.MvpolyPolyMatrix206
import Proofs.MvPolynomial.MvpolyMatrixLinIndepLe3
import Proofs.MvPolynomial.MvpolyMatrixSubgroup11
import Proofs.MvPolynomial.MvpolyMatrixComplex88
import Proofs.Matrix.MatrixSubmoduleLinearMap121
import Proofs.Matrix.MatrixComplex21
import Proofs.NumberField.NumberFieldMatrixDet58
import Proofs.Matrix.MatrixSubmoduleNormEq
import Proofs.Matrix.MatrixComplex20
import Proofs.Matrix.MatrixDetLinearMap26
import Proofs.MvPolynomial.MvpolyPolyMatrix220
import Proofs.Matrix.MatrixDetComplex71
import Proofs.Matrix.MatrixSubmoduleLinIndep15
import Proofs.Matrix.MatrixComplexDist6
import Proofs.Matrix.MatrixDetSubmodule63
import Proofs.Measure.MeasureMatrixComplex14
import Proofs.Matrix.MatrixComplex28
import Proofs.Matrix.MatrixComplexFilter6
import Proofs.Matrix.MatrixSubmoduleLinIndep18
import Proofs.Matrix.MatrixMod42
import Proofs.Measure.MeasureMatrixComplex16
import Proofs.Matrix.MatrixDetSubmodule39
import Proofs.Matrix.MatrixAlgHomSubalgebra2
import Proofs.Matrix.MatrixTraceSubmodule29
import Proofs.Matrix.MatrixMod33
import Proofs.NumberField.NumberFieldPolyMatrix39
import Proofs.Matrix.MatrixFinset11
import Proofs.Matrix.MatrixDetComplex81
import Proofs.Matrix.MatrixDetComplex76
import Proofs.Matrix.MatrixFinrankSubmodule19
import Proofs.Matrix.MatrixRingHomSubgroup4
import Proofs.Matrix.MatrixDetSubgroup8
import Proofs.MvPolynomial.MvpolyMatrixRingHom45
import Proofs.Matrix.MatrixMod38
import Proofs.Matrix.MatrixSubmoduleExpEqZero2
import Proofs.Matrix.MatrixFinrankSubmodule40
import Proofs.Matrix.MatrixComplexDeriv26
import Proofs.Matrix.MatrixLe2
import Proofs.Matrix.MatrixTraceFinrankLe
import Proofs.Polynomial.PolyMatrixFinset20
import Proofs.General.AuxLemmas1522
import Proofs.IntermediateField.IntermediateFieldMatrixDetLe7
import Proofs.Polynomial.PolyMatrixComplex9
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank14
import Proofs.Polynomial.PolyMatrixDet60
import Proofs.Matrix.MatrixComplexLog
import Proofs.Measure.MeasureMatrixFilter25
import Proofs.Matrix.MatrixExpFinsetLe2
import Proofs.Matrix.MatrixSubgroupComplex12
import Proofs.Matrix.MatrixSubmoduleLinearMapMem6
import Proofs.Finset.FinsetMod42
import Proofs.Measure.MeasurableMeasureMatrixLe3
import Proofs.Polynomial.PolyMatrixRingHom14
import Proofs.Measure.MeasurableMeasureIntegrableLe85
import Proofs.Matrix.MatrixLinearMapComplexLe9
import Proofs.Matrix.MatrixSubmoduleComplexLe3
import Proofs.Matrix.MatrixFinrankSubmodule51
import Proofs.Matrix.MatrixSubmodule8

set_option autoImplicit false
set_option linter.all false
namespace aux_sym_4729.AuxNs3982
structure aux_sym_4940 : Prop where
  aux_sym_3248 : aux_sym_9078.aux_sym_10
  aux_sym_1724 : aux_sym_9078.aux_sym_5345
  aux_sym_3311 : aux_sym_9078.mvpolyIdealComplexDef_48
  aux_sym_7437 : aux_sym_9078.AuxNs459
  aux_sym_3323 : aux_sym_9078.auxDef_12687
  aux_sym_7775 : aux_sym_9078.N.aux_sym_7775
  aux_sym_3618 : aux_sym_4729.AuxNs4685.aux_sym_3618
  aux_sym_7693 : aux_sym_9078.N.aux_sym_7693
  aux_sym_1495 : aux_sym_6671.aux_sym_10665.auxDef_9742
  aux_sym_10550 : aux_sym_6671.aux_sym_10665.auxDef_6114
  aux_sym_9523 : aux_sym_6671.aux_sym_10665.auxDef_10560
  aux_sym_8953 : aux_sym_6671.aux_sym_10665.AuxNs317.auxDef_7998
  aux_sym_3598 : aux_sym_6671.aux_sym_10665.subalgebraComplexDef_3
  aux_sym_5129 : aux_sym_6671.aux_sym_10665.complexEventuallyNhdsDef_4
  aux_sym_3802 : aux_sym_6671.aux_sym_10665.aux_sym_4547
  aux_sym_7219 : aux_sym_6671.aux_sym_298.auxDef_11976
  aux_sym_2915 : aux_sym_6671.aux_sym_298.auxDef_229
  aux_sym_6429 : aux_sym_6671.auxDef_369
  aux_sym_2910 : aux_sym_6671.E.auxDef_6
  aux_sym_10429 : aux_sym_6671.E.auxDef_6171
  aux_sym_7819 : aux_sym_6671.F.auxDef_3095
  aux_sym_9658 : aux_sym_6671.F.aux_sym_3740
  aux_sym_8113 : aux_sym_6671.F.aux_sym_3085
  aux_sym_7908 : aux_sym_6671.aux_sym_2902.auxDef_11408
  aux_sym_1082 : aux_sym_6671.aux_sym_2902.auxDef_628
  aux_sym_9874 : aux_sym_6671.aux_sym_5566.aux_sym_9564
  aux_sym_1119 : aux_sym_6671.aux_sym_7103.auxDef_3028
  aux_sym_6246 : aux_sym_6671.H.auxDef_8329
  aux_sym_6507 : aux_sym_6671.Lie.AuxNs2224
  aux_sym_9953 : aux_sym_6671.Lie.auxDef_12162
  aux_sym_8387 : aux_sym_6671.Lie.aux_sym_8163
  aux_sym_6590 : aux_sym_6671.N.auxDef_11238
  aux_sym_10107 : aux_sym_6671.N.aux_sym_8136
  aux_sym_9414 : aux_sym_6671.aux_sym_3199.auxDef_375
  aux_sym_5793 : aux_sym_6671.auxDef_12687
  aux_sym_7641 : aux_sym_6671.auxDef_2420
  aux_sym_3827 : aux_sym_6671.AuxStruct23.complexDerivDistDef_18
  aux_sym_10692 : aux_sym_6671.AuxStruct23.auxDef_7877
  aux_sym_10932 : aux_sym_6671.AuxStruct23.AuxNs2474
  aux_sym_9786 : aux_sym_6671.AuxStruct23.auxDef_13554
  aux_sym_1145 : aux_sym_6671.Z.mvpolyPolyIdealDef_3
  aux_sym_3041 : aux_sym_6671.Z.auxDef_11178
theorem aux_decl_347 (aux_sym_3248 : aux_sym_9078.aux_sym_10) (aux_sym_1724 : aux_sym_9078.aux_sym_5345) (aux_sym_3311 : aux_sym_9078.mvpolyIdealComplexDef_48) (aux_sym_7437 : aux_sym_9078.AuxNs459) (aux_sym_3323 : aux_sym_9078.auxDef_12687) (aux_sym_7775 : aux_sym_9078.N.aux_sym_7775) (aux_sym_3618 : aux_sym_4729.AuxNs4685.aux_sym_3618) (aux_sym_7693 : aux_sym_9078.N.aux_sym_7693) (aux_sym_1495 : aux_sym_6671.aux_sym_10665.auxDef_9742) (aux_sym_10550 : aux_sym_6671.aux_sym_10665.auxDef_6114) (aux_sym_9523 : aux_sym_6671.aux_sym_10665.auxDef_10560) (aux_sym_8953 : aux_sym_6671.aux_sym_10665.AuxNs317.auxDef_7998) (aux_sym_3598 : aux_sym_6671.aux_sym_10665.subalgebraComplexDef_3) (aux_sym_5129 : aux_sym_6671.aux_sym_10665.complexEventuallyNhdsDef_4) (aux_sym_3802 : aux_sym_6671.aux_sym_10665.aux_sym_4547) (aux_sym_7219 : aux_sym_6671.aux_sym_298.auxDef_11976) (aux_sym_2915 : aux_sym_6671.aux_sym_298.auxDef_229) (aux_sym_6429 : aux_sym_6671.auxDef_369) (aux_sym_2910 : aux_sym_6671.E.auxDef_6) (aux_sym_10429 : aux_sym_6671.E.auxDef_6171) (aux_sym_7819 : aux_sym_6671.F.auxDef_3095) (aux_sym_9658 : aux_sym_6671.F.aux_sym_3740) (aux_sym_8113 : aux_sym_6671.F.aux_sym_3085) (aux_sym_7908 : aux_sym_6671.aux_sym_2902.auxDef_11408) (aux_sym_1082 : aux_sym_6671.aux_sym_2902.auxDef_628) (aux_sym_9874 : aux_sym_6671.aux_sym_5566.aux_sym_9564) (aux_sym_1119 : aux_sym_6671.aux_sym_7103.auxDef_3028) (aux_sym_6246 : aux_sym_6671.H.auxDef_8329) (aux_sym_6507 : aux_sym_6671.Lie.AuxNs2224) (aux_sym_9953 : aux_sym_6671.Lie.auxDef_12162) (aux_sym_8387 : aux_sym_6671.Lie.aux_sym_8163) (aux_sym_6590 : aux_sym_6671.N.auxDef_11238) (aux_sym_10107 : aux_sym_6671.N.aux_sym_8136) (aux_sym_9414 : aux_sym_6671.aux_sym_3199.auxDef_375) (aux_sym_5793 : aux_sym_6671.auxDef_12687) (aux_sym_7641 : aux_sym_6671.auxDef_2420) (aux_sym_3827 : aux_sym_6671.AuxStruct23.complexDerivDistDef_18) (aux_sym_10692 : aux_sym_6671.AuxStruct23.auxDef_7877) (aux_sym_10932 : aux_sym_6671.AuxStruct23.AuxNs2474) (aux_sym_9786 : aux_sym_6671.AuxStruct23.auxDef_13554) (aux_sym_1145 : aux_sym_6671.Z.mvpolyPolyIdealDef_3) (aux_sym_3041 : aux_sym_6671.Z.auxDef_11178) : aux_sym_4940 :=
  ⟨aux_sym_3248, aux_sym_1724, aux_sym_3311, aux_sym_7437, aux_sym_3323, aux_sym_7775, aux_sym_3618, aux_sym_7693, aux_sym_1495, aux_sym_10550, aux_sym_9523, aux_sym_8953, aux_sym_3598, aux_sym_5129, aux_sym_3802, aux_sym_7219, aux_sym_2915, aux_sym_6429, aux_sym_2910, aux_sym_10429, aux_sym_7819, aux_sym_9658, aux_sym_8113, aux_sym_7908, aux_sym_1082, aux_sym_9874, aux_sym_1119, aux_sym_6246, aux_sym_6507, aux_sym_9953, aux_sym_8387, aux_sym_6590, aux_sym_10107, aux_sym_9414, aux_sym_5793, aux_sym_7641, aux_sym_3827, aux_sym_10692, aux_sym_10932, aux_sym_9786, aux_sym_1145, aux_sym_3041⟩
variable [aux_sym_4729.aux_sym_10314.Sc] (o : aux_sym_4940)
include o
theorem aux_lem_3389 : aux_sym_6671.aux_sym_10278.auxDef_144 :=
  aux_sym_6671.aux_sym_10278.A.aux_decl_187
theorem aux_lem_17449 : aux_sym_6671.aux_sym_6529.auxDef_4023 :=
  (aux_sym_6671.AuxNs406.aux_sym_9570 (aux_lem_3389 o)).1
theorem aux_lem_25194 : aux_sym_6671.aux_sym_10278.aux_sym_8323 :=
  aux_sym_6671.aux_sym_10278.A.aux_lem_12616 (o.aux_sym_9523) (o.aux_sym_7219)
theorem aux_lem_30407 : aux_sym_6671.aux_sym_10278.AuxNs3008 :=
  aux_sym_6671.aux_sym_9159.aux_lem_19121 (aux_lem_25194 o)
theorem aux_lem_22958 : aux_sym_6671.aux_sym_10278.AuxNs600 :=
  aux_sym_6671.aux_sym_10278.aux_lem_7404
theorem aux_lem_5822 : aux_sym_6671.aux_sym_10278.auxDef_11708 :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_7537 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (o.aux_sym_7437)
theorem aux_lem_11884 : aux_sym_6671.aux_sym_10278.AuxNs5349 :=
  aux_sym_6671.aux_sym_10278.aux_lem_13723
theorem aux_lem_19067 : aux_sym_6671.aux_sym_10278.AuxNs3390 :=
  aux_lem_5822 o (aux_lem_30407 o) (aux_lem_11884 o)
theorem aux_lem_27799 : aux_sym_6671.aux_sym_10278.AuxNs4740 :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_774
theorem aux_lem_21830 : aux_sym_6671.aux_sym_10278.submoduleLogISupDef :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_12391
theorem aux_lem_22744 : aux_sym_6671.aux_sym_10278.auxDef_13533 :=
  aux_sym_6671.aux_sym_10278.H.aux_sym_2263 (aux_lem_21830 o)
theorem aux_lem_8917 : aux_sym_6671.aux_sym_10278.finsetCardDef_38 :=
  aux_sym_6671.aux_sym_10278.aux_lem_3273
theorem aux_lem_13912 : aux_sym_6671.aux_sym_10278.AuxNs858 :=
  aux_sym_6671.aux_sym_10665.G.I.aux_lem_22581 (o.aux_sym_6429) (o.aux_sym_9658) (o.aux_sym_7219) (aux_lem_17449 o) (aux_lem_30407 o) (aux_lem_22958 o) (aux_lem_19067 o) (aux_lem_27799 o) (aux_lem_22744 o) (aux_lem_8917 o)
theorem aux_lem_15504 : aux_sym_6671.aux_sym_6529.matrixComplexNormDef_4 :=
  aux_sym_6671.aux_sym_6529.AuxNs5161.aux_sym_10909 (o.aux_sym_6429) (o.aux_sym_10692) (o.aux_sym_10932) (o.aux_sym_3827) (o.aux_sym_1145) (o.aux_sym_9658) (o.aux_sym_9786)
theorem aux_lem_6370 : aux_sym_6671.aux_sym_10278.J.auxDef_11178 :=
  aux_sym_6671.aux_sym_10278.J.aux_sym_376 (o.aux_sym_3041)
theorem aux_lem_32802 : aux_sym_6671.aux_sym_10278.convexComplexSumDef :=
  aux_sym_6671.aux_sym_10278.aux_lem_25826
theorem aux_lem_27217 : aux_sym_6671.aux_sym_10278.auxDef_10430 :=
  aux_sym_6671.aux_sym_10278.AuxNs6655.aux_lem_4753
theorem aux_lem_5156 : aux_sym_6671.aux_sym_10278.convexComplexAnalyticDef :=
  aux_lem_27217 o (aux_lem_32802 o)
theorem aux_lem_25082 : aux_sym_6671.aux_sym_10278.AuxNs3090 :=
  aux_sym_6671.aux_sym_10278.AuxNs2662.aux_lem_8002 (o.aux_sym_9523) (o.aux_sym_7219)
theorem aux_lem_8801 : aux_sym_6671.aux_sym_10278.AuxNs1509 :=
  aux_sym_6671.aux_sym_10278.J.aux_lem_31307 (o.aux_sym_10107) (o.aux_sym_6590) (o.aux_sym_8387) (o.aux_sym_6507) (o.aux_sym_9953) (o.aux_sym_8113) (o.aux_sym_9523) (o.aux_sym_7219) (o.aux_sym_2915) (o.aux_sym_3802) (o.aux_sym_8953) (aux_lem_6370 o) (o.aux_sym_1082) (aux_lem_32802 o) (o.aux_sym_6429) (aux_lem_5156 o) (aux_lem_25082 o)
theorem aux_lem_23571 : aux_sym_6671.aux_sym_10278.auxDef_8152 :=
  aux_sym_6671.aux_sym_10278.aux_sym_7733.aux_sym_10814 (o.aux_sym_9523) (o.aux_sym_7219) (o.aux_sym_6246)
theorem aux_lem_18346 : aux_sym_6671.aux_sym_10278.aux_sym_10769 :=
  aux_sym_6671.aux_sym_10278.A.aux_sym_79 (o.aux_sym_9523) (o.aux_sym_7219)
theorem aux_lem_11623 : aux_sym_6671.aux_sym_10278.AuxNs2769 :=
  aux_sym_6671.aux_sym_10278.aux_lem_27533 (o.aux_sym_3323) (o.aux_sym_7437)
theorem aux_lem_28967 : aux_sym_6671.aux_sym_10278.auxDef_879 :=
  aux_sym_6671.aux_sym_10278.aux_lem_32215
theorem aux_lem_22418 : aux_sym_4729.W.AuxNs525.submoduleDef_23 :=
  aux_sym_4729.W.AuxNs525.aux_sym_3714 (aux_sym_4729.AuxNs915.AuxNs6554.aux_sym_115 (aux_lem_18346 o) (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_11623 o) (aux_sym_4729.AuxNs915.MatrixLinearMapNs4.aux_sym_2728 (aux_lem_28967 o) aux_sym_4729.AuxNs915.aux_lem_7842)) (aux_sym_4729.AuxNs915.AuxNs4493.aux_sym_6833 (aux_lem_25194 o)) (o.aux_sym_7693) (o.aux_sym_7437)
theorem aux_lem_19988 : aux_sym_6671.aux_sym_10278.auxDef_1984 :=
  aux_sym_6671.aux_sym_10278.J.aux_lem_22585 (aux_lem_22418 o) (o.aux_sym_10107) (o.aux_sym_8113) (o.aux_sym_9658) (o.aux_sym_9523) (o.aux_sym_3802) (o.aux_sym_1495) (o.aux_sym_8953) (o.aux_sym_1724)
theorem aux_lem_698 : aux_sym_6671.aux_sym_10278.AuxNs2397 :=
  aux_sym_6671.aux_sym_9159.aux_lem_23928 (aux_lem_25194 o)
theorem aux_lem_6340 : aux_sym_6671.aux_sym_10278.auxDef_8510 :=
  aux_sym_6671.aux_sym_10278.A.aux_sym_2025
theorem aux_lem_18521 : aux_sym_6671.aux_sym_10278.auxDef_4583 :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_12735
theorem aux_lem_20991 : aux_sym_6671.aux_sym_10278.AuxNs3200 :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_26169
theorem aux_lem_11492 : aux_sym_6671.aux_sym_10278.AuxNs2640 :=
  aux_lem_18521 o (aux_lem_30407 o) (aux_lem_19067 o) (aux_lem_20991 o)
theorem aux_lem_27987 : aux_sym_6671.aux_sym_10278.auxDef_1004 :=
  aux_sym_6671.aux_sym_10278.H.aux_lem_14205
theorem aux_lem_11895 : aux_sym_6671.aux_sym_10278.complexDerivTendstoDef :=
  aux_sym_6671.aux_sym_10278.aux_lem_16173
theorem aux_lem_22028 : aux_sym_6671.aux_sym_10278.AuxNs1198 :=
  aux_sym_6671.aux_sym_10278.H.aux_lem_10301
theorem aux_lem_10961 : aux_sym_6671.aux_sym_10278.AuxNs5200 :=
  aux_lem_27987 o (aux_lem_18346 o) (aux_lem_19067 o) (aux_lem_20991 o) (aux_lem_27799 o) (aux_lem_11895 o) (aux_lem_22028 o)
theorem aux_lem_1058 : aux_sym_6671.aux_sym_10278.auxDef_8866 :=
  aux_sym_6671.aux_sym_10278.E.aux_sym_115
theorem aux_lem_12333 : aux_sym_6671.aux_sym_10278.AuxNs1720 :=
  aux_sym_6671.aux_sym_9159.aux_sym_373 (aux_lem_25194 o)
theorem aux_lem_25502 : aux_sym_6671.aux_sym_10278.auxDef_11313 :=
  aux_sym_6671.aux_sym_9159.aux_sym_6458 (aux_lem_25194 o)
theorem aux_lem_5045 : aux_sym_6671.aux_sym_10278.auxDef_11097 :=
  aux_sym_6671.aux_sym_10278.E.aux_sym_2728
theorem aux_lem_33536 : aux_sym_6671.aux_sym_10278.auxDef_9143 :=
  aux_lem_5045 o (aux_lem_3389 o) (aux_lem_28967 o)
theorem aux_lem_17017 : aux_sym_6671.aux_sym_10278.submoduleDef_31 :=
  aux_sym_6671.aux_sym_4354.aux_sym_7989
theorem aux_lem_27529 : aux_sym_6671.W.aux_sym_3402 :=
  aux_lem_1058 o (aux_lem_18346 o) (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_12333 o) (aux_lem_25502 o) (aux_lem_11623 o) (aux_lem_33536 o) (aux_lem_17017 o)
theorem aux_lem_30551 : aux_sym_6671.aux_sym_10278.auxDef_7791 :=
  aux_sym_6671.aux_sym_10278.aux_lem_17351 (o.aux_sym_9523) (o.aux_sym_7219)
theorem aux_lem_9441 : aux_sym_6671.aux_sym_10278.auxDef_2316 :=
  aux_sym_6671.aux_sym_10278.aux_lem_7069
theorem aux_lem_1865 : aux_sym_6671.aux_sym_10278.finsetCardDef_78 :=
  aux_sym_6671.aux_sym_10278.aux_lem_17640
theorem aux_lem_25733 : aux_sym_6671.aux_sym_10278.AuxNs6884 :=
  aux_lem_9441 o (aux_lem_25194 o) (aux_lem_30407 o) (aux_lem_1865 o)
theorem aux_lem_22520 : aux_sym_6671.aux_sym_10278.AuxNs2779 :=
  aux_sym_6671.aux_sym_10278.aux_lem_27500
theorem aux_lem_7710 : aux_sym_6671.aux_sym_10278.AuxNs2434 :=
  aux_lem_30551 o (aux_lem_25194 o) (aux_lem_30407 o) (aux_lem_25733 o) (aux_lem_22520 o)
theorem aux_lem_4190 : aux_sym_6671.aux_sym_10278.auxDef_5052 :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_14266
theorem aux_lem_30130 : aux_sym_6671.aux_sym_10278.AuxNs3929 :=
  aux_lem_4190 o (aux_lem_30407 o) (aux_lem_22520 o)
theorem aux_lem_22007 : aux_sym_6671.aux_sym_10278.AuxNs553 :=
  aux_lem_19988 o (aux_lem_18346 o) (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_30407 o) (aux_lem_698 o) (aux_lem_6340 o) (aux_lem_11492 o) (aux_lem_10961 o) (aux_lem_27529 o) (aux_lem_7710 o) (aux_lem_30130 o)
theorem aux_lem_25267 : aux_sym_6671.aux_sym_10278.AuxNs6295 :=
  aux_sym_6671.aux_sym_10278.J.aux_lem_22844 (o.aux_sym_8113) (o.aux_sym_9658) (o.aux_sym_9523) (o.aux_sym_7219) (o.aux_sym_1119) (o.aux_sym_6429) (aux_lem_13912 o) (aux_lem_15504 o) (aux_lem_8801 o) (aux_lem_22007 o) (o.aux_sym_2910)
theorem aux_lem_31524 : aux_sym_6671.aux_sym_10278.compactDef_4 :=
  aux_sym_6671.aux_sym_10278.H.aux_sym_8427 (o.aux_sym_7219) (o.aux_sym_2915) (o.aux_sym_8953) (aux_lem_12333 o)
theorem aux_lem_17379 : aux_sym_6671.aux_sym_10278.AuxNs6125 :=
  aux_sym_6671.aux_sym_10278.J.aux_lem_29975 (o.aux_sym_10107) (o.aux_sym_8387) (o.aux_sym_6507) (o.aux_sym_8113) (o.aux_sym_9658) (o.aux_sym_9523) (o.aux_sym_7219) (o.aux_sym_6429) (aux_lem_13912 o) (aux_lem_15504 o) (aux_lem_8801 o) (aux_lem_23571 o) (aux_lem_25267 o) (aux_lem_31524 o)
theorem aux_lem_9536 : aux_sym_6671.aux_sym_10278.auxDef_8371 :=
  aux_sym_6671.aux_sym_10278.aux_lem_24773
theorem aux_lem_25730 : aux_sym_6671.W.AuxNs5355 :=
  aux_lem_9536 o (aux_lem_25194 o) (aux_lem_30407 o) (aux_lem_698 o)
theorem aux_lem_31928 : aux_sym_6671.aux_sym_10278.AuxNs3924 :=
  aux_sym_6671.aux_sym_4354.aux_lem_1011
theorem aux_lem_11989 : aux_sym_6671.aux_sym_10278.AuxNs5179 :=
  aux_sym_6671.aux_sym_10278.M.aux_lem_29260 (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_30407 o) (aux_lem_22520 o) (aux_lem_17449 o) (aux_lem_18346 o) (aux_lem_6340 o) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (o.aux_sym_7437) (aux_sym_6671.aux_sym_10278.M.aux_sym_3463 (aux_lem_3389 o) (o.aux_sym_9874)) (o.aux_sym_10429) (aux_sym_6671.aux_sym_10278.U.aux_lem_32492 (aux_lem_19067 o)) (aux_lem_31928 o)
theorem aux_lem_3684 : aux_sym_6671.aux_sym_10278.auxDef_3728 :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_25028
theorem aux_lem_10446 : aux_sym_6671.aux_sym_10278.AuxNs505 :=
  aux_sym_6671.aux_sym_9159.aux_lem_16424
theorem aux_lem_10912 : aux_sym_6671.aux_sym_10278.AuxNs1788 :=
  aux_lem_3684 o (aux_lem_30407 o) (aux_lem_22520 o) (aux_lem_22958 o) (aux_lem_10446 o)
theorem aux_lem_4481 : aux_sym_6671.aux_sym_6529.AuxNs5313 :=
  aux_sym_6671.aux_sym_6529.aux_sym_7990.aux_lem_5854 (aux_lem_30407 o) (aux_lem_31928 o)
theorem aux_lem_25506 : aux_sym_6671.aux_sym_10278.AuxNs3214 :=
  aux_sym_6671.aux_sym_6529.V.aux_lem_24836 (o.aux_sym_9523) (o.aux_sym_9658) (aux_lem_25194 o) (aux_lem_30407 o) (aux_lem_11492 o) (aux_lem_30130 o) (aux_lem_10961 o) (aux_lem_25730 o) (aux_lem_7710 o) (aux_lem_3389 o) (aux_lem_11989 o) (aux_lem_10912 o) (aux_lem_4481 o)
theorem aux_lem_17554 : aux_sym_6671.aux_sym_6529.V.AuxNs1582 :=
  aux_sym_6671.aux_sym_6529.V.aux_lem_27834 (o.aux_sym_9523) (o.aux_sym_9658) (aux_lem_25194 o) (aux_lem_30407 o) (aux_lem_11492 o) (aux_lem_30130 o) (aux_lem_10961 o) (aux_lem_25730 o) (aux_lem_7710 o)
theorem aux_lem_32094 : aux_sym_6671.aux_sym_10278.AuxNs1541 :=
  aux_sym_6671.aux_sym_6529.V.aux_lem_19402 (aux_lem_17554 o) (aux_lem_10912 o)
theorem aux_lem_30882 : aux_sym_6671.aux_sym_6529.auxDef_7921 :=
  aux_sym_6671.aux_sym_6529.AuxNs5161.aux_lem_2024 (o.aux_sym_6429) (o.aux_sym_10692) (o.aux_sym_10932) (o.aux_sym_3827) (o.aux_sym_1145) (o.aux_sym_9658)
theorem aux_lem_11926 : aux_sym_6671.aux_sym_6529.detDef_14 :=
  aux_sym_6671.aux_sym_6529.AuxNs2140.aux_sym_6000
theorem aux_lem_4108 : aux_sym_6671.aux_sym_6529.complexDef_533 :=
  aux_sym_6671.aux_sym_6529.aux_sym_6270.aux_lem_4864 (o.aux_sym_9523) (aux_lem_25194 o) (aux_lem_17449 o) (o.aux_sym_5793) (o.aux_sym_7819) (o.aux_sym_3598) (o.aux_sym_10550) (o.aux_sym_5129) (o.aux_sym_3802) (aux_lem_30882 o) (aux_lem_11926 o)
theorem aux_lem_5874 : aux_sym_6671.aux_sym_10278.AuxNs3305 :=
  aux_sym_6671.aux_sym_4354.aux_lem_23778 (aux_lem_22520 o) (aux_lem_22958 o) (aux_lem_4108 o)
theorem aux_lem_8632 : aux_sym_6671.aux_sym_6529.AuxNs3148 :=
  aux_sym_6671.aux_sym_6529.V.aux_lem_8309 (o.aux_sym_9523) (o.aux_sym_9658) (aux_lem_25194 o) (aux_lem_30407 o) (aux_lem_11492 o) (aux_lem_30130 o) (aux_lem_10961 o) (aux_lem_25730 o) (aux_lem_7710 o) (aux_lem_3389 o) (aux_lem_11989 o)
theorem aux_lem_23321 : aux_sym_6671.aux_sym_6529.AuxNs3950 :=
  aux_sym_6671.aux_sym_6529.AuxNs2140.aux_lem_4174
theorem aux_lem_27948 : aux_sym_6671.aux_sym_6529.AuxNs2601 :=
  aux_sym_6671.aux_sym_6529.aux_sym_6270.aux_lem_5912 (o.aux_sym_9523) (aux_lem_25194 o) (aux_lem_17449 o) (o.aux_sym_5793) (o.aux_sym_7819) (o.aux_sym_3598) (o.aux_sym_10550) (o.aux_sym_5129) (o.aux_sym_3802) (aux_lem_30882 o) (aux_lem_23321 o)
theorem aux_lem_24410 : aux_sym_6671.aux_sym_10278.AuxNs1692 :=
  aux_sym_6671.aux_sym_10278.T.aux_lem_18942 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_363 o.aux_sym_7775)
theorem aux_lem_10480 : aux_sym_6671.aux_sym_10278.AuxNs5039 :=
  aux_sym_6671.aux_sym_10278.R.aux_lem_22211 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (aux_lem_22520 o) (aux_lem_11492 o)
theorem aux_lem_1536 : aux_sym_6671.aux_sym_10278.AuxNs6007 :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_3601 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_363 o.aux_sym_7775) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_5190 o.aux_sym_3618) (o.aux_sym_5793) (o.aux_sym_7641) (aux_lem_10480 o)
theorem aux_lem_24978 : aux_sym_6671.aux_sym_7188.complexDef_243 :=
  aux_sym_6671.aux_sym_7188.MatrixLinearMapNs.aux_sym_2103 (o.aux_sym_8387) (o.aux_sym_6507) (o.aux_sym_7219)
theorem aux_lem_11179 : aux_sym_6671.aux_sym_10278.U.AuxNs2979 :=
  aux_sym_6671.aux_sym_10278.U.aux_lem_12917 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_363 o.aux_sym_7775) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_5190 o.aux_sym_3618) (o.aux_sym_3311) (o.aux_sym_9658) (aux_lem_24978 o) (aux_lem_24410 o) (aux_lem_10480 o) (aux_lem_1536 o) (aux_lem_30882 o) (aux_lem_25267 o) (aux_lem_13912 o) (aux_lem_31524 o)
theorem aux_lem_12732 : aux_sym_6671.aux_sym_6529.AuxNs5161.AuxNs883 :=
  aux_sym_6671.aux_sym_6529.AuxNs5161.aux_lem_20462 (aux_lem_3389 o) (aux_lem_17449 o) (aux_lem_30130 o) (aux_lem_11492 o) (aux_lem_4481 o)
theorem aux_lem_28351 : aux_sym_6671.aux_sym_6529.normDef_20 :=
  aux_sym_6671.aux_sym_6529.aux_sym_9805
theorem aux_lem_13735 : aux_sym_6671.aux_sym_6529.AuxNs3180 :=
  aux_sym_6671.aux_sym_6529.aux_sym_7990.aux_lem_1117
theorem aux_lem_9172 : aux_sym_6671.aux_sym_6529.AuxNs6652 :=
  aux_sym_6671.aux_sym_6529.aux_lem_20604 (aux_lem_22418 o) (aux_lem_18346 o) (aux_lem_25194 o) (aux_lem_6340 o) (aux_lem_27529 o) (aux_lem_4481 o) (aux_lem_13735 o)
theorem aux_lem_3181 : aux_sym_6671.aux_sym_6529.AuxNs2645 :=
  aux_sym_6671.aux_sym_6529.V.aux_lem_25586 (o.aux_sym_9523) (aux_lem_25194 o) (aux_lem_30407 o) (aux_lem_698 o) (aux_lem_28351 o) (aux_lem_11492 o) (aux_lem_30130 o) (aux_lem_10961 o) (aux_lem_25730 o) (aux_lem_7710 o) (aux_lem_9172 o) (aux_lem_4481 o)
theorem aux_lem_1209 : aux_sym_6671.aux_sym_6529.auxDef_10106 :=
  aux_sym_6671.aux_sym_6529.aux_lem_30910
theorem aux_lem_29286 : aux_sym_6671.aux_sym_10278.AuxNs3054 :=
  aux_sym_6671.aux_sym_10278.aux_lem_10943
theorem aux_lem_10258 : aux_sym_6671.aux_sym_10278.auxDef_4686 :=
  aux_sym_6671.aux_sym_10278.aux_lem_3438
theorem aux_lem_6802 : aux_sym_6671.aux_sym_10278.auxDef_12447 :=
  aux_sym_6671.aux_sym_10278.aux_lem_18950
theorem aux_lem_3634 : aux_sym_6671.aux_sym_10278.auxDef_3462 :=
  aux_lem_6802 o (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_12333 o) (aux_lem_1865 o)
theorem aux_lem_18502 : aux_sym_6671.aux_sym_10278.auxDef_3720 :=
  aux_sym_6671.aux_sym_3200.proj (o.aux_sym_9523) (o.aux_sym_7219) (aux_lem_18346 o) (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_12333 o) (aux_lem_25502 o) (aux_lem_10258 o) (aux_lem_3634 o)
theorem aux_lem_12381 : aux_sym_6671.W.auxDef_10267 :=
  aux_sym_6671.aux_sym_3200.aux_sym_302 (o.aux_sym_9523) (aux_lem_18346 o) (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_12333 o) (aux_lem_25502 o) (aux_lem_29286 o) (aux_lem_18502 o)
theorem aux_lem_24591 : aux_sym_4729.AuxNs915.aux_sym_9833 :=
  aux_sym_4729.AuxNs915.aux_sym_4865 (o.aux_sym_9523) (o.aux_sym_7219) (aux_lem_18346 o) (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_10258 o) aux_sym_4729.AuxNs915.aux_sym_7138 aux_sym_4729.AuxNs915.aux_sym_1457 (aux_sym_6671.aux_sym_10278.AuxNs4493.aux_decl_255 (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_1865 o))
theorem aux_lem_32301 : aux_sym_6671.aux_sym_6529.AuxNs3835 :=
  aux_sym_6671.aux_sym_6529.Std.aux_lem_16170 (o.aux_sym_9523) (aux_lem_18346 o) (aux_lem_25194 o) (aux_lem_3389 o) (aux_lem_30407 o) (aux_lem_6340 o) (aux_lem_17449 o) (aux_lem_11989 o) (aux_lem_10912 o) (aux_lem_12381 o) (aux_lem_4481 o) (aux_lem_24591 o)
theorem aux_lem_4393 : aux_sym_6671.aux_sym_6529.AuxNs6079 :=
  aux_lem_1209 o (aux_lem_32301 o) (aux_lem_10961 o)
theorem aux_lem_3268 : aux_sym_6671.aux_sym_6529.AuxNs893 :=
  aux_sym_6671.aux_sym_6529.aux_lem_24418
theorem aux_lem_25699 : aux_sym_6671.aux_sym_6529.AuxNs4179 :=
  aux_sym_6671.aux_sym_6529.aux_lem_24809 (o.aux_sym_9523) (aux_lem_25267 o) (aux_lem_4393 o) (aux_lem_3181 o) (aux_lem_3268 o)
theorem aux_lem_20311 : aux_sym_6671.aux_sym_6529.auxDef_9049 :=
  aux_sym_6671.aux_sym_6529.aux_lem_10749
theorem aux_lem_17548 : aux_sym_6671.aux_sym_6529.AuxNs5185 :=
  aux_sym_6671.aux_sym_6529.AuxNs5161.aux_lem_10845 (o.aux_sym_9523) (o.aux_sym_7219) (o.aux_sym_9658) (aux_lem_12732 o) (aux_lem_13912 o) (aux_lem_15504 o) (aux_lem_25267 o) (aux_lem_25506 o) (aux_lem_3181 o) (aux_lem_25699 o) (aux_lem_20311 o)
theorem aux_lem_1939 : aux_sym_6671.aux_sym_6529.AuxNs4862 :=
  aux_sym_6671.aux_sym_6529.aux_sym_5268.aux_lem_27490 (o.aux_sym_9658) (o.aux_sym_7908) (aux_lem_22520 o) (aux_lem_22958 o) (aux_lem_30130 o) (aux_lem_11492 o)
theorem aux_lem_14397 : aux_sym_6671.aux_sym_6529.AuxNs4294 :=
  aux_sym_6671.aux_sym_6529.aux_sym_6270.aux_lem_7937 (o.aux_sym_9523) (aux_lem_25194 o) (aux_lem_17449 o)
theorem aux_lem_6440 : aux_sym_6671.aux_sym_6529.AuxNs4183 :=
  aux_sym_6671.aux_sym_6529.aux_sym_6270.aux_lem_28498 (aux_lem_22520 o) (aux_lem_22958 o) (aux_lem_11492 o)
theorem aux_lem_16578 : aux_sym_6671.aux_sym_10278.AuxNs6013 :=
  aux_sym_6671.aux_sym_10278.aux_lem_21667
theorem aux_lem_5797 : aux_sym_6671.aux_sym_6529.auxDef_2938 :=
  aux_sym_6671.LT.A.aux_sym_123.aux_sym_233 (o.aux_sym_9414)
theorem aux_lem_18185 : aux_sym_6671.aux_sym_6529.AuxNs1398 :=
  aux_sym_6671.aux_sym_6529.AuxNs502.aux_lem_26894 (aux_lem_31928 o) (aux_lem_4481 o)
theorem aux_lem_24164 : aux_sym_6671.aux_sym_6529.auxDef_8851 :=
  aux_sym_6671.aux_sym_6529.AuxStruct26.aux_lem_16863
theorem aux_lem_33380 : aux_sym_6671.aux_sym_6529.AuxNs3838 :=
  aux_lem_24164 o (aux_lem_3389 o) (aux_lem_30407 o) (aux_lem_22520 o) (aux_lem_22958 o) (aux_lem_11492 o) (aux_lem_17449 o)
theorem aux_lem_31933 : aux_sym_6671.aux_sym_6529.AuxNs2695 :=
  aux_sym_6671.aux_sym_6529.AuxNs3411.aux_lem_29991 (aux_lem_5797 o)
theorem aux_lem_2720 : aux_sym_6671.aux_sym_6529.auxDef_7525 :=
  aux_sym_6671.aux_sym_6529.AuxNs4451.aux_sym_7902
theorem aux_lem_24791 : aux_sym_6671.aux_sym_6529.AuxNs1856 :=
  aux_sym_6671.aux_sym_6529.aux_lem_5428 (aux_lem_16578 o)
theorem aux_lem_28880 : aux_sym_6671.aux_sym_532.AuxNs1328 :=
  aux_sym_6671.aux_sym_532.aux_lem_13360 (aux_lem_5797 o) (aux_lem_1939 o)
theorem aux_lem_4898 : aux_sym_6671.aux_sym_6529.AuxNs2844 :=
  aux_sym_6671.aux_sym_6529.AuxNs5441.aux_lem_22923 (aux_lem_17449 o) (aux_lem_16578 o) (aux_lem_5797 o) (aux_lem_18185 o) (aux_lem_33380 o) (aux_lem_31933 o) (aux_lem_2720 o) (aux_lem_24791 o) (aux_lem_4481 o) (aux_lem_28880 o)
theorem aux_lem_26848 : aux_sym_6671.aux_sym_10278.AuxNs4903 :=
  aux_sym_6671.aux_sym_10278.R.aux_lem_26179 (aux_lem_25194 o)
theorem aux_lem_8396 : aux_sym_6671.aux_sym_10278.AuxNs2074 :=
  aux_sym_6671.aux_sym_10278.aux_lem_17715
theorem aux_lem_7389 : aux_sym_6671.aux_sym_6529.AuxNs877 :=
  aux_sym_6671.aux_sym_10278.R.aux_lem_29531 (aux_lem_25194 o) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (aux_lem_30407 o) (aux_lem_22520 o) (aux_lem_22958 o) (aux_lem_8396 o) (aux_lem_11492 o) (aux_lem_10912 o)
theorem aux_lem_8668 : aux_sym_6671.aux_sym_7303.AuxNs3121 :=
  aux_sym_6671.aux_sym_10278.T.H.aux_lem_9861 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_363 o.aux_sym_7775) (aux_sym_6671.aux_sym_10278.T.H.aux_lem_24573 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_363 o.aux_sym_7775) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_4574 o.aux_sym_3618))
theorem aux_lem_23131 : aux_sym_6671.aux_sym_10278.auxDef_9816 :=
  aux_sym_6671.aux_sym_10278.R.aux_lem_14447 (aux_lem_25194 o)
theorem aux_lem_24044 : aux_sym_6671.aux_sym_10278.AuxNs6345 :=
  aux_lem_23131 o (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (aux_lem_30407 o) (aux_lem_22520 o) (aux_lem_22958 o)
theorem aux_lem_12743 : aux_sym_6671.aux_sym_7303.AuxNs3599 :=
  aux_sym_6671.aux_sym_10278.R.H.aux_lem_20669 (aux_lem_25194 o) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (aux_lem_30407 o) (aux_lem_22520 o) (aux_lem_22958 o) (aux_lem_11492 o) (aux_lem_10912 o) (aux_sym_6671.aux_sym_7303.AuxNs1334.aux_lem_22003 (aux_lem_8396 o)) (aux_lem_24044 o)
theorem aux_lem_30473 : aux_sym_6671.aux_sym_10278.AuxNs2306 :=
  aux_sym_6671.aux_sym_10278.AuxNs753.aux_lem_19465
theorem aux_lem_11942 : aux_sym_6671.aux_sym_7303.AuxNs1319 :=
  aux_sym_6671.aux_sym_10278.R.H.aux_lem_7660 (aux_lem_22520 o) (aux_lem_24044 o) (aux_sym_6671.aux_sym_10278.T.H.aux_lem_5311 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_363 o.aux_sym_7775) (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_27 o.aux_sym_7693) (fun g => ((aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_4574 o.aux_sym_3618) g).aux_sym_6542) (aux_sym_4729.aux_sym_10314.aux_sym_9214.ht o.aux_sym_3618)) (aux_sym_6671.aux_sym_10278.T.H.aux_lem_15485 (aux_lem_8668 o) (aux_lem_30473 o))
theorem aux_lem_22095 : aux_sym_6671.aux_sym_7303.AuxNs3440 :=
  aux_sym_6671.aux_sym_7303.aux_lem_14586 (aux_sym_4729.aux_sym_10314.aux_sym_9214.aux_sym_5190 o.aux_sym_3618) (o.aux_sym_3248) (o.aux_sym_7437) (o.aux_sym_9658) (o.aux_sym_9523) (o.aux_sym_7219) (o.aux_sym_3598) (aux_lem_24410 o) (aux_lem_10480 o) (aux_lem_1536 o) (aux_lem_11179 o) (aux_lem_25267 o) (aux_lem_23571 o) (aux_lem_32094 o) (aux_lem_25506 o) (aux_lem_12732 o) (aux_lem_17548 o) (aux_lem_30882 o) (aux_lem_1939 o) (aux_lem_14397 o) (aux_lem_6440 o) (aux_lem_17449 o) (aux_lem_4898 o) (aux_lem_26848 o) (aux_lem_7389 o) (aux_lem_8668 o) (aux_lem_12743 o) (aux_lem_11942 o)
end aux_sym_4729.AuxNs3982
