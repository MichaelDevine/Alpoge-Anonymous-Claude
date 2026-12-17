import Proofs.IntermediateField.IntermediateFieldMod3
import Proofs.General.AuxLemmas610
import Proofs.Scheme.SchemeSheafIdeal5
import Proofs.MvPolynomial.MvpolyFinsetAeval5
import Proofs.MvPolynomial.MvpolyMatrixDet152
import Proofs.Measure.MeasureMvpolyMatrix4
import Proofs.Measure.MeasureMatrixComplexLe7
import Proofs.Measure.MeasurableMeasureIntegrableEq17
import Proofs.Measure.MeasureMvpolyMatrixMem2
import Proofs.MvPolynomial.MvpolyMatrixDet39
import Proofs.Measure.MeasureComplexDerivLe8
import Proofs.Measure.MeasureIntegrableIntegralLe23
import Proofs.Measure.MeasureIntegrableIntegralEq13
import Proofs.Convex.ConvexMeasureMvpoly4
import Proofs.Measure.MeasureComplexDistLe3
import Proofs.Analytic.ComplexAnalyticDeriv
import Proofs.Convex.ConvexMeasureIntegrableLe
import Proofs.Measure.MeasureMvpolyMatrixLe3
import Proofs.Measure.MeasureIntegralComplex7
import Proofs.Measure.MeasureIntegrableIntegralLe5
import Proofs.Matrix.MatrixDetLinIndep7
import Proofs.Measure.MeasureMvpolySubmodule
import Proofs.Measure.MeasureComplexEuclideanEq2
import Proofs.Measure.MeasureMvpolyMatrixEq16
import Proofs.MvPolynomial.MvpolyMatrixComplexEq
import Proofs.Measure.MeasureIntegralMvpolyLe6
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero8
import Proofs.Scheme.SchemeMod
import Proofs.Scheme.SchemeSheafKaehlerIff
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem3
import Proofs.Derivation.DerivationMvpolyLinearMapEq2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly17
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq6
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq10
import Proofs.MvPolynomial.MvpolyPolySubmodule26
import Proofs.MvPolynomial.MvpolyAlgHomComplex
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEq5
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom15

namespace aux_sym_5167.AuxNs5459.AuxNs376

theorem aux_sym_1444 : LangVojtaGeneratedInternal := aux_lem_9913 AuxNs5216.aux_sym_3601

theorem aux_sym_5867 : AuxStruct276 := by
  have aux_sym_5244 : AuxNs5459.matrixComplexAnalyticDef_2 := AuxNs5459.aux_sym_7389.aux_sym_5244
  have aux_sym_8450 : AuxNs5459.integralComplexDistDef := AuxNs5459.aux_sym_7389.aux_sym_8450
  have aux_sym_1723 : AuxNs5459.AuxNs2591 := AuxNs5459.aux_sym_7389.aux_sym_1723
  have aux_sym_10536 : AuxNs5459.auxDef_10703 := AuxNs5459.aux_sym_7389.aux_sym_10536 aux_sym_5244
  have aux_sym_3757 : AuxNs5459.AuxNs1989 := AuxNs5459.aux_sym_7389.aux_sym_3757 aux_sym_10536
  have aux_sym_7564 : AuxNs5459.AuxNs1764 := AuxNs5459.aux_sym_7389.aux_sym_7564
  have aux_sym_7860 : AuxNs5459.distDef_17 := AuxNs5459.aux_sym_7389.aux_sym_7860 aux_sym_5244 aux_sym_7564
  have aux_sym_4693 : AuxNs5459.auxDef_13229 := AuxNs5459.aux_sym_7389.aux_sym_4693 aux_sym_5244
  have aux_sym_10813 : AuxNs5459.auxDef_11488 := AuxNs5459.aux_sym_7389.aux_sym_10813 aux_sym_5244 aux_sym_8450 aux_sym_3757
  have aux_sym_5215 : AuxNs5459.distNnrealDef_6 := AuxNs5459.aux_sym_7389.aux_sym_5215 aux_sym_5244 aux_sym_8450 aux_sym_3757
  have aux_sym_6864 : AuxNs5459.integralComplexNormDef_6 := AuxNs5459.aux_sym_7389.aux_sym_6864
  have aux_sym_4432 : AuxNs5459.integralComplexNormDef := AuxNs5459.aux_sym_7389.aux_sym_4432 aux_sym_5244 aux_sym_6864
  have aux_sym_558 : AuxNs5459.measureIntegralComplexDef_2 := AuxNs5459.aux_sym_7389.aux_sym_558 aux_sym_1723 aux_sym_3757
  have aux_sym_3109 : AuxNs5459.complexDerivEventuallyDef_4 := AuxNs5459.aux_sym_7389.aux_sym_3109 aux_sym_5244 aux_sym_4432 aux_sym_558
  have aux_sym_9314 : AuxNs5459.complexDerivCompactDef_2 := AuxNs5459.aux_sym_7389.aux_sym_9314 aux_sym_5244 aux_sym_3109
  have aux_sym_2904 : AuxNs5459.complexDerivNormDef_11 := AuxNs5459.aux_sym_7389.aux_sym_2904 aux_sym_5244 aux_sym_1723 aux_sym_3757
    aux_sym_9314
  have aux_sym_9558 : AuxNs5459.complexDistNormDef_12 := AuxNs5459.aux_sym_7389.aux_sym_9558 aux_sym_5244 aux_sym_8450
  have aux_sym_3381 : AuxNs5459.sum_aux_7 := AuxNs5459.aux_sym_7389.aux_sym_3381 aux_sym_5244
  have aux_sym_7895 : AuxNs5459.complexDerivDistDef_2 := AuxNs5459.aux_sym_7389.aux_sym_7895 aux_sym_5244 aux_sym_1723 aux_sym_10536 aux_sym_3381
    aux_sym_2904 aux_sym_9558
  have aux_sym_8104 : AuxNs5459.measureEventuallyNhdsDef := AuxNs5459.aux_sym_7389.aux_sym_8104
  have aux_sym_3859 : AuxNs5459.distDef_11 := AuxNs5459.aux_sym_7389.aux_sym_3859 aux_sym_5244 aux_sym_1723 aux_sym_10536
    aux_sym_3757 aux_sym_7860 aux_sym_4693 aux_sym_10813 aux_sym_5215 aux_sym_7895 aux_sym_8104
  have aux_sym_7277 : AuxNs5459.distDef_21 := AuxNs5459.aux_sym_7389.aux_sym_7277
  have aux_sym_4316 : AuxNs5459.AuxNs5779 := AuxNs5459.aux_sym_7389.aux_sym_4316
  have aux_sym_456 : AuxNs5459.complexDef_281 := AuxNs5459.aux_sym_7389.aux_sym_456 aux_sym_5244
  have aux_sym_9122 : AuxNs5459.complexDistNormDef_13 := AuxNs5459.aux_sym_7389.aux_sym_9122 aux_sym_5244 aux_sym_1723
    aux_sym_10536 aux_sym_2904 aux_sym_4316 aux_sym_456
  have aux_sym_4562 : AuxNs5459.mvpolyPolyComplexDef_7 := AuxNs5459.aux_sym_7389.aux_sym_4562 aux_sym_1723
    aux_sym_4316
  have aux_sym_5870 : AuxNs5459.complexEventuallyFilterDef_4 := AuxNs5459.aux_sym_7389.aux_sym_5870 aux_sym_4693 aux_sym_3859
    aux_sym_7277 aux_sym_4316 aux_sym_9122
  have pointwise : AuxNs5459.mvpolyEvalDef_2 := AuxNs5459.aux_sym_7389.pointwise aux_sym_1723 aux_sym_4316
  have aux_sym_8483 : AuxNs5459.mvpolyPolyLinIndepDef_2 := AuxNs5459.aux_sym_7389.aux_sym_8483 aux_sym_5870 pointwise
    aux_sym_4562
  have aux_sym_2573 : AuxNs5459.complexDef_582 := AuxNs5459.aux_sym_7389.aux_sym_2573
  have aux_sym_462 : AuxNs5459.integrableIntegralComplexDef := AuxNs5459.aux_sym_7389.aux_sym_462
  have aux_sym_8148 : AuxNs5459.complexDistDef_26 := AuxNs5459.aux_sym_7389.aux_sym_8148
  have idempotent : AuxNs5459.matrixComplexDistDef := AuxNs5459.aux_sym_7389.idempotent
  have aux_sym_1693 : AuxNs5459.complexDistDef_13 := AuxNs5459.aux_sym_7389.aux_sym_1693 aux_sym_2573 aux_sym_8148 idempotent
  have aux_sym_3643 : AuxNs5459.complexDistDef_6 := AuxNs5459.aux_sym_7389.aux_sym_3643
  have aux_sym_6149 : AuxNs5459.AuxNs5704 := AuxNs5459.aux_sym_7389.aux_sym_6149
  have aux_sym_9968 : AuxNs5459.auxDef_5648 := AuxNs5459.aux_sym_7389.aux_sym_9968 aux_sym_8450 aux_sym_2573 aux_sym_3643
  have aux_sym_6303 : AuxNs5459.matrixComplexAnalyticDef := AuxNs5459.aux_sym_7389.aux_sym_6303 aux_sym_5244 aux_sym_3381
  have aux_sym_8276 : AuxNs5459.integralComplexDerivDef_8 := AuxNs5459.aux_sym_7389.aux_sym_8276
  have aux_sym_10498 : AuxNs5459.integralComplexDerivDef_7 := AuxNs5459.aux_sym_7389.aux_sym_10498 aux_sym_5244 aux_sym_8450 aux_sym_3381
    aux_sym_3643
  have aux_sym_9463 : AuxNs5459.derivDef_8 := AuxNs5459.aux_sym_7389.aux_sym_9463 aux_sym_5244 aux_sym_3381 aux_sym_2573
  have extend : AuxNs5459.AuxNs289 := AuxNs5459.aux_sym_7389.extend
  have aux_sym_4353 : AuxNs5459.schemeDef_126 := AuxNs5459.aux_sym_7389.aux_sym_4353
  have aux_sym_3090 : AuxNs5459.idealDef_52 := AuxNs5459.aux_sym_7389.aux_sym_3090
  have aux_sym_7986 : AuxNs5459.complexDef_77 := AuxNs5459.aux_sym_7389.aux_sym_7986
  have aux_sym_5028 : AuxNs5459.AuxNs2882 := AuxNs5459.aux_sym_7389.aux_sym_5028
  have aux_sym_10244 : AuxNs5459.mvpolyPolyCoeffDef_24 := AuxNs5459.aux_sym_7389.aux_sym_10244
  have aux_sym_8731 : AuxNs5459.linIndepDef_3 := AuxNs5459.aux_sym_7389.aux_sym_8731 aux_sym_10244
  have aux_sym_10591 : AuxNs5459.auxDef_868 := AuxNs5459.aux_sym_7389.aux_sym_10591
  have aux_sym_8161 : AuxNs5459.derivationMvpolyPolyDef_3 := AuxNs5459.aux_sym_7389.aux_sym_8161
  have aux_sym_1015 : AuxNs5459.mvpolyPolyComplexDef_46 := AuxNs5459.aux_sym_7389.aux_sym_1015 aux_sym_4316
  have aux_sym_7443 : AuxNs5459.algHomComplexNormDef := AuxNs5459.aux_sym_7389.aux_sym_7443
  have aux_sym_6648 : AuxNs5459.mvpolyPolyLinIndepDef_3 := AuxNs5459.aux_sym_7389.aux_sym_6648 aux_sym_7443
  exact ⟨aux_sym_3381, aux_sym_2573, aux_sym_5244, aux_sym_8450, aux_sym_8148, idempotent, aux_sym_1723, aux_sym_462, aux_sym_6149,
    aux_sym_6303, aux_sym_9968, aux_sym_8276, aux_sym_10498, aux_sym_1693, aux_sym_9463, extend, aux_sym_4316, aux_sym_3090,
    aux_lem_6830, aux_lem_4489, aux_sym_4353, aux_sym_7986, aux_sym_5028, aux_sym_10591, aux_sym_8161,
    aux_sym_1015, aux_sym_6648, aux_sym_8731, aux_sym_8483, aux_sym_1444, aux_lem_4527⟩

theorem aux_sym_7389 : AuxNs5867 where
  aux_sym_6213 := aux_lem_12008
  aux_sym_7485 := aux_lem_12781
  aux_sym_6879 := aux_lem_28007
  aux_sym_6352 := aux_lem_14640
  aux_sym_1284 := aux_lem_1035
  aux_sym_1956 := aux_lem_18217
  aux_sym_9671 := aux_lem_27976
  regular := aux_lem_4521
  rescale := aux_lem_21378
  aux_sym_2098 := aux_lem_17927
  aux_sym_3912 := aux_lem_21335
  flow := aux_lem_26216
  families := aux_lem_24515
  aux_sym_1910 := aux_lem_31629
  aux_sym_1084 := aux_lem_29247
  aux_sym_8815 := aux_lem_6386
  aux_sym_8838 := aux_lem_30539
  aux_sym_6441 := aux_lem_17411
  aux_sym_5269 := aux_lem_8714
  aux_sym_10345 := aux_lem_18479
  aux_sym_3224 := aux_lem_3618
  aux_sym_2074 := aux_lem_29466
  aux_sym_1623 := aux_lem_18054
  aux_sym_6250 := aux_lem_1282
  aux_sym_5960 := aux_lem_24282
  aux_sym_8577 := aux_lem_17174
  aux_sym_846 := aux_lem_2252
  aux_sym_5462 := aux_lem_25133
  aux_sym_3808 := aux_lem_13776
  aux_sym_2673 := aux_lem_21766
  aux_sym_2219 := aux_lem_5092
  aux_sym_7831 := AuxNs3905
  aux_sym_8106 := aux_lem_23231
  aux_sym_6796 := aux_lem_639
  aux_sym_8991 := aux_lem_30827

theorem aux_sym_6796 : mvpolyComplexAevalDef_3 := (aux_lem_11647 aux_sym_5867 aux_sym_7389).1

theorem aux_sym_8991 : intermediateFieldMvpolyComplexDef_5 := (aux_lem_11647 aux_sym_5867 aux_sym_7389).2

end aux_sym_5167.AuxNs5459.AuxNs376
