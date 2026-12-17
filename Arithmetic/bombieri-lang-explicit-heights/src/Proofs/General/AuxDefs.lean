import Proofs.General.AuxLemmas407
import Proofs.General.AuxLemmas303

open aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

structure AuxNs5867 : Prop where
  aux_sym_5244 : matrixComplexAnalyticDef_2
  aux_sym_8450 : integralComplexDistDef
  aux_sym_1723 : AuxNs2591
  aux_sym_10536 : auxDef_2397
  aux_sym_3757 : auxDef_4629
  aux_sym_7564 : AuxNs1764
  aux_sym_7860 : AuxNs2360
  aux_sym_4693 : auxDef_714
  aux_sym_10813 : AuxNs2675
  aux_sym_5215 : AuxNs6734
  aux_sym_6864 : integralComplexNormDef_6
  aux_sym_4432 : auxDef_7310
  aux_sym_558 : auxDef_9766
  aux_sym_3109 : auxDef_5320
  aux_sym_9314 : AuxNs2622
  aux_sym_2904 : auxDef_4172
  aux_sym_9558 : auxDef_11043
  aux_sym_3381 : auxDef_8444
  aux_sym_7895 : AuxNs1213
  aux_sym_8104 : measureEventuallyNhdsDef
  aux_sym_3859 : auxDef_9903
  aux_sym_7277 : distDef_21
  aux_sym_4316 : AuxNs5779
  aux_sym_456 : AuxNs4119
  aux_sym_9122 : auxDef_8063
  aux_sym_4562 : AuxNs5818
  aux_sym_5870 : auxDef_3829
  pointwise : auxDef_3061
  aux_sym_8483 : auxDef_2770
  aux_sym_2573 : complexDef_582
  aux_sym_7485 : AuxNs2117
  aux_sym_6879 : auxDef_11177
  aux_sym_462 : integrableIntegralComplexDef
  aux_sym_6352 : auxDef_12784
  aux_sym_8148 : complexDistDef_26
  idempotent : matrixComplexDistDef
  aux_sym_1693 : auxDef_1019
  aux_sym_9671 : auxDef_10649
  regular : auxDef_4578
  aux_sym_3643 : complexDistDef_6
  aux_sym_6149 : AuxNs5704
  aux_sym_9968 : auxDef_7399
  aux_sym_8838 : AuxNs662
  aux_sym_2098 : AuxNs2236
  aux_sym_6303 : auxDef_4366
  aux_sym_7280 : auxDef_2735
  aux_sym_7565 : auxDef_9811
  families : AuxNs6444
  aux_sym_1910 : AuxNs3546
  aux_sym_8276 : integralComplexDerivDef_8
  aux_sym_10498 : AuxNs2367
  aux_sym_1084 : auxDef_9409
  aux_sym_8815 : auxDef_6958
  aux_sym_9463 : auxDef_4560
  aux_sym_6441 : auxDef_11873
  aux_sym_5269 : auxDef_13480
  extend : AuxNs289
  aux_sym_10345 : auxDef_1795
  aux_sym_2806 : auxDef_2764
  aux_sym_3224 : auxDef_13354
  aux_sym_2074 : AuxNs3153
  aux_sym_1623 : auxDef_11256
  aux_sym_1675 : auxDef_2868
  aux_sym_4353 : schemeDef_126
  aux_sym_3090 : idealDef_52
  aux_sym_5216 : auxDef_1213
  aux_sym_7645 : auxDef_10565
  aux_sym_7986 : complexDef_77
  birational : AuxNs164
  aux_sym_5028 : AuxNs2882
  aux_sym_10614 : auxDef_9672
  aux_sym_921 : derivationDef_21
  aux_sym_10244 : mvpolyPolyCoeffDef_24
  aux_sym_8731 : auxDef_374
  aux_sym_10591 : auxDef_868
  aux_sym_8161 : derivationMvpolyPolyDef_3
  aux_sym_1015 : auxDef_5867
  aux_sym_7443 : algHomComplexNormDef
  aux_sym_6648 : auxDef_6659
  aux_sym_2673 : auxDef_10792
  aux_sym_2219 : auxDef_8565
  aux_sym_7831 : AuxNs4548
  aux_sym_7807 : auxDef_686
  aux_sym_785 : auxDef_5369
  aux_sym_6796 : auxDef_1443

theorem aux_lem_11647 (s : AuxNs5867) (h_step_33984 : auxDef_7471) :
    complexDef_145 ∧ mvpolyComplexAevalDef_3 := by
  have aux_sym_5244 : matrixComplexAnalyticDef_2 := s.aux_sym_5244
  have aux_sym_8450 : integralComplexDistDef := s.aux_sym_8450
  have aux_sym_1723 : AuxNs2591 := s.aux_sym_1723
  have aux_sym_10536 : auxDef_10703 := s.aux_sym_10536 aux_sym_5244
  have aux_sym_3757 : AuxNs1989 := s.aux_sym_3757 aux_sym_10536
  have aux_sym_7564 : AuxNs1764 := s.aux_sym_7564
  have aux_sym_7860 : distDef_17 := s.aux_sym_7860 aux_sym_5244 aux_sym_7564
  have aux_sym_4693 : auxDef_13229 := s.aux_sym_4693 aux_sym_5244
  have aux_sym_10813 : auxDef_11488 := s.aux_sym_10813 aux_sym_5244 aux_sym_8450 aux_sym_3757
  have aux_sym_5215 : distNnrealDef_6 := s.aux_sym_5215 aux_sym_5244 aux_sym_8450 aux_sym_3757
  have aux_sym_6864 : integralComplexNormDef_6 := s.aux_sym_6864
  have aux_sym_4432 : integralComplexNormDef := s.aux_sym_4432 aux_sym_5244 aux_sym_6864
  have aux_sym_558 : measureIntegralComplexDef_2 := s.aux_sym_558 aux_sym_1723 aux_sym_3757
  have aux_sym_3109 : complexDerivEventuallyDef_4 := s.aux_sym_3109 aux_sym_5244 aux_sym_4432 aux_sym_558
  have aux_sym_9314 : complexDerivCompactDef_2 := s.aux_sym_9314 aux_sym_5244 aux_sym_3109
  have aux_sym_2904 : complexDerivNormDef_11 := s.aux_sym_2904 aux_sym_5244 aux_sym_1723 aux_sym_3757 aux_sym_9314
  have aux_sym_9558 : complexDistNormDef_12 := s.aux_sym_9558 aux_sym_5244 aux_sym_8450
  have aux_sym_3381 : sum_aux_7 := s.aux_sym_3381 aux_sym_5244
  have aux_sym_7895 : complexDerivDistDef_2 := s.aux_sym_7895 aux_sym_5244 aux_sym_1723 aux_sym_10536 aux_sym_3381 aux_sym_2904 aux_sym_9558
  have aux_sym_8104 : measureEventuallyNhdsDef := s.aux_sym_8104
  have aux_sym_3859 : distDef_11 := s.aux_sym_3859 aux_sym_5244 aux_sym_1723 aux_sym_10536 aux_sym_3757 aux_sym_7860 aux_sym_4693
    aux_sym_10813 aux_sym_5215 aux_sym_7895 aux_sym_8104
  have aux_sym_7277 : distDef_21 := s.aux_sym_7277
  have aux_sym_4316 : AuxNs5779 := s.aux_sym_4316
  have aux_sym_456 : complexDef_281 := s.aux_sym_456 aux_sym_5244
  have aux_sym_9122 : complexDistNormDef_13 := s.aux_sym_9122 aux_sym_5244 aux_sym_1723 aux_sym_10536 aux_sym_2904 aux_sym_4316
    aux_sym_456
  have aux_sym_4562 : mvpolyPolyComplexDef_7 := s.aux_sym_4562 aux_sym_1723 aux_sym_4316
  have aux_sym_5870 : complexEventuallyFilterDef_4 := s.aux_sym_5870 aux_sym_4693 aux_sym_3859 aux_sym_7277 aux_sym_4316
    aux_sym_9122
  have pointwise : mvpolyEvalDef_2 := s.pointwise aux_sym_1723 aux_sym_4316
  have aux_sym_8483 : mvpolyPolyLinIndepDef_2 := s.aux_sym_8483 aux_sym_5870 pointwise aux_sym_4562
  have aux_sym_2573 : complexDef_582 := s.aux_sym_2573
  have aux_sym_7485 : AuxNs4333 := s.aux_sym_7485 aux_sym_5244 aux_sym_3381 aux_sym_2573
  have aux_sym_6879 : aux_decl_748 := s.aux_sym_6879 aux_sym_5244 aux_sym_8450 aux_sym_3381 aux_sym_2573
  have aux_sym_462 : integrableIntegralComplexDef := s.aux_sym_462
  have aux_sym_6352 : integralComplexDerivDef := s.aux_sym_6352 aux_sym_3381 aux_sym_6879
  have aux_sym_8148 : complexDistDef_26 := s.aux_sym_8148
  have idempotent : matrixComplexDistDef := s.idempotent
  have aux_sym_1693 : complexDistDef_13 := s.aux_sym_1693 aux_sym_2573 aux_sym_8148 idempotent
  have aux_sym_9671 : auxDef_12613 := s.aux_sym_9671 aux_sym_1723 aux_sym_3381 aux_sym_2573 aux_sym_6879 aux_sym_462 aux_sym_6352
    aux_sym_1693
  have regular : AuxNs315 := s.regular aux_sym_3381 aux_sym_462 aux_sym_6352
  have aux_sym_3643 : complexDistDef_6 := s.aux_sym_3643
  have aux_sym_6149 : AuxNs5704 := s.aux_sym_6149
  have aux_sym_9968 : auxDef_5648 := s.aux_sym_9968 aux_sym_8450 aux_sym_2573 aux_sym_3643
  have aux_sym_8838 : complexEventuallyNhdsDef_28 := s.aux_sym_8838 aux_sym_3381 aux_sym_2573 aux_sym_6879
  have aux_sym_2098 : AuxNs5881 := s.aux_sym_2098 aux_sym_3381 aux_sym_2573 aux_sym_6879
  have aux_sym_6303 : matrixComplexAnalyticDef := s.aux_sym_6303 aux_sym_5244 aux_sym_3381
  have aux_sym_7280 : sumDef_187 := s.aux_sym_7280 aux_sym_5244 aux_sym_8450 aux_sym_3381 aux_sym_2573 aux_sym_6879 aux_sym_6149 aux_sym_2098
    aux_sym_6303
  have aux_sym_7565 : AuxStruct121 := s.aux_sym_7565 aux_sym_2573
  have families : complexDistDef_7 := s.families aux_sym_2573 aux_sym_7565
  have aux_sym_1910 : eventuallyNhdsDef_4 := s.aux_sym_1910 aux_sym_8450 aux_sym_3381 aux_sym_2573 aux_sym_6879
    aux_sym_7565
  have aux_sym_8276 : integralComplexDerivDef_8 := s.aux_sym_8276
  have aux_sym_10498 : integralComplexDerivDef_7 := s.aux_sym_10498 aux_sym_5244 aux_sym_8450 aux_sym_3381 aux_sym_3643
  have aux_sym_1084 : auxDef_1333 := s.aux_sym_1084 aux_sym_5244 aux_sym_8450 aux_sym_3381 aux_sym_2573 aux_sym_6879
    aux_sym_9968 aux_sym_7280 families aux_sym_1910 aux_sym_8276 aux_sym_10498
  have aux_sym_8815 : auxDef_9870 := s.aux_sym_8815 aux_sym_3381 aux_sym_6352 aux_sym_1693 aux_sym_9671 regular aux_sym_1084
  have aux_sym_9463 : derivDef_8 := s.aux_sym_9463 aux_sym_5244 aux_sym_3381 aux_sym_2573
  have aux_sym_6441 : auxDef_2125 := s.aux_sym_6441 aux_sym_5244 aux_sym_3381 aux_sym_2573 aux_sym_6879 aux_sym_8838 aux_sym_9463
  have aux_sym_5269 : eventuallyNhdsDef_2 := s.aux_sym_5269 aux_sym_5244 aux_sym_3381 aux_sym_2573 aux_sym_6879 aux_sym_8838 aux_sym_6441
  have extend : AuxNs289 := s.extend
  have aux_sym_10345 : complexEventuallyNhdsDef_23 := s.aux_sym_10345 aux_sym_5244 aux_sym_3381 aux_sym_2573 aux_sym_6879 aux_sym_8838 aux_sym_5269
    extend
  have aux_sym_2806 : AuxNs3700 := s.aux_sym_2806 aux_sym_5244 aux_sym_1723 aux_sym_3381 aux_sym_3643
  have aux_sym_3224 : AuxNs2259 := s.aux_sym_3224 aux_sym_3381 aux_sym_2806
  have aux_sym_2074 : mvpolyComplexNormDef_8 := s.aux_sym_2074 aux_sym_5244 aux_sym_8450 aux_sym_3381 aux_sym_2573
  have aux_sym_1623 : mvpolyComplexEventuallyDef_11 := s.aux_sym_1623 aux_sym_1723 aux_sym_3381 aux_sym_4316 aux_sym_7485 aux_sym_8838
    aux_sym_8815 aux_sym_10345
  have aux_sym_1675 : mvpolyComplexEventuallyDef_12 := s.aux_sym_1675 aux_sym_3381 aux_sym_2573
  have aux_sym_4353 : schemeDef_126 := s.aux_sym_4353
  have aux_sym_3090 : idealDef_52 := s.aux_sym_3090
  have aux_sym_5216 : schemeSheafDef_20 := s.aux_sym_5216 aux_sym_3090
  have aux_sym_7645 : AuxNs4412 := s.aux_sym_7645 aux_sym_4353 aux_sym_5216
  have aux_sym_7986 : complexDef_77 := s.aux_sym_7986
  have birational : AuxNs164 := s.birational
  have aux_sym_5028 : AuxNs2882 := s.aux_sym_5028
  have aux_sym_10614 : derivationDef_92 := s.aux_sym_10614 aux_sym_5028
  have aux_sym_921 : derivationDef_21 := s.aux_sym_921
  have aux_sym_10244 : mvpolyPolyCoeffDef_24 := s.aux_sym_10244
  have aux_sym_8731 : linIndepDef_3 := s.aux_sym_8731 aux_sym_10244
  have aux_sym_10591 : auxDef_868 := s.aux_sym_10591
  have aux_sym_8161 : derivationMvpolyPolyDef_3 := s.aux_sym_8161
  have aux_sym_1015 : mvpolyPolyComplexDef_46 := s.aux_sym_1015 aux_sym_4316
  have aux_sym_7443 : algHomComplexNormDef := s.aux_sym_7443
  have aux_sym_6648 : mvpolyPolyLinIndepDef_3 := s.aux_sym_6648 aux_sym_7443
  have aux_sym_2673 : derivationMvpolyComplexDef := s.aux_sym_2673 aux_sym_3381 aux_sym_4316 aux_sym_10591 aux_sym_8161
    aux_sym_1015
  have aux_sym_2219 : mvpolyComplexEvalDef_2 := s.aux_sym_2219 aux_sym_1015 aux_sym_2074
  have aux_sym_7831 : AuxNs279 := s.aux_sym_7831 aux_sym_6648
  have aux_sym_7807 : mvpolyComplexEventuallyDef_10 := s.aux_sym_7807 aux_sym_10614 aux_sym_921
    aux_sym_8731 aux_sym_2673 aux_sym_2219 aux_sym_7831 aux_sym_1623 aux_sym_8483
  have aux_sym_785 : complexDef_145 := s.aux_sym_785 h_step_33984 aux_sym_7645
    aux_sym_7986 birational aux_sym_3224 aux_sym_7807
  have aux_sym_6796 : mvpolyComplexAevalDef_3 := s.aux_sym_6796 h_step_33984 aux_sym_7645 aux_sym_7986
    birational aux_sym_1675 aux_sym_7807
  exact ⟨aux_sym_785, aux_sym_6796⟩

end aux_sym_5167.AuxNs5459
