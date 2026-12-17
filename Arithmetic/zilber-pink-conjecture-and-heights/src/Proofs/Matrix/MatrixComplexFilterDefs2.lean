import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs8
import Proofs.MvPolynomial.MvpolyMatrixDetLe35
import Proofs.MvPolynomial.MvpolyMatrixDet213
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure AuxNs5479 : Prop where
  aux_sym_4320 : auxDef_633
  aux_sym_802 : auxDef_2598
  aux_sym_796 : auxDef_3149
  aux_sym_6172 : auxDef_9436
  aux_sym_4534 : auxDef_2519
  aux_sym_2942 : auxDef_12771
  aux_sym_2352 : auxDef_7925
  aux_sym_8532 : auxDef_12559
  hHT : auxDef_3133
  aux_sym_1885 : auxDef_13321
  aux_sym_8274 : auxDef_2349
  aux_sym_10652 : auxDef_8898
  aux_sym_8201 : auxDef_13231
  aux_sym_9441 : auxDef_5119
  aux_sym_10134 : auxDef_12165
  aux_sym_8237 : aux_sym_9716
  aux_sym_3451 : auxDef_5993
  aux_sym_9619 : auxDef_11418
  aux_sym_6679 : aux_sym_3376
  aux_sym_3257 : auxDef_1518
  aux_sym_950 : auxDef_4484
  aux_sym_8156 : auxDef_6469
  aux_sym_5546 : submoduleLinearMapDef_7
  hD0 : auxDef_5796
  aux_sym_1991 : auxDef_13652
  aux_sym_6200 : auxDef_11158
  aux_sym_1117 : auxDef_4418
  aux_sym_8933 : auxDef_10026
  aux_sym_4620 : auxDef_4088
  aux_sym_9051 : aux_decl_756
  aux_sym_1695 : auxDef_5144
  aux_sym_5839 : auxDef_7363
  aux_sym_9736 : auxDef_11598
  aux_sym_1221 : auxDef_2999
  aux_sym_790 : auxDef_6077
  aux_sym_5517 : auxDef_4417
  aux_sym_6567 : auxDef_5495
  aux_sym_3397 : auxDef_8386
  aux_sym_9342 : auxDef_10474
  aux_sym_2546 : auxDef_2863
  aux_sym_4190 : auxDef_6170
  aux_sym_4192 : auxDef_10137
  aux_sym_7697 : auxDef_6890
  aux_sym_4587 : auxDef_12948
  aux_sym_3565 : auxDef_3709
  aux_sym_2663 : auxDef_692
  aux_sym_1198 : convexComplexDef
  aux_sym_2683 : mvpolyIdealComplexDef_47
  aux_sym_8470 : auxDef_3056
  aux_sym_8203 : auxDef_5327
  aux_sym_1007 : auxDef_13496
  aux_sym_4455 : auxDef_1841
  aux_sym_8486 : auxDef_8724
  aux_sym_609 : auxDef_5422
  aux_sym_8273 : auxDef_8761
  aux_sym_6324 : auxDef_6632
  aux_sym_6820 : complexOptionDef_9
  aux_sym_5724 : complexDef_17
  aux_sym_10100 : auxDef_3306
  aux_sym_8222 : auxDef_3624
  aux_sym_1953 : mvpolyComplexDef_6
  aux_sym_5983 : complexDef_104
  aux_sym_1206 : auxDef_6420
  aux_sym_8213 : subfieldComplexDef_9
  aux_sym_10899 : auxDef_10604
  aux_sym_1655 : auxDef_3672
  aux_sym_7153 : auxDef_5173
  aux_sym_7253 : auxDef_5453
  aux_sym_7286 : auxDef_10593
  aux_sym_9649 : auxDef_13154
  aux_sym_8514 : detFinrankSubmoduleDef
  aux_sym_7390 : auxDef_4320
structure Ext : Prop where
  fld_2553 : complexAnalyticDef_5
  fld_1353 : mvpolySubgroupComplexDef_14
  aux_sym_9870 : auxDef_1825
  aux_sym_9118 : auxDef_14008
  hK2 : AuxNs452
  fld_2787 : mvpolyComplexEvalDef_10
  fld_696 : complexDerivNormDef_19
  hJ1 : aux_sym_6704
  hJ2 : aux_sym_2033
  aux_sym_9446 : aux_sym_8014
  aux_sym_8118 : aux_sym_4540
  aux_sym_10873 : aux_sym_5891
  aux_sym_3777 : aux_sym_9513
  fld_351 : auxDef_14145
  aux_sym_2065 : aux_sym_10644
  fld_150 : auxDef_7665
  fld_903 : auxDef_7933
  aux_sym_6234 : auxDef_10251
  aux_sym_5044 : aux_sym_9078.aux_sym_5475.aux_sym_8971
  fld_1314 : mvpolySubgroupComplexDef_18
  aux_sym_1008 : auxDef_11792
  fld_164 : auxDef_12460
  hL2 : AuxNs459
  fld_558 : auxDef_13014
  aux_sym_9280 : aux_sym_11004
  aux_sym_8447 : auxDef_11251
  fld_664 : auxDef_8349
  fld_2166 : finrankComplexDef_5
  fld_2564 : auxDef_11167
  aux_sym_7299 : aux_sym_6390
  aux_sym_9456 : aux_sym_10759
  fld : aux_sym_9078.aux_sym_2246
  aux_sym_6804 : aux_sym_3759
  aux_sym_3885 : aux_sym_3740
  aux_sym_9303 : AuxNs382
  fld_704 : aux_sym_2832.aux_sym_10729
  fld_1691 : finrankComplexIInfDef
  aux_sym_9596 : aux_sym_7922
  aux_sym_7773 : aux_sym_5538
  fld_1932 : aux_sym_9078.aux_sym_10
  fld_844 : complexFinsetDef_20
  aux_sym_9013 : mvpolyPolyComplexDef_3
  aux_sym_10307 : complexAnalyticDerivDef_5
  fld_2248 : aux_sym_9078.aux_sym_5475.AuxNs335
  aux_sym_2568 : aux_sym_5369
  aux_sym_4641 : aux_sym_4354
  aux_sym_9959 : aux_sym_10335
  aux_sym_5275 : auxDef_11671
  aux_sym_4777 : matrixComplexAnalyticDef_3
  aux_sym_682 : auxDef_8528
  aux_sym_7013 : auxDef_6462
  fld_2855 : detComplexDerivDef_6
  aux_sym_2373 : mvpolyIdealComplexDef_48
  fld_134 : auxDef_1748
  aux_sym_721 : complexDef_634
  fld_753 : aux_sym_9078.aux_sym_5475.auxDef_11752
  aux_sym_4104 : aux_sym_7296
  fld_1162 : aux_sym_9078.aux_sym_5475.AuxNs475
  hN1 : aux_sym_10678
  aux_sym_5204 : aux_sym_5841
  fld_737 : complexDef_286
  fld_1511 : complexDef_340
  fld_1242 : complexDerivDef_4
  aux_sym_8366 : aux_sym_10289
  fld_2708 : aux_sym_9078.aux_sym_5475.aux_sym_10729
  aux_sym_3225 : complexDef_538
  aux_sym_7324 : complexSumDef_40
  fld_256 : auxDef_2417
  aux_sym_6735 : aux_sym_4995
  aux_sym_10908 : complexDef_319
  fld_1101 : aux_sym_9078.aux_sym_5475.AuxNs195
  aux_sym_9796 : aux_sym_7669
  fld_2917 : complexEventuallyNhdsDef_8
  fld_2307 : auxDef_1437

theorem aux_lem_1904 (r : AuxNs5479) (e : Ext) : (complexDef_390 ∧ complexDistDef_20 ∧ complexSumDef_7 ∧ auxDef_2462) ∧ mvpolyComplexDef_3 ∧ auxDef_2834 ∧ auxDef_13858 :=
  have aux_sym_5724 : complexDef_17 := r.aux_sym_5724
  have aux_sym_2683 : mvpolyIdealComplexDef_47 := r.aux_sym_2683
  have aux_sym_8470 : auxDef_63 := r.aux_sym_8470 e.aux_sym_9446 e.fld_704
  have aux_sym_1198 : convexComplexDef := r.aux_sym_1198
  have aux_sym_8203 : complexDerivOptionDef := r.aux_sym_8203 e.hL2 e.fld_164 e.fld_558 e.aux_sym_8447 e.fld_1691 e.fld_2553 e.aux_sym_9596 e.aux_sym_7773 aux_sym_1198 aux_sym_2683 aux_sym_8470
  have aux_sym_2663 : auxDef_692 := r.aux_sym_2663
  have aux_sym_4320 : mvpolySubgroupComplexDef_21 := r.aux_sym_4320 e.fld_2553 e.fld_1353
  have aux_sym_796 : auxDef_4220 := r.aux_sym_796 e.fld_2787
  have aux_sym_6172 : mvpolySubgroupComplexDef_11 := r.aux_sym_6172 e.fld_2553 e.fld_2787 aux_sym_4320 aux_sym_796
  have aux_sym_8486 : complexDerivDef_11 := r.aux_sym_8486 e.fld_844 e.aux_sym_9013 e.aux_sym_10307 e.fld_2248 e.aux_sym_2568 e.aux_sym_4641 e.aux_sym_9959 aux_sym_2663 aux_sym_6172
  have aux_sym_6820 : complexOptionDef_9 := r.aux_sym_6820
  have aux_sym_8222 : auxDef_9550 := r.aux_sym_8222 e.aux_sym_2373 e.aux_sym_10307 e.aux_sym_4641
  have aux_sym_10447 : complexDef_390 := aux_lem_17930 e.aux_sym_9596 e.aux_sym_6804 aux_sym_5724 aux_sym_2683 aux_sym_8470 aux_sym_8203 aux_sym_8486 aux_sym_6820 aux_sym_8222
  have aux_sym_5839 : auxDef_3621 := r.aux_sym_5839 e.aux_sym_8118 e.aux_sym_3777
  have aux_sym_5517 : complexDef_459 := r.aux_sym_5517 e.aux_sym_9446 e.aux_sym_9118 e.aux_sym_8447 aux_sym_5839
  have aux_sym_1007 : normDef_12 := r.aux_sym_1007 e.fld_1932 e.hJ2 e.fld_2553
  have aux_sym_2942 : complexNormDef_22 := r.aux_sym_2942 e.hJ1 e.hJ2 e.aux_sym_9446 e.fld_696
  have aux_sym_4455 : auxDef_10099 := r.aux_sym_4455 e.fld_558 aux_sym_2942
  have aux_sym_609 : subalgebraComplexDerivDef_3 := r.aux_sym_609 e.fld_704 aux_sym_1198 aux_sym_8470 aux_sym_1007 aux_sym_4455 aux_sym_8486
  have aux_sym_8273 : auxDef_802 := r.aux_sym_8273 e.aux_sym_5275 e.aux_sym_4777 e.aux_sym_682 e.aux_sym_7013
  have aux_sym_6324 : aux_sym_6474 := r.aux_sym_6324 e.hL2 e.fld_164 e.fld_558 e.fld_2553 e.fld_2855 e.fld_704 e.aux_sym_9596 aux_sym_8470 aux_sym_8273
  have h_step_5972 : detComplexDerivDef_10 := aux_lem_6087 e.fld_2553 e.fld_2855 e.aux_sym_6804
  have aux_sym_10100 : complexDef_612 := r.aux_sym_10100 e.aux_sym_6804 aux_sym_6820
  have h_step_38610 : auxDef_7488 := aux_lem_11594 e.fld_134 e.fld_704 e.aux_sym_9596 e.aux_sym_721 aux_sym_8470 aux_sym_8203 aux_sym_609 aux_sym_8273 aux_sym_6324 h_step_5972 aux_sym_10100 aux_sym_8222
  have aux_sym_1953 : mvpolyComplexDef_6 := r.aux_sym_1953
  have aux_sym_8532 : aux_sym_10866 := r.aux_sym_8532 e.aux_sym_8118 e.hJ1 e.aux_sym_9446 e.aux_sym_10873
  have hHT : aux_sym_6091 := r.hHT e.aux_sym_9446
  have aux_sym_9441 : mvpolySubmoduleSubgroupDef := r.aux_sym_9441 aux_sym_8532 hHT e.aux_sym_2065
  have aux_sym_10134 : auxDef_1119 := r.aux_sym_10134 e.fld_150 aux_sym_8532 hHT e.fld_903 aux_sym_9441
  have aux_sym_9619 : mvpolySubgroupComplexDef_19 := r.aux_sym_9619 e.hJ1 e.aux_sym_9446 e.aux_sym_6234 e.aux_sym_5044 e.fld_1314
  have aux_sym_9736 : auxDef_11598 := r.aux_sym_9736
  have aux_sym_1221 : mvpolyComplexDef_17 := r.aux_sym_1221 e.hL2 e.fld_164 e.fld_558 e.fld_2553 aux_sym_2942 aux_sym_5839 aux_sym_9736
  have aux_sym_1885 : auxDef_380 := r.aux_sym_1885 aux_sym_8532 hHT
  have aux_sym_8274 : aux_sym_10454 := r.aux_sym_8274 e.aux_sym_9118
  have aux_sym_10652 : aux_sym_8373 := r.aux_sym_10652 e.aux_sym_8118 e.aux_sym_3777 e.aux_sym_9446 e.fld_351 e.aux_sym_2065 aux_sym_8274
  have aux_sym_8201 : auxDef_8634 := r.aux_sym_8201 hHT aux_sym_1885 aux_sym_10652
  have aux_sym_6679 : aux_sym_3376 := r.aux_sym_6679
  have aux_sym_5546 : submoduleLinearMapDef_7 := r.aux_sym_5546
  have aux_sym_3257 : auxDef_5882 := r.aux_sym_3257 e.hJ1 aux_sym_2942
  have aux_sym_802 : mvpolySubgroupComplexDef_22 := r.aux_sym_802 e.aux_sym_9870 e.aux_sym_9118 e.hK2 aux_sym_4320
  have aux_sym_2352 : aux_sym_6415 := r.aux_sym_2352 e.aux_sym_8118
  have aux_sym_950 : linearMapDef_88 := r.aux_sym_950 aux_sym_8532 hHT aux_sym_10652
  have aux_sym_8156 : auxDef_11283 := r.aux_sym_8156 e.aux_sym_8118 e.hJ1 e.aux_sym_9446 e.aux_sym_10873 aux_sym_802 aux_sym_2352 aux_sym_8274 aux_sym_950
  have aux_sym_8237 : aux_sym_9716 := r.aux_sym_8237
  have hD0 : aux_sym_1531 := r.hD0 aux_sym_8237 aux_sym_8201 aux_sym_5546 aux_sym_3257 aux_sym_8156
  have aux_sym_1991 : submoduleDef_74 := r.aux_sym_1991 aux_sym_8274 aux_sym_10134
  have aux_sym_6200 : aux_sym_4170 := r.aux_sym_6200 aux_sym_8201 aux_sym_6679 aux_sym_5546 aux_sym_3257 aux_sym_8156 hD0 aux_sym_1991
  have aux_sym_4534 : complexDerivDef_32 := r.aux_sym_4534 e.fld_696
  have aux_sym_1117 : linearMapDef_68 := r.aux_sym_1117 e.hJ1 aux_sym_10134 aux_sym_950
  have aux_sym_8933 : auxDef_12978 := r.aux_sym_8933 e.aux_sym_8118 e.hJ1 e.aux_sym_9446 aux_sym_2942 aux_sym_802 aux_sym_4534 aux_sym_8274 aux_sym_10134 aux_sym_1117
  have aux_sym_4620 : aux_sym_10278 := r.aux_sym_4620 aux_sym_8201 aux_sym_10134 aux_sym_6679 aux_sym_3257 aux_sym_8933
  have aux_sym_3451 : submoduleSumDef_3 := r.aux_sym_3451 aux_sym_8237
  have aux_sym_9051 : auxDef_13858 := r.aux_sym_9051 aux_sym_8237 aux_sym_3451
  have aux_sym_1695 : auxDef_5261 := r.aux_sym_1695 e.aux_sym_1008 e.fld_164 aux_sym_8237 aux_sym_9051
  have h_step_24776 : mvpolyComplexDef_3 := aux_lem_11098 e.hL2 e.aux_sym_9280 e.aux_sym_1008 e.fld_164 e.fld_558 e.aux_sym_8447 e.fld_664 e.fld_2166 e.fld_2553 e.fld_2564 e.fld_1314 aux_sym_10134 aux_sym_9619 aux_sym_1221 aux_sym_6200 aux_sym_4620 aux_sym_1695
  have aux_sym_3397 : auxDef_10392 := r.aux_sym_3397 e.hL2 e.aux_sym_9456 e.aux_sym_9280 e.fld e.fld_164 e.fld_558
  have aux_sym_9342 : mvpolyMatrixDetDef_18 := r.aux_sym_9342 e.aux_sym_8118 e.aux_sym_6804 e.aux_sym_9118 aux_sym_6172
  have aux_sym_2546 : subgroupComplexDef_9 := r.aux_sym_2546 e.aux_sym_7299 e.aux_sym_3885 e.fld_164
  have aux_sym_4190 : submoduleComplexEventuallyDef := r.aux_sym_4190 e.aux_sym_8118 e.aux_sym_3777 e.aux_sym_1008
  have aux_sym_4192 : auxDef_11408 := r.aux_sym_4192 e.aux_sym_9303 e.aux_sym_3885
  have aux_sym_7697 : complexDef_16 := r.aux_sym_7697 e.aux_sym_7299 e.aux_sym_3885
  have aux_sym_4587 : auxDef_12923 := r.aux_sym_4587 e.aux_sym_1008 e.aux_sym_8447 e.fld_2166 aux_sym_4192 aux_sym_7697
  have aux_sym_3565 : auxDef_6280 := r.aux_sym_3565 e.aux_sym_1008 e.fld_164 e.aux_sym_8447 e.fld_664 aux_sym_4587
  have h_step_55378 : auxDef_11421 := aux_lem_1766 e.aux_sym_8118 e.fld_2248 e.fld_753 e.aux_sym_4104 e.fld_1162 aux_sym_1953 aux_sym_2663 h_step_24776 aux_sym_3397 aux_sym_9342 aux_sym_2546 aux_sym_4190 aux_sym_3565
  have aux_sym_3832 : complexDistDef_20 := aux_lem_27386 e.hN1 e.aux_sym_5204 e.fld_737 e.fld_1511 e.fld_1242 e.aux_sym_8366 e.fld_2708 e.aux_sym_3225 e.aux_sym_7324 e.fld_256 aux_sym_5517 h_step_38610 h_step_55378
  have h_step_42449 : mvpolyIdealSubgroupDef := aux_lem_19376 e.fld_844 e.aux_sym_9013 e.fld_2248 e.fld_753 e.aux_sym_9118 e.aux_sym_2568 e.aux_sym_9959 e.aux_sym_6735
  have aux_sym_790 : auxDef_2834 := r.aux_sym_790 e.hL2 e.aux_sym_7299 e.aux_sym_9280 e.aux_sym_1008 e.fld_164 e.aux_sym_8447 e.fld_664 e.fld_2166
  have aux_sym_5454 : complexSumDef_7 := aux_lem_18240 e.fld_134 e.fld_1691 e.aux_sym_9596 e.aux_sym_7773 e.fld_2553 aux_sym_2683 aux_sym_8203 aux_sym_2663 h_step_42449 h_step_24776 aux_sym_790
  have aux_sym_6567 : auxDef_12293 := r.aux_sym_6567 e.aux_sym_9446 e.aux_sym_8447 aux_sym_5839
  have aux_sym_5983 : complexDef_104 := r.aux_sym_5983
  have aux_sym_1206 : aux_sym_6374 := r.aux_sym_1206 aux_sym_5983
  have aux_sym_8213 : subfieldComplexDef_9 := r.aux_sym_8213
  have aux_sym_10899 : mvpolyPolySubfieldDef_2 := r.aux_sym_10899 e.aux_sym_10307
  have aux_sym_7153 : matrixSubfieldComplexDef := r.aux_sym_7153 aux_sym_1206
  have aux_sym_7253 : aux_sym_5599 := r.aux_sym_7253 aux_sym_1206
  have aux_sym_7286 : auxDef_191 := r.aux_sym_7286 e.aux_sym_8118 aux_sym_1206 aux_sym_7253
  have aux_sym_9649 : complexDef_407 := r.aux_sym_9649 e.aux_sym_8118 e.aux_sym_3777 e.aux_sym_6804 e.aux_sym_10908
  have aux_sym_8514 : detFinrankSubmoduleDef := r.aux_sym_8514
  have aux_sym_1655 : complexAnalyticDerivDef_11 := r.aux_sym_1655 e.fld_2553 e.aux_sym_10307
  have aux_sym_7390 : derivationMvpolyDetDef_3 := r.aux_sym_7390 e.aux_sym_8118 e.aux_sym_3777 e.fld_1101 e.aux_sym_9796 e.aux_sym_3225 aux_sym_5983 aux_sym_1206 aux_sym_1655
  have aux_sym_1078 : auxDef_2462 := aux_lem_18297 e.hL2 e.aux_sym_9280 e.fld_164 e.fld_1691 e.fld_664 e.fld_256 e.fld_2917 e.fld_2307 e.fld_134 e.aux_sym_9596 e.aux_sym_6804 aux_sym_5517 aux_sym_6567 aux_sym_790 h_step_38610 h_step_55378 aux_sym_1206 aux_sym_8213 aux_sym_10899 aux_sym_7153 aux_sym_7286 aux_sym_9649 aux_sym_8514 aux_sym_7390
  ⟨⟨aux_sym_10447, aux_sym_3832, aux_sym_5454, aux_sym_1078⟩, h_step_24776, aux_sym_790, aux_sym_9051⟩

end aux_sym_2832.aux_sym_5475
