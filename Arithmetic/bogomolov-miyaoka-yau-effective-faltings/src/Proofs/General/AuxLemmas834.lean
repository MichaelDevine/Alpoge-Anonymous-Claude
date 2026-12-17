import Proofs.General.AuxLemmas965
import Proofs.General.AuxModule60
import Proofs.Measure.MeasureIntermediateFieldValuationDefs

namespace aux_sym_5167.AuxNs6225.AuxStruct276

open AuxNs6291

theorem ad : ValuationNormNnrealStruct := aux_lem_9708 aux_lem_20052
theorem aux_sym_8744 : aux_decl_563 := ⟨aux_lem_20052, ad, (AuxNs6813.done aux_lem_20052 ad).2.2⟩
theorem lo : AuxNs3464 := aux_sym_141.done aux_sym_8744
theorem aux_sym_6762 : aux_decl_748 := (AuxNs6143.done aux_sym_8744 lo).1
theorem aux_sym_79 : auxDef_126 ∧ AuxNs6662 ∧ auxDef_10442 ∧ auxDef_13941 :=
  AuxNs253.done aux_lem_20052 ad aux_lem_220.model aux_lem_220.aux_sym_4531 aux_lem_220.fld_842 aux_lem_220.aux_sym_6983 aux_lem_220.nodal aux_lem_220.aux_sym_940
theorem aux_lem_20889 : AuxNs6813.auxDef_8169 :=
  AuxNs6813.aux_lem_9864 ad
theorem aux_lem_1082 : AuxNs6813.valuationAlgHomNnrealDef_16 :=
  AuxNs6813.aux_lem_19168
theorem aux_lem_13338 : AuxNs6813.valuationNnrealDef_22 :=
  AuxNs6813.aux_lem_22347
theorem aux_lem_26927 : AuxNs6813.valuationPolyNnrealDef_2 :=
  AuxNs6813.aux_lem_8386 aux_lem_13338
theorem aux_lem_17450 : AuxNs6813.valuationAlgHomNnrealDef_4 :=
  AuxNs6813.aux_lem_28018
theorem aux_lem_13500 : AuxNs6813.valuationAlgHomNnrealDef_7 :=
  AuxNs6813.aux_lem_26029 aux_lem_13338 aux_lem_26927 aux_lem_17450
theorem aux_lem_6000 : AuxNs6813.aux_sym_49 :=
  AuxNs6813.aux_lem_11854 aux_lem_13338
theorem aux_lem_12183 : AuxNs6813.valuationNnrealDef_7 :=
  AuxNs6813.aux_lem_17238 aux_lem_13338
theorem aux_lem_4189 : AuxNs6813.valuationAlgHomNnrealDef_20 :=
  AuxNs6813.aux_lem_21132
theorem aux_lem_19211 : AuxNs6813.valuationAlgHomNnrealDef_25 :=
  AuxNs6813.aux_lem_15387 aux_lem_4189 aux_lem_17450 aux_lem_6000
theorem aux_lem_7402 : AuxNs6813.valuationNnrealDef_16 :=
  AuxNs6813.aux_lem_14661 aux_lem_12183 aux_lem_4189 aux_lem_13500 aux_lem_19211
theorem aux_lem_5378 : AuxNs6813.valuationAlgHomNnrealDef_21 :=
  AuxNs6813.aux_lem_21521 aux_lem_6000
theorem aux_lem_5846 : AuxNs6813.galoisValuationSubmoduleDef :=
  AuxNs6813.aux_lem_32140 aux_lem_5378
theorem aux_lem_5587 : AuxNs6813.valuationSubmoduleAlgHomDef_3 :=
  AuxNs6813.aux_lem_29981 ad aux_lem_4189 aux_lem_17450 aux_lem_19211 aux_lem_5846
theorem aux_lem_4298 : AuxNs6813.valuationSubmoduleAlgHomDef_2 :=
  AuxNs6813.aux_lem_13905 aux_lem_13500 aux_lem_5587
theorem aux_lem_11455 : AuxNs6813.valuationTraceLinearMapDef :=
  AuxNs6813.aux_lem_27355 aux_lem_26927 aux_lem_4298 aux_lem_13500
theorem aux_lem_12946 : AuxNs6813.valuationPolyNnrealDef_4 :=
  AuxNs6813.aux_lem_9674 aux_lem_26927 aux_lem_11455 aux_lem_13500
theorem aux_lem_29438 : AuxNs6813.valuationDerivationAlgHomDef_4 :=
  AuxNs6813.aux_lem_29406 aux_lem_13338 aux_lem_26927
theorem aux_lem_10561 : AuxNs6813.aux_sym_1806 :=
  AuxNs6813.aux_lem_19729 aux_lem_26927 aux_lem_13500 aux_lem_6000 aux_lem_7402 aux_lem_4298 aux_lem_12946 aux_lem_29438
theorem aux_lem_14173 : AuxNs6813.auxDef_10701 :=
  AuxNs6813.aux_lem_29252 aux_lem_20052 aux_lem_13338 aux_lem_1082 aux_lem_13500
theorem aux_lem_6199 : AuxNs6813.valuationSubmoduleNnrealDef_6 :=
  AuxNs6813.aux_lem_9760 ad aux_lem_13338 aux_lem_26927 aux_lem_4298
theorem aux_lem_16238 : AuxNs6813.aux_sym_388 :=
  AuxNs6813.aux_lem_25108 aux_lem_20052 aux_lem_1082 aux_lem_10561
theorem aux_lem_23703 : AuxNs6813.valuationSubmoduleNnrealDef_5 :=
  AuxNs6813.aux_lem_16050 aux_lem_20052 aux_lem_1082 aux_lem_26927 aux_lem_13500 aux_lem_6000 aux_lem_7402 aux_lem_6199 aux_lem_16238
theorem aux_lem_18864 : AuxNs6813.submoduleFinsetDef_12 :=
  AuxNs6813.aux_lem_5086 ad aux_lem_23703 aux_lem_14173
theorem aux_lem_9812 : AuxNs6813.polyAevalSumDef :=
  AuxNs6813.aux_lem_17183 aux_lem_20052 aux_lem_13338 aux_lem_1082 aux_lem_26927 aux_lem_11455
theorem aux_lem_8838 : AuxNs6813.valuationAlgHomNnrealDef_22 :=
  AuxNs6813.aux_lem_705 aux_lem_20052 aux_lem_13338 aux_lem_14173 aux_lem_9812
theorem aux_lem_723 : AuxNs6813.auxDef_5440 :=
  AuxNs6813.aux_lem_16778 aux_lem_20052 aux_lem_13338 aux_lem_1082 aux_lem_14173 aux_lem_8838
theorem aux_lem_21668 : AuxNs6813.normProdDef :=
  AuxNs6813.aux_lem_22527
theorem aux_lem_28553 : AuxNs6813.polyMatrixDetDef :=
  AuxNs6813.aux_lem_19699 aux_lem_21668
theorem aux_lem_793 : AuxNs6813.auxDef_10955 :=
  AuxNs6813.aux_lem_12678 aux_lem_20052 aux_lem_13338 aux_lem_1082 aux_lem_26927 aux_lem_6000 aux_lem_4298 aux_lem_14173
theorem aux_lem_25528 : AuxNs6813.polyNormAevalDef :=
  AuxNs6813.aux_lem_17210 aux_lem_13338 aux_lem_26927 aux_lem_14173 aux_lem_28553 aux_lem_793
theorem aux_lem_5540 : AuxNs6813.polyAlgHomNormDef :=
  AuxNs6813.aux_lem_15560 aux_lem_20052
theorem aux_lem_5721 : AuxNs6813.valuationPolyAlgHomDef :=
  AuxNs6813.aux_lem_7080 aux_lem_13338
theorem aux_lem_8717 : AuxNs6813.aux_sym_2892 :=
  AuxNs6813.aux_lem_6190 aux_lem_20052 aux_lem_13338 aux_lem_1082 aux_lem_14173 aux_lem_25528 aux_lem_5540 aux_lem_5721
theorem aux_lem_25831 : AuxNs6813.sumDef_56 :=
  AuxNs6813.aux_lem_16007 aux_lem_20052 aux_lem_1082 aux_lem_14173 aux_lem_8717
theorem aux_lem_14790 : AuxNs6813.finrankSubmoduleDef :=
  AuxNs6813.aux_lem_7483 aux_lem_14173
theorem aux_lem_7255 : AuxNs6813.finrankSubmoduleAlgHomDef_2 :=
  AuxNs6813.aux_lem_8661 aux_lem_20052
theorem aux_lem_11622 : AuxNs6813.auxDef_12644 :=
  AuxNs6813.aux_lem_20608 aux_lem_20052 aux_lem_1082 aux_lem_6199 aux_lem_14173 aux_lem_723 aux_lem_25831 aux_lem_14790 aux_lem_7255
theorem aux_lem_5949 : AuxNs6813.cardSumDef_4 :=
  AuxNs6813.aux_lem_25352 aux_lem_20052 aux_lem_14173 aux_lem_723 aux_lem_11622
theorem aux_lem_2258 : AuxNs6813.auxDef_6354 :=
  AuxNs6813.aux_lem_30441 aux_lem_20052
theorem aux_lem_2026 : AuxNs6813.algHomDef_76 :=
  AuxNs6813.aux_lem_18488 aux_lem_20052 aux_lem_14173 aux_lem_2258
theorem aux_lem_5856 : AuxNs6813.nnrealDef_4 :=
  AuxNs6813.aux_lem_21469 aux_lem_20052 aux_lem_14173
theorem aux_lem_5743 : AuxNs6813.algHomDef_182 :=
  AuxNs6813.aux_lem_23534 aux_lem_20052 aux_lem_14173 aux_lem_2026 aux_lem_5856
theorem aux_lem_12927 : AuxNs6813.auxDef_8943 :=
  AuxNs6813.aux_lem_32622 aux_lem_20052 aux_lem_13338 aux_lem_26927 aux_lem_14173 aux_lem_723 aux_lem_8717 aux_lem_5721
theorem aux_lem_33038 : AuxNs6813.AuxNs4442 :=
  AuxNs6813.aux_lem_18010 aux_lem_20052 aux_lem_1082 aux_lem_723 aux_lem_12927
theorem aux_lem_4834 : AuxNs6813.auxDef_89 :=
  AuxNs6813.aux_lem_4497 aux_lem_20052 aux_lem_1082 aux_lem_14173 aux_lem_723
theorem aux_lem_31537 : AuxNs6813.auxDef_2983 :=
  AuxNs6813.aux_lem_8609 aux_lem_723
theorem aux_lem_26741 : AuxNs6813.AuxNs466 :=
  AuxNs6813.aux_lem_31364 aux_lem_20052 aux_lem_1082 aux_lem_14173 aux_lem_723
theorem aux_lem_33487 : AuxNs6813.AuxNs3468 :=
  AuxNs6813.aux_lem_18190 aux_lem_20052 aux_lem_14173 aux_lem_723 aux_lem_8717 aux_lem_31537 aux_lem_33038 aux_lem_26741
theorem aux_lem_24412 : AuxNs6813.AuxNs3913 :=
  AuxNs6813.aux_lem_25944 aux_lem_20052 aux_lem_13338 aux_lem_26927 aux_lem_6000 aux_lem_14173 aux_lem_723 aux_lem_33487
theorem aux_lem_6910 : AuxNs6813.auxDef_5257 :=
  AuxNs6813.aux_lem_32713 aux_lem_20052 aux_lem_14173 aux_lem_723 aux_lem_5949
theorem aux_lem_15241 : AuxNs6813.auxDef_7692 :=
  AuxNs6813.aux_lem_24916 aux_lem_20052 aux_lem_14173 aux_lem_723 aux_lem_6910
theorem aux_lem_9726 : AuxNs6813.auxDef_13218 :=
  AuxNs6813.aux_lem_32207 aux_lem_20052 aux_lem_14173 aux_lem_723 aux_lem_24412 aux_lem_5949 aux_lem_6910 aux_lem_15241
theorem aux_lem_25232 : AuxNs6813.auxDef_6932 :=
  AuxNs6813.aux_lem_32916 aux_lem_4834
theorem aux_lem_6666 : AuxNs6813.valuationAlgHomNnrealDef_19 :=
  AuxNs6813.aux_lem_16402 aux_lem_1082 aux_lem_723 aux_lem_33038 aux_lem_15241
theorem aux_lem_17290 : AuxNs6813.aux_sym_280 :=
  AuxNs6813.aux_lem_15897 aux_lem_20052 aux_lem_723 aux_lem_33038 aux_lem_4834 aux_lem_5949 aux_lem_9726 aux_lem_25232 aux_lem_6666
theorem aux_lem_18747 : AuxNs6813.AuxNs786 :=
  AuxNs6813.aux_lem_15655 aux_lem_20052 aux_lem_1082 aux_lem_10561 aux_lem_14173 aux_lem_18864 aux_lem_5949 aux_lem_5743 aux_lem_17290
theorem aux_lem_20499 : AuxNs6813.aux_sym_5890 :=
  AuxNs6813.aux_lem_22185 aux_lem_20052 aux_lem_13338 aux_lem_1082 aux_lem_26927
theorem aux_lem_26582 : AuxNs6813.valuationNnrealFinsetDef_7 :=
  AuxNs6813.aux_lem_31214
theorem aux_lem_30727 : AuxNs6813.valuationNnrealFinsetDef_4 :=
  AuxNs6813.aux_lem_1022 aux_lem_13338 aux_lem_1082 aux_lem_26927
theorem aux_lem_22759 : AuxNs6813.valuationAlgHomNnrealDef_28 :=
  AuxNs6813.aux_lem_2413 aux_lem_1082
theorem aux_lem_5925 : AuxNs6813.algHomFinsetSumDef :=
  AuxNs6813.aux_lem_23545 aux_lem_20052
theorem aux_lem_23988 : AuxNs6813.finsetDef_424 :=
  AuxNs6813.aux_lem_14247 aux_lem_20052 aux_lem_14173
theorem aux_lem_31165 : AuxNs6813.finsetDef_283 :=
  AuxNs6813.aux_lem_22533 aux_lem_20052 aux_lem_1082 aux_lem_26927 aux_lem_7402 aux_lem_20499 aux_lem_14173 aux_lem_26582 aux_lem_30727 aux_lem_22759 aux_lem_5925 aux_lem_23988
theorem aux_lem_5630 : AuxNs6813.AuxNs228 :=
  AuxNs6813.aux_lem_4440 aux_lem_20052 aux_lem_14173 aux_lem_723
theorem aux_lem_14410 : AuxNs6813.algHomDef_10 :=
  AuxNs6813.aux_lem_24143 aux_lem_20052 aux_lem_1082 aux_lem_14173 aux_lem_723 aux_lem_5630
theorem aux_lem_20009 : AuxNs6813.algHomDef_105 :=
  AuxNs6813.aux_lem_22810 aux_lem_20052
theorem aux_lem_30077 : AuxNs6813.algHomDef_270 :=
  AuxNs6813.aux_lem_27099 aux_lem_20052 aux_lem_14173 aux_lem_723 aux_lem_24412 aux_lem_20009
theorem aux_lem_5859 : AuxNs6813.auxDef_13143 :=
  AuxNs6813.aux_lem_15169 aux_lem_20052 aux_lem_14173 aux_lem_723 aux_lem_24412 aux_lem_14410 aux_lem_20009 aux_lem_30077
theorem aux_lem_20928 : AuxNs6813.sumDef_8 :=
  AuxNs6813.aux_lem_13089 aux_lem_20052 aux_lem_723 aux_lem_33038 aux_lem_20009
theorem aux_lem_933 : AuxNs6813.finsetSumDef_126 :=
  AuxNs6813.aux_lem_23227 aux_lem_723 aux_lem_11622
theorem aux_lem_25399 : AuxNs6813.finsetSumDef_85 :=
  AuxNs6813.aux_lem_29550 aux_lem_723 aux_lem_5859 aux_lem_20928 aux_lem_933
theorem aux_lem_11363 : AuxNs6813.algHomDef_162 :=
  AuxNs6813.aux_lem_5784 aux_lem_723 aux_lem_25399
theorem aux_lem_7678 : AuxNs6813.algHomFinsetDef_10 :=
  AuxNs6813.aux_sym_8721 aux_lem_18747 aux_lem_31165 aux_lem_11363
theorem aux_lem_18938 : AuxNs2339.AuxNs36 :=
  AuxNs2339.aux_sym_5978 aux_lem_20052
theorem aux_lem_3263 : AuxNs2339.auxDef_2983 :=
  AuxNs2339.aux_lem_24244 aux_sym_8744 lo aux_sym_6762
theorem aux_lem_30764 : AuxNs2339.algHomDef_117 :=
  AuxNs2339.aux_lem_5525 aux_sym_8744 lo aux_lem_3263
theorem aux_lem_2284 : AuxNs2339.auxDef_13465 :=
  AuxNs2339.aux_lem_25343 aux_sym_8744 lo aux_lem_18938 aux_lem_30764
theorem aux_lem_15080 : AuxNs2339.finsetDef_174 :=
  AuxNs2339.aux_lem_25758
theorem aux_lem_1600 : AuxNs2339.finsetDef_368 :=
  AuxNs2339.aux_lem_23818
theorem aux_lem_893 : AuxNs2339.valuationAlgHomNnrealDef_9 :=
  AuxNs2339.aux_lem_7728 aux_sym_8744 lo
theorem aux_lem_23123 : AuxNs2339.valuationAlgHomNnrealDef_5 :=
  AuxNs2339.aux_lem_29587 aux_sym_8744 lo aux_lem_893
theorem aux_lem_18323 : AuxNs2339.auxDef_10011 :=
  AuxNs2339.aux_lem_21970 aux_sym_8744 lo aux_lem_30764 aux_lem_23123
theorem aux_lem_5705 : AuxNs2339.sumDef_85 :=
  AuxNs2339.aux_lem_11744 aux_sym_8744 lo aux_lem_30764
theorem aux_lem_16430 : AuxNs2339.auxDef_2427 :=
  AuxNs2339.aux_lem_842 aux_sym_8744 lo aux_lem_5705
theorem aux_lem_11245 : AuxNs2339.auxDef_7138 :=
  AuxNs2339.aux_lem_26920 aux_sym_8744 lo
theorem aux_lem_11670 : AuxNs2339.finsetDef_5 :=
  AuxNs2339.aux_lem_10867 aux_lem_2284 aux_lem_15080 aux_lem_1600 aux_lem_18323 aux_lem_16430 aux_lem_11245
theorem aux_lem_22640 : AuxNs2339.cardDef_80 :=
  AuxNs2339.aux_lem_5628 lo.skel
theorem aux_lem_27409 : AuxNs253.algHomDef_52 :=
  AuxNs253.aux_lem_9319 aux_lem_20052
theorem aux_lem_15029 : AuxNs253.derivationDef_52 :=
  AuxNs253.aux_lem_10099 aux_lem_20052
theorem aux_lem_17581 : AuxNs253.derivationDef_15 :=
  AuxNs253.aux_lem_13579 aux_lem_20052 aux_lem_27409 aux_lem_15029
theorem aux_lem_23154 : Height.AuxNs536 :=
  Height.aux_decl_988 aux_lem_20052 aux_lem_220.model aux_lem_220.aux_sym_4531 aux_lem_27409 aux_lem_15029 aux_lem_17581
theorem aux_lem_6811 : AuxNs253.auxDef_2777 :=
  AuxNs253.aux_lem_3423 aux_lem_20052 ad aux_lem_220.model aux_lem_220.aux_sym_4531
theorem aux_lem_13988 : Height.auxDef_11044 :=
  Height.aux_lem_29802 aux_lem_20052 aux_lem_220.model
theorem aux_lem_33015 : Height.auxDef_13193 :=
  Height.aux_lem_27374 aux_lem_20052 aux_lem_220.model aux_lem_220.aux_sym_4531 aux_lem_27409 aux_lem_6811 aux_lem_13988
theorem aux_lem_19536 : Height.auxDef_10499 :=
  Height.aux_lem_14405 ad
theorem aux_lem_25976 : Height.auxDef_2482 :=
  Height.aux_lem_23950 aux_lem_20052 ad aux_lem_220.aux_sym_940 aux_lem_220.aux_sym_6983 aux_lem_27409 aux_lem_23154 aux_lem_33015 aux_lem_19536
theorem aux_lem_26468 : Height.finrankSubmoduleNnrealDef :=
  Height.aux_lem_21806 ad
theorem aux_lem_14453 : Height.finsuppDef_52 :=
  Height.aux_lem_1518 aux_lem_20052 ad aux_lem_220.aux_sym_6983 aux_lem_27409 aux_lem_19536
theorem aux_lem_4176 : Height.auxDef_3647 :=
  Height.aux_lem_7107 aux_lem_20052 aux_lem_220.aux_sym_6983 aux_lem_220.fld_1364 aux_lem_26468 aux_lem_14453
theorem aux_lem_8775 : Height.AuxNs1516 :=
  Height.aux_lem_22236 aux_lem_20052 ad aux_lem_220.aux_sym_6983 aux_lem_27409 aux_lem_19536
theorem aux_lem_33124 : Height.aux_sym_86 :=
  Height.AuxNs5969 aux_lem_20052 ad aux_lem_220.aux_sym_6983 aux_lem_26468 aux_lem_25976 aux_lem_8775
theorem aux_lem_20067 : Height.auxDef_3224 :=
  Height.aux_lem_30342 aux_lem_20052 ad aux_lem_220.aux_sym_6983 aux_lem_26468
theorem aux_lem_21236 : Height.auxDef_5947 :=
  Height.AuxNs1968 aux_lem_220.fld_1364 aux_lem_33124 aux_lem_20067
theorem aux_lem_11101 : Height.AuxNs1833 :=
  Height.aux_lem_1935 aux_lem_20052 ad aux_lem_220.aux_sym_6983 aux_lem_220.fld_1364
theorem aux_lem_24851 : Height.auxDef_221 :=
  Height.aux_lem_11279 aux_lem_4176 aux_lem_21236 aux_lem_11101
theorem aux_lem_19033 : AuxNs6813.auxDef_30 :=
  AuxNs6813.aux_lem_8684 aux_lem_20052 aux_lem_14173
theorem aux_lem_7148 : AuxNs6813.finsetDef_229 :=
  AuxNs6813.aux_lem_9255 ad aux_lem_1082 aux_lem_20889
theorem aux_lem_30927 : AuxNs6813.algHomDef_154 :=
  AuxNs6813.aux_lem_16708 aux_lem_20052 ad aux_lem_13338 aux_lem_26927 aux_lem_20889
theorem aux_lem_32201 : AuxNs6143.AuxNs1902 :=
  AuxNs6143.aux_lem_15821 aux_lem_20052
theorem aux_lem_9592 : AuxNs6143.auxDef_12778 :=
  AuxNs6143.aux_lem_4422 aux_sym_8744 lo
theorem aux_lem_17830 : AuxNs6143.finsetDef_262 :=
  AuxNs6143.aux_lem_8870 aux_sym_8744 lo aux_lem_9592
theorem aux_lem_10838 : AuxNs6143.auxDef_3211 :=
  AuxNs6143.aux_lem_17891 aux_sym_8744 lo.gaussSum
theorem aux_lem_6758 : AuxNs6143.linIndepDef_2 :=
  AuxNs6143.aux_lem_33135 aux_sym_8744 lo aux_lem_220.nodal aux_lem_17830 aux_lem_32201 aux_lem_10838

theorem aux_sym_6199 : AuxStruct41 where
  aux_sym_5632 := aux_lem_20052
  fld_761 := ad
  model := aux_lem_220.model
  form := aux_sym_6762
  aux_sym_3533 := aux_sym_8744.3
  fld_2937 := aux_lem_20889
  tree := aux_lem_7678
  conn := aux_lem_220.connected
  nodal := aux_lem_220.nodal
  aux_sym_940 := aux_lem_220.aux_sym_940
  insert := aux_lem_11670
  refined := aux_lem_22640
  family := (AuxNs105.done aux_sym_97).1
  aux_sym_6983 := aux_lem_220.aux_sym_6983
  pairing := aux_lem_220.pairing
  fld_83 := aux_sym_79.2.2.1
  fld_1714 := aux_sym_79.2.1
  fld_1364 := aux_lem_220.fld_1364
  positivity := aux_lem_220.positivity
  height := aux_lem_25976
  sign := aux_lem_24851
  loc := lo
  connect := aux_lem_19033
  approx := aux_lem_6000
  fld_2115 := aux_lem_20009
  fld_1635 := aux_lem_7148
  fld_649 := aux_lem_30927
  fld_2705 := aux_lem_14173
  fld_1090 := aux_lem_1082
  fld_369 := aux_lem_7402
  fld_169 := aux_lem_23703
  aux_sym_5036 := aux_lem_13338
  aux_sym_7010 := aux_lem_32201
  fld_1582 := aux_lem_6758
  fld_262 := aux_lem_10838
  fld_260 := aux_lem_19536
  fld_841 := aux_lem_26468
  aux_sym_5774 := aux_lem_33015
  fld_1918 := aux_lem_27409
  aux_sym_8589 := aux_lem_6811
  fld_130 := (AuxNs2339.done aux_sym_8744 lo aux_sym_6762).2.1
  fld_2724 := aux_lem_25831
  fld_405 := aux_lem_4189

end aux_sym_5167.AuxNs6225.AuxStruct276
