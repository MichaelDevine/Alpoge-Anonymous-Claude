import Proofs.Galois.GaloisIntermediateFieldNumberField19
import Proofs.Scheme.SchemeIntermediateFieldNumberField15

namespace aux_sym_5167.AuxNs2369.AuxNs409

structure AuxStruct43 : Prop extends AuxStruct184, AuxStruct197 where
  aux_sym_4316 : AuxNs5779
  fld_464 : numberFieldRingHomComplexDef_9
  powers : auxDef_2810
  chain : AuxNs423
  fld_907 : subalgebraDef_4
  fld_2176 : algHomCoeffDef_3
  fld_113 : intermediateFieldRingHomAlgHomDef_6
  aux_sym_5241 : aux_sym_7962.aux_sym_279.numberFieldFinrankAlgHomDef_31

theorem aux_lem_2201 (s : AuxNs5238) (b : AuxStruct184) (h : aux_sym_7962.aux_sym_279.numberFieldFinrankAlgHomDef_31) : AuxStruct43 :=
  ⟨b, s.top b, s.fld_2321 b (s.fld_1299 b), s.fld_2948 b, s.fld_2779 b, s.fld_2881 b, s.fld_2391 b (s.fld_2779 b),
    s.fld_2358 b, s.fld_881 b, h⟩

def auxDef_7011 : Prop := AuxStruct43 → derivationAevalDef_3
def auxDef_11371 : Prop := AuxStruct43 → derivationDef_31
def auxDef_10259 : Prop := AuxStruct43 → AuxNs3020
def auxDef_720 : Prop := AuxStruct43 → auxDef_14016
def auxDef_6391 : Prop := AuxStruct43 → derivationAevalDef_3 → derivationDef_31 → AuxNs3020 → auxDef_14016 → derivationAevalDef_2
def auxDef_11076 : Prop := AuxStruct43 → AuxNs1834
def auxDef_10959 : Prop := AuxStruct43 → AuxNs257
def auxDef_12884 : Prop := AuxStruct43 → AuxNs332
def auxDef_3441 : Prop := AuxStruct43 → idealLocalizationDef
def auxDef_4547 : Prop := AuxStruct43 → derivationAevalDef_3 → aux_sym_7744
def auxDef_6293 : Prop := AuxStruct43 → AuxNs4564
def auxDef_11181 : Prop := AuxStruct43 → derivationAevalDef_3 → auxDef_11711
def auxDef_6460 : Prop := AuxStruct43 → finrankRingHomDef
def auxDef_1134 : Prop := AuxStruct43 → AuxNs1834 → finrankRingHomDef → auxDef_13200
def auxDef_1498 : Prop := AuxStruct43 → idealDef_31
def auxDef_8200 : Prop := AuxStruct43 → ringHomDef_15
def auxDef_9177 : Prop := AuxStruct43 → AuxNs5101
def auxDef_10338 : Prop := AuxStruct43 → intermediateFieldFinrankDef
def auxDef_5821 : Prop := AuxStruct43 → auxDef_1402
def auxDef_1489 : Prop := AuxStruct43 → intermediateFieldDef_11
def auxDef_3379 : Prop := AuxStruct43 → intermediateFieldFinrankDef → auxDef_1402 → intermediateFieldDef_11 → finrankDef_21
def auxDef_12277 : Prop := AuxStruct43 → AuxNs5873
def auxDef_11641 : Prop := AuxStruct43 → AuxNs185
def auxDef_10260 : Prop := AuxStruct43 → AuxNs5101 → auxDef_1402 → finrankDef_21 → AuxNs5873 → AuxNs185 →
  mvpolyRingHomDef_4
def auxDef_1611 : Prop := AuxStruct43 → AuxNs4443
def auxDef_7130 : Prop := AuxStruct43 → AuxNs2275
def auxDef_403 : Prop := AuxStruct43 → AuxNs5873 → AuxNs4443 → AuxNs2275 → AuxNs324
def AuxNs2592 : Prop := AuxStruct43 → auxDef_132
def auxDef_7651 : Prop := AuxStruct43 → AuxNs4643
def AuxNs2010 : Prop := AuxStruct43 → AuxNs4643 → AuxNs1919
def auxDef_7177 : Prop := AuxStruct43 → ringHomDef_15 → AuxNs5101 → mvpolyRingHomDef_4 → AuxNs324 → auxDef_132 → AuxNs1919 →
  numberFieldMvpolyFinrankDef_62
def auxDef_5476 : Prop := AuxStruct43 → numberFieldPlaceRingHomDef
def auxDef_10041 : Prop := AuxStruct43 → ringHomEventuallyDef_2
def auxDef_12748 : Prop := AuxStruct43 → sumDef_183
def auxDef_8283 : Prop := AuxStruct43 → measurableIntegralFinrankDef
def auxDef_6185 : Prop := AuxStruct43 → integralComplexDistDef_2
def auxDef_4343 : Prop := AuxStruct43 → measurableIntegralFinrankDef → integralComplexDistDef_2 → ringHomComplexNormDef_4
def auxDef_4479 : Prop := AuxStruct43 → algHomDef_227
def auxDef_10767 : Prop := AuxStruct43 → AuxNs303
def auxDef_12014 : Prop := AuxStruct43 → schemeDef_69
def AuxNs544 : Prop := AuxStruct43 → auxDef_11446
def auxDef_9320 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781
def auxDef_10611 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → schemeLocalRingDef_2
def auxDef_11506 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → auxDef_11446 → schemeRingHomEventuallyDef_2
def auxDef_9809 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → auxDef_11446 → AuxNs3918
def auxDef_11815 : Prop := AuxStruct43 → schemeDef_69 → ringHomDef_15 → ringHomEventuallyDef_2 → schemeRingHomEventuallyDef_2 → AuxNs3918 → schemeISupDef
def auxDef_12551 : Prop := AuxStruct43 → schemeDef_69 → AuxNs468
def auxDef_2155 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → auxDef_11446 → sumDef_183 → schemeISupDef → AuxNs468 → schemeRingHomISupDef
def auxDef_7701 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → AuxNs206
def auxDef_1198 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → algHomDef_67
def auxDef_12902 : Prop := AuxStruct43 → subalgebraDef_8
def auxDef_10228 : Prop := AuxStruct43 → numberFieldDef_46
def auxDef_13027 : Prop := AuxStruct43 → idealDef_31 → schemeDef_144
def auxDef_13607 : Prop := AuxStruct43 → numberFieldMvpolyFinrankDef_11
def auxDef_3791 : Prop := AuxStruct43 → algHomDef_67 → AuxStruct286
def auxDef_6848 : Prop := AuxStruct43 → numberFieldPlaceRingHomDef → ringHomComplexNormDef_4 → algHomDef_227 → AuxNs303 → numberFieldDef_46 → AuxStruct286 → AuxNs3144
def auxDef_2707 : Prop := AuxStruct43 → numberFieldDef_197
def auxDef_818 : Prop := AuxStruct43 → aux_sym_7744 → schemeDef_69 → numberFieldDef_37
def auxDef_10589 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1676
def auxDef_7987 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1676 → auxDef_7615
def auxDef_897 : Prop := AuxStruct43 → AuxNs4564 → auxDef_7615 → AuxStruct20
def auxDef_12357 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → auxDef_11446 → AuxNs206 → algHomDef_67 → auxDef_473
def auxDef_6615 : Prop := AuxStruct43 → AuxNs257 → AuxNs332 → schemeDef_69 → AuxNs1781 → AuxNs206 → subalgebraDef_8 → auxDef_7615 →
  auxDef_473 → auxDef_1160
def auxDef_12361 : Prop := AuxStruct43 → AuxNs1834 → schemeDef_69 → AuxNs1781 → AuxNs206 → AuxNs1676 → auxDef_7615 → auxDef_473 →
  auxDef_1160 → AuxNs637
def auxDef_390 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → AuxNs206 → algHomDef_67 → AuxNs1676 → auxDef_473 → auxDef_1160
  → auxDef_8931
def auxDef_5341 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → AuxNs206 → algHomDef_67 → numberFieldDef_46 → AuxNs1676 →
  AuxNs637 → auxDef_8931 → numberFieldDef_71
def auxDef_3570 : Prop := AuxStruct43 → idealLocalizationDef → auxDef_7615 → auxDef_3091
def auxDef_7827 : Prop := AuxStruct43 → schemeDef_144 → auxDef_7615 → auxDef_3091 → schemeDef_82
def auxDef_669 : Prop := AuxStruct43 → auxDef_11446 → AuxNs206 → subalgebraDef_8 → auxDef_473 → ringHomAlgHomDef_6
def auxDef_1880 : Prop := AuxStruct43 → auxDef_11446 → schemeDef_82 → ringHomAlgHomDef_6 → auxDef_13402
def auxDef_6819 : Prop := AuxStruct43 → schemeDef_69 → AuxNs5196
def auxDef_1617 : Prop := AuxStruct43 → schemeDef_69 → auxDef_12517
def auxDef_5188 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → schemeDef_272
def auxDef_1703 : Prop := AuxStruct43 → auxDef_13200 → numberFieldMvpolyFinrankDef_62 → sumDef_183 → AuxNs1781 → auxDef_11446 → AuxNs1676 →
  auxDef_473 → auxDef_1160 → auxDef_13402 → AuxNs6238
def auxDef_6142 : Prop := AuxStruct43 → schemeDef_69 → AuxNs1781 → schemeRingHomISupDef → AuxNs206 → algHomDef_67 → AuxNs1676 → AuxStruct20 →
  numberFieldDef_71 → AuxNs5196 → auxDef_12517 → schemeDef_272 → AuxNs6238 → numberFieldMvpolyFinrankDef_111
def auxDef_4414 : Prop := AuxStruct43 → numberFieldDef_197 → numberFieldDef_37 → AuxNs1676 → AuxNs5196 → schemeNumberFieldDef_3
def auxDef_6046 : Prop := AuxStruct43 → numberFieldMvpolyFinrankDef_11 → AuxNs3144 → numberFieldMvpolyFinrankDef_111 → auxDef_12322

structure AuxNs5867 : Prop where
  fld_1094 : auxDef_7011
  fld_2966 : auxDef_11371
  fld_127 : auxDef_10259
  fld_1945 : auxDef_720
  fld_2781 : auxDef_6391
  fld_727 : auxDef_11076
  fld_2501 : auxDef_10959
  fld_1815 : auxDef_12884
  fld_965 : auxDef_3441
  fld_582 : auxDef_4547
  fld_2331 : auxDef_6293
  fld_2785 : auxDef_11181
  fld_2279 : auxDef_6460
  fld_1512 : auxDef_1134
  fld_2745 : auxDef_1498
  fld_681 : auxDef_8200
  fld_980 : auxDef_9177
  fld_1418 : auxDef_10338
  fld_2612 : auxDef_5821
  fld_37 : auxDef_1489
  fld_2650 : auxDef_3379
  fld_875 : auxDef_12277
  fld_633 : auxDef_11641
  fld_683 : auxDef_10260
  fld_66 : auxDef_1611
  fld_2298 : auxDef_7130
  fld_2456 : auxDef_403
  clearS : AuxNs2592
  fld_914 : auxDef_7651
  fld_2563 : AuxNs2010
  fld_1379 : auxDef_7177
  fld_1817 : auxDef_5476
  fld_2455 : auxDef_10041
  fld_810 : auxDef_12748
  fld_1328 : auxDef_8283
  fld_1773 : auxDef_6185
  fld_1332 : auxDef_4343
  fld_61 : auxDef_4479
  fld_1921 : auxDef_10767
  fld_140 : auxDef_12014
  fld_2620 : AuxNs544
  fld_2238 : auxDef_9320
  fld_53 : auxDef_10611
  fld_2566 : auxDef_11506
  fld_2050 : auxDef_9809
  fld_1097 : auxDef_11815
  fld_457 : auxDef_12551
  fld_2436 : auxDef_2155
  fld_1790 : auxDef_7701
  fld_1964 : auxDef_1198
  fld_567 : auxDef_12902
  fld_1375 : auxDef_10228
  fld_1527 : auxDef_13027
  fld_1936 : auxDef_13607
  fld_1855 : auxDef_3791
  fld_2077 : auxDef_6848
  fld_1595 : auxDef_2707
  fld_2956 : auxDef_818
  fld_2159 : auxDef_10589
  fld_1257 : auxDef_7987
  fld_1431 : auxDef_897
  fld_1377 : auxDef_12357
  fld_1623 : auxDef_6615
  fld_2873 : auxDef_12361
  fld_283 : auxDef_390
  fld_1776 : auxDef_5341
  fld_2878 : auxDef_3570
  fld_12 : auxDef_7827
  fld_643 : auxDef_669
  fld_123 : auxDef_1880
  fld_79 : auxDef_6819
  fld_303 : auxDef_1617
  fld_2112 : auxDef_5188
  fld_2056 : auxDef_1703
  fld_1788 : auxDef_6142
  fld_721 : auxDef_4414
  fld_77 : auxDef_6046

structure aux_sym_8946 : Prop where
  fld_2959 : auxDef_12322
  fld_876 : schemeLocalRingDef_2
  fld_2628 : derivationAevalDef_2
  aux_sym_9672 : auxDef_11711
  fld_436 : schemeNumberFieldDef_3

theorem AuxNs5867.top (s : AuxNs5867) (b : AuxStruct43) : aux_sym_8946 :=
  have h_step_25938 := s.fld_1094 b
  have h_step_24897 := s.fld_2966 b
  have h_step_22358 := s.fld_127 b
  have h_step_48752 := s.fld_1945 b
  have h_step_35484 := s.fld_2781 b h_step_25938 h_step_24897 h_step_22358 h_step_48752
  have h_step_45843 := s.fld_727 b
  have rank' := s.fld_2501 b
  have aux_sym_8078 := s.fld_1815 b
  have h_step_39087 := s.fld_965 b
  have h_step_4530 := s.fld_582 b h_step_25938
  have h_step_50600 := s.fld_2331 b
  have h_step_27396 := s.fld_2785 b h_step_25938
  have h_step_5705 := s.fld_2279 b
  have h_step_46328 := s.fld_1512 b h_step_45843 h_step_5705
  have h_step_23824 := s.fld_2745 b
  have h_step_29606 := s.fld_681 b
  have h_step_47638 := s.fld_980 b
  have h_step_49024 := s.fld_1418 b
  have h_step_19829 := s.fld_2612 b
  have h_step_21834 := s.fld_37 b
  have h_step_22378 := s.fld_2650 b h_step_49024 h_step_19829 h_step_21834
  have h_step_46015 := s.fld_875 b
  have relation' := s.fld_633 b
  have h_step_49073 := s.fld_683 b h_step_47638 h_step_19829 h_step_22378 h_step_46015 relation'
  have h_step_8801 := s.fld_66 b
  have embed' := s.fld_2298 b
  have h_step_32583 := s.fld_2456 b h_step_46015 h_step_8801 embed'
  have h_step_7759 := s.clearS b
  have h_step_27281 := s.fld_914 b
  have h_step_8145 := s.fld_2563 b h_step_27281
  have h_step_1364 := s.fld_1379 b h_step_29606 h_step_47638 h_step_49073 h_step_32583 h_step_7759 h_step_8145
  have h_step_29115 := s.fld_1817 b
  have h_step_25318 := s.fld_2455 b
  have h_step_13565 := s.fld_810 b
  have h_step_52602 := s.fld_1328 b
  have h_step_52728 := s.fld_1773 b
  have h_step_13044 := s.fld_1332 b h_step_52602 h_step_52728
  have h_step_34912 := s.fld_61 b
  have compare' := s.fld_1921 b
  have h_step_3511 := s.fld_140 b
  have h_step_16874 := s.fld_2620 b
  have h_step_5101 := s.fld_2238 b h_step_3511
  have h_step_25070 := s.fld_53 b h_step_3511 h_step_5101
  have h_step_6091 := s.fld_2566 b h_step_3511 h_step_5101 h_step_16874
  have h_step_28120 := s.fld_2050 b h_step_3511 h_step_5101 h_step_16874
  have h_step_46915 := s.fld_1097 b h_step_3511 h_step_29606 h_step_25318 h_step_6091 h_step_28120
  have product' := s.fld_457 b h_step_3511
  have h_step_17807 := s.fld_2436 b h_step_3511 h_step_5101 h_step_16874 h_step_13565 h_step_46915 product'
  have restrict' := s.fld_1790 b h_step_3511 h_step_5101
  have h_step_10193 := s.fld_1964 b h_step_3511 h_step_5101
  have h_step_5164 := s.fld_567 b
  have h_step_52343 := s.fld_1375 b
  have h_step_10859 := s.fld_1527 b h_step_23824
  have h_step_5500 := s.fld_1936 b
  have aux_sym_3286 := s.fld_1855 b h_step_10193
  have h_step_54006 := s.fld_2077 b h_step_29115 h_step_13044 h_step_34912 compare' h_step_52343 aux_sym_3286
  have h_step_52125 := s.fld_1595 b
  have h_step_20651 := s.fld_2956 b h_step_4530 h_step_3511
  have h_step_24620 := s.fld_2159 b h_step_3511
  have h_step_20106 := s.fld_1257 b h_step_3511 h_step_24620
  have atlas' := s.fld_1431 b h_step_50600 h_step_20106
  have h_step_6035 := s.fld_1377 b h_step_3511 h_step_5101 h_step_16874 restrict' h_step_10193
  have h_step_25857 := s.fld_1623 b rank' aux_sym_8078 h_step_3511 h_step_5101 restrict' h_step_5164 h_step_20106
    h_step_6035
  have h_step_35793 := s.fld_2873 b h_step_45843 h_step_3511 h_step_5101 restrict' h_step_24620 h_step_20106 h_step_6035
    h_step_25857
  have h_step_1442 := s.fld_283 b h_step_3511 h_step_5101 restrict' h_step_10193 h_step_24620 h_step_6035 h_step_25857
  have h_step_4716 := s.fld_1776 b h_step_3511 h_step_5101 restrict' h_step_10193 h_step_52343 h_step_24620
    h_step_35793 h_step_1442
  have h_step_19012 := s.fld_2878 b h_step_39087 h_step_20106
  have h_step_7649 := s.fld_12 b h_step_10859 h_step_20106 h_step_19012
  have h_step_41715 := s.fld_643 b h_step_16874 restrict' h_step_5164 h_step_6035
  have h_step_29352 := s.fld_123 b h_step_16874 h_step_7649 h_step_41715
  have h_step_35540 := s.fld_79 b h_step_3511
  have h_step_43601 := s.fld_303 b h_step_3511
  have h_step_13861 := s.fld_2112 b h_step_3511 h_step_5101
  have h_step_22040 := s.fld_2056 b h_step_46328 h_step_1364 h_step_13565 h_step_5101 h_step_16874 h_step_24620 h_step_6035
    h_step_25857 h_step_29352
  have h_step_19883 := s.fld_1788 b h_step_3511 h_step_5101 h_step_17807 restrict' h_step_10193 h_step_24620 atlas'
    h_step_4716 h_step_35540 h_step_43601 h_step_13861 h_step_22040
  have h_step_18240 := s.fld_721 b h_step_52125 h_step_20651 h_step_24620 h_step_35540
  have h_step_45200 := s.fld_77 b h_step_5500 h_step_54006 h_step_19883
  ⟨h_step_45200, h_step_25070, h_step_35484, h_step_27396, h_step_18240⟩

end aux_sym_5167.AuxNs2369.AuxNs409
