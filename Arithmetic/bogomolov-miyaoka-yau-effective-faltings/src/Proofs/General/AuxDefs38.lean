import Proofs.Scheme.SchemeIntermediateFieldNumberField14

namespace aux_sym_5167.AuxNs2369
open aux_sym_7962

structure AuxStruct130 : Prop extends AuxStruct306 where
  cells : AuxNs3968.AuxNs204.AuxNs66
  aux_sym_2113 : Field.AuxNs1230
  aux_sym_4383 : Field.auxDef_4268
  aux_sym_7455 : Field.auxDef_88
  fld_1507 : Field.AuxNs82
  expansion : Field.AuxNs174
  fld_1973 : Field.AuxNs1082.auxDef_65

structure AuxStruct230 : Prop extends AuxStruct130 where
  aux_sym_6575 : AuxNs2341
  aux_sym_4512 : subringDef_28
  aux_sym_7070 : AuxNs5072
  aux_sym_2939 : finrankLinearMapDef_2
  aux_sym_9854 : AuxNs2209
  independent' : AuxNs348
  aux_sym_1066 : auxDef_65
  aux_sym_2696 : aux_sym_5890
  generator' : AuxNs321
  aux_sym_1327 : polyFinrankDef
  aux_sym_2237 : AuxNs1765
  aux_sym_3531 : finrankSubalgebraDef
  aux_sym_10598 : ringHomAlgHomSubalgebraDef_4
  aux_sym_9264 : AuxNs360
  aux_sym_8123 : finrankAlgHomDef_4
  aux_sym_7667 : auxDef_4658
  aux_sym_9964 : AuxNs3093
  aux_sym_3152 : auxDef_2803
  aux_sym_4282 : AuxNs290
  aux_sym_5833 : finrankSumDef_4
  aux_sym_9996 : auxDef_5750
  aux_sym_1918 : laurentAlgHomDef_13
  aux_sym_8359 : auxDef_682
  aux_sym_6312 : auxDef_181
  aux_sym_6663 : ringHomDef_60
  aux_sym_8162 : AuxNs1560
  aux_sym_10571 : subalgebraDef_19
  aux_sym_743 : polyIdealRingHomDef
  aux_sym_10780 : AuxNs3541
  aux_sym_3202 : algHomDef
  bounded' : aux_sym_388
  aux_sym_4896 : AuxNs6470
  aux_sym_5467 : auxDef_5462
  aux_sym_7071 : auxDef_7732
  aux_sym_8651 : AuxNs6899
  aux_sym_9035 : AuxNs4317
  aux_sym_4437 : subalgebraDef_24
  aux_sym_4584 : auxDef_13295
  aux_sym_6669 : auxDef_2983
  aux_sym_3684 : AuxNs401
  match' : AuxNs394
  aux_sym_3401 : AuxNs3089
  aux_sym_1021 : auxDef_4938
  aux_sym_6594 : AuxNs273
  aux_sym_4830 : AuxNs460
  dimension' : AuxNs82
  aux_sym_4558 : auxDef_526
  aux_sym_4963 : finrankSumDef_6
  aux_sym_3052 : auxDef_3855
  aux_sym_7978 : AuxNs354
  aux_sym_8817 : polyRingHomAlgHomDef_9
  aux_sym_5548 : AuxNs6623
  aux_sym_1619 : polyRingHomAlgHomDef
  aux_sym_1241 : auxDef_975
  derive' : auxDef_10453
  aux_sym_7619 : auxDef_6582
  aux_sym_2896 : auxDef_12644
  aux_sym_9740 : AuxNs5301
  aux_sym_9038 : numberFieldPlaceDef_5
  aux_sym_1798 : aux_decl_898
  aux_sym_8310 : AuxNs4728
  aux_sym_2001 : AuxNs4442
  sections' : auxDef_208
  aux_sym_434 : AuxNs4495
  aux_sym_4635 : auxDef_8338
  aux_sym_5259 : AuxNs1403
  aux_sym_5962 : auxDef_5210
  aux_sym_9771 : AuxNs1134
  aux_sym_1334 : algHomDef_46
  aux_sym_10606 : aux_sym_309
  aux_sym_7067 : subalgebraDef_16
  aux_sym_2684 : AuxNs289
  aux_sym_3188 : AuxNs164
  aux_sym_9474 : auxDef_11
  aux_sym_1572 : AuxNs1830
  aux_sym_2210 : auxDef_3575
  aux_sym_4605 : AuxNs1964
  aux_sym_10989 : AuxNs1901
  aux_sym_7027 : AuxNs6459
  aux_sym_6512 : AuxNs4855
  aux_sym_4417 : AuxNs471
  words' : aux_sym_8238
  aux_sym_6148 : AuxNs2653
  aux_sym_2824 : AuxNs6508
  aux_sym_1823 : finrankDef_34
  aux_sym_3701 : aux_decl_799
  aux_sym_5585 : AuxNs3173

theorem AuxNs5867.before (s : AuxNs5867) (f : AuxStruct130) : AuxStruct230 :=
  have e := f.toAuxStruct306
  have aux_sym_6575 := s.fld_2798 e
  have aux_sym_4512 := s.fld_1281
  have aux_sym_7070 := s.fld_1946 aux_sym_4512
  have aux_sym_2939 := s.fld_960 e aux_sym_6575 aux_sym_4512
  have aux_sym_9854 := s.fld_155 aux_sym_2939 aux_sym_4512
  have independent' := s.fld_1224 aux_sym_4512 aux_sym_7070 aux_sym_9854
  have aux_sym_1066 := s.fld_1104 e aux_sym_6575 aux_sym_2939 aux_sym_9854
  have aux_sym_2696 := s.fld_1003 e aux_sym_6575 aux_sym_2939
  have generator' := s.fld_1420 e aux_sym_6575 aux_sym_2939 aux_sym_4512 aux_sym_7070 aux_sym_9854
  have aux_sym_1327 := s.fld_257 aux_sym_6575 aux_sym_9854
  have aux_sym_2237 := s.fld_323 e aux_sym_6575 aux_sym_2939 aux_sym_4512 generator' aux_sym_1327
  have aux_sym_3531 := s.fld_1926 aux_sym_6575 aux_sym_2939 independent' aux_sym_1066 aux_sym_2696 aux_sym_2237
  have aux_sym_10598 := s.fld_1654 aux_sym_6575 aux_sym_4512 aux_sym_9854
  have aux_sym_9264 := s.fld_1451 aux_sym_6575
  have aux_sym_8123 := s.fld_2034 aux_sym_6575 aux_sym_9264
  have aux_sym_7667 := s.fld_865 e aux_sym_2939 aux_sym_3531 aux_sym_10598 aux_sym_8123
  have aux_sym_9964 := s.fld_231
  have aux_sym_3152 := s.fld_468 aux_sym_2939 aux_sym_4512 aux_sym_7070 aux_sym_9854 aux_sym_1066
  have aux_sym_4282 := s.fld_1954 aux_sym_9854
  have aux_sym_5833 := s.fld_740 e aux_sym_6575 aux_sym_2939 aux_sym_9854 aux_sym_3152 aux_sym_4282
  have aux_sym_9996 := s.fld_1289 e aux_sym_6575 aux_sym_2939
  have aux_sym_1918 := s.fld_2103
  have aux_sym_8359 := s.fld_530
  have aux_sym_6312 := s.fld_1318
  have aux_sym_6663 := s.fld_541
  have aux_sym_8162 := s.fld_2945 e aux_sym_3531 aux_sym_8123 aux_sym_7667 aux_sym_8359 aux_sym_6663
  have aux_sym_10571 := s.fld_2860
  have aux_sym_743 := s.fld_89
  have aux_sym_10780 := s.fld_1847
  have aux_sym_3202 := s.fld_2927
  have bounded' := s.fld_1524
  have aux_sym_4896 := s.fld_827 aux_sym_3202 bounded'
  have aux_sym_5467 := s.fld_1610
  have aux_sym_7071 := s.fld_2300 aux_sym_10571 aux_sym_743
  have aux_sym_8651 := s.fld_1319 aux_sym_10571 aux_sym_743 aux_sym_6663
  have aux_sym_9035 := s.fld_906 aux_sym_10571 aux_sym_743 aux_sym_6663
  have aux_sym_4437 := s.fld_2045 aux_sym_9035 aux_sym_743 aux_sym_6663
  have aux_sym_4584 := s.fld_594 aux_sym_4512 aux_sym_10571 aux_sym_6663 aux_sym_7071 aux_sym_9035 aux_sym_4437
  have aux_sym_6669 := s.fld_2205 aux_sym_9035
  have aux_sym_3684 := s.fld_2123 aux_sym_2939 aux_sym_9854 aux_sym_6663 aux_sym_9035
  have match' := s.fld_2170 aux_sym_2939 aux_sym_9854 aux_sym_4512 aux_sym_7070 aux_sym_7071
  have aux_sym_3401 := s.fld_656 aux_sym_2939 aux_sym_4512 aux_sym_6663 aux_sym_6669 aux_sym_3684 match'
  have aux_sym_1021 := s.fld_679 aux_sym_6575 aux_sym_2939 aux_sym_4896 aux_sym_5467 match' aux_sym_3401
  have aux_sym_6594 := s.fld_1667 aux_sym_6575 aux_sym_2939 aux_sym_9854 aux_sym_9035 aux_sym_6663 aux_sym_1021
  have aux_sym_4830 := s.fld_2057 aux_sym_9264 aux_sym_10571 aux_sym_3202 bounded' aux_sym_9035
  have dimension' := s.fld_1531 aux_sym_9035 aux_sym_6663 aux_sym_4830
  have aux_sym_4558 := s.fld_1506 aux_sym_9854 aux_sym_9035 aux_sym_6663 aux_sym_4584 aux_sym_3684 aux_sym_6594
  have aux_sym_4963 := s.fld_1252 e aux_sym_6575 aux_sym_4282 aux_sym_9996 aux_sym_9035 aux_sym_3684 aux_sym_6594 dimension'
  have aux_sym_3052 := s.fld_482 aux_sym_6575 aux_sym_6669 aux_sym_6594 aux_sym_4558 aux_sym_4963
  have aux_sym_7978 := s.fld_1851
  have aux_sym_8817 := s.fld_2021
  have aux_sym_5548 := s.fld_435 aux_sym_9264 aux_sym_8123 aux_sym_7978 aux_sym_8817
  have aux_sym_1619 := s.fld_420 aux_sym_6663 aux_sym_7978 aux_sym_5548 aux_sym_3052
  have aux_sym_1241 := s.fld_119 aux_sym_6663 aux_sym_9035 aux_sym_1619
  have derive' := s.fld_563 aux_sym_4512 aux_sym_10780 aux_sym_6663 aux_sym_7071 aux_sym_9035
  have aux_sym_7619 := s.fld_2303 aux_sym_4584 derive'
  have aux_sym_2896 := s.fld_1662 aux_sym_6575 aux_sym_3531 aux_sym_7071 dimension' derive' aux_sym_7619
  have aux_sym_9740 := s.fld_1978 aux_sym_6575 aux_sym_3531 aux_sym_5833 aux_sym_9996 aux_sym_8359 dimension' aux_sym_4558
    aux_sym_4963 aux_sym_1241 aux_sym_2896
  have aux_sym_9038 := s.fld_2367
  have aux_sym_1798 := s.fld_1998 aux_sym_3531 aux_sym_8651 aux_sym_9035 aux_sym_9740 aux_sym_9038
  have aux_sym_8310 := s.fld_1975 e aux_sym_2939 aux_sym_3531 aux_sym_10598
  have aux_sym_2001 := s.fld_1218
  have sections' := s.fld_757
  have aux_sym_434 := s.fld_2673
  have aux_sym_4635 := s.fld_2720 aux_sym_2001 sections' aux_sym_434
  have aux_sym_5259 := s.fld_2697
  have aux_sym_5962 := s.fld_2810 aux_sym_5259
  have aux_sym_9771 := s.fld_1105 aux_sym_4512 aux_sym_743 aux_sym_10571 aux_sym_2001 sections' aux_sym_434
  have aux_sym_1334 := s.fld_416
  have aux_sym_10606 := s.fld_1891 aux_sym_9771
  have aux_sym_7067 := s.fld_399 aux_sym_4512 aux_sym_9854 sections' aux_sym_9771
  have aux_sym_2684 := s.fld_973 aux_sym_9771
  have aux_sym_3188 := s.fld_1317 aux_sym_2684
  have aux_sym_9474 := s.fld_54
  have aux_sym_1572 := s.fld_207 aux_sym_9474
  have aux_sym_2210 := s.fld_2465
  have aux_sym_4605 := s.fld_2337 aux_sym_9474 aux_sym_2210
  have aux_sym_10989 := s.fld_1040 aux_sym_9474
  have aux_sym_7027 := s.fld_609 aux_sym_9264
  have aux_sym_6512 := s.fld_2756 e aux_sym_6575 aux_sym_2939 aux_sym_10598 aux_sym_4605 aux_sym_7027
  have aux_sym_4417 := s.fld_1556 aux_sym_3188
  have words' := s.fld_2066 aux_sym_3531 aux_sym_9771 aux_sym_1334 aux_sym_10606
  have aux_sym_6148 := s.fld_2987 aux_sym_9854 aux_sym_1918 sections' aux_sym_9771 aux_sym_10606
  have aux_sym_2824 := s.fld_738 aux_sym_1572 aux_sym_6512
  have aux_sym_1823 := s.fld_2919 aux_sym_3531 aux_sym_7067 aux_sym_3188 aux_sym_1572 aux_sym_6512 words'
  have aux_sym_3701 := s.fld_1832 aux_sym_1798 aux_sym_8310 aux_sym_4635 aux_sym_5259 aux_sym_5962 aux_sym_3188 aux_sym_1572
    aux_sym_4605 aux_sym_10989 aux_sym_6512 words'
  have aux_sym_5585 := s.fld_2886 aux_sym_3531 aux_sym_6312 words' aux_sym_6148 aux_sym_2824 aux_sym_3701 aux_sym_9038
  ⟨f, aux_sym_6575, aux_sym_4512, aux_sym_7070, aux_sym_2939, aux_sym_9854, independent', aux_sym_1066, aux_sym_2696, generator', aux_sym_1327,
    aux_sym_2237, aux_sym_3531, aux_sym_10598, aux_sym_9264, aux_sym_8123, aux_sym_7667, aux_sym_9964, aux_sym_3152, aux_sym_4282,
    aux_sym_5833, aux_sym_9996, aux_sym_1918, aux_sym_8359, aux_sym_6312, aux_sym_6663, aux_sym_8162, aux_sym_10571,
    aux_sym_743, aux_sym_10780, aux_sym_3202, bounded', aux_sym_4896, aux_sym_5467, aux_sym_7071, aux_sym_8651, aux_sym_9035,
    aux_sym_4437, aux_sym_4584, aux_sym_6669, aux_sym_3684, match', aux_sym_3401, aux_sym_1021, aux_sym_6594, aux_sym_4830, dimension',
    aux_sym_4558, aux_sym_4963, aux_sym_3052, aux_sym_7978, aux_sym_8817, aux_sym_5548, aux_sym_1619,
    aux_sym_1241, derive', aux_sym_7619, aux_sym_2896, aux_sym_9740, aux_sym_9038, aux_sym_1798, aux_sym_8310, aux_sym_2001,
    sections', aux_sym_434, aux_sym_4635, aux_sym_5259, aux_sym_5962, aux_sym_9771, aux_sym_1334, aux_sym_10606,
    aux_sym_7067, aux_sym_2684, aux_sym_3188, aux_sym_9474, aux_sym_1572, aux_sym_2210, aux_sym_4605, aux_sym_10989, aux_sym_7027,
    aux_sym_6512, aux_sym_4417, words', aux_sym_6148, aux_sym_2824, aux_sym_1823, aux_sym_3701, aux_sym_5585⟩

def auxDef_2012 : Prop := AuxStruct230 → finrankDef_72
def auxDef_3172 : Prop := AuxStruct230 → finrankDef_72 → laurentAlgHomDef_10
def auxDef_5102 : Prop := AuxStruct230 → finrankDef_72 → AuxNs5559
def auxDef_1767 : Prop := AuxStruct230 → auxDef_11749
def auxDef_7373 : Prop := AuxStruct230 → ringHomAlgHomDef_63
def auxDef_10990 : Prop := AuxStruct230 → finrankDef_72 → algHomCoeffDef_2
def auxDef_10979 : Prop := AuxStruct230 → auxDef_6337
def auxDef_5991 : Prop := AuxStruct230 → auxDef_6555
def auxDef_542 : Prop := AuxStruct230 → auxDef_6337 → auxDef_6555 → auxDef_5617
def auxDef_10639 : Prop := AuxStruct230 → auxDef_6337 → auxDef_6555 → auxDef_5617 → auxDef_10529
def auxDef_10287 : Prop := AuxStruct230 → subalgebraDef_6
def auxDef_5990 : Prop := AuxStruct230 → auxDef_6337 → auxDef_5617 → auxDef_10529 → subalgebraDef_6 → auxDef_11800
def auxDef_13889 : Prop := AuxStruct230 → finrankDef_72 → AuxNs5559 → ringHomAlgHomDef_63 → algHomCoeffDef_2 → auxDef_11800 → subalgebraDef_10
def auxDef_5688 : Prop := AuxStruct230 → AuxNs5559 → auxDef_11749 → algHomCoeffDef_2 → idealDef_20
def auxDef_9588 : Prop := AuxStruct230 → finrankDef_72 → laurentSubmoduleAlgHomDef_2
def auxDef_294 : Prop := AuxStruct230 → algHomCoeffDef_2 → laurentSubmoduleAlgHomDef_2 → idealDef_14
def auxDef_6801 : Prop := AuxStruct230 → polyLocalRingDef
def auxDef_13789 : Prop := AuxStruct230 → laurentAlgHomDef_10 → AuxNs5559 → algHomCoeffDef_2 → auxDef_4170
def auxDef_11715 : Prop := AuxStruct230 → laurentAlgHomDef_10 → polyLocalRingDef → auxDef_4170 → polyAevalDef_4
def auxDef_5752 : Prop := AuxStruct230 → AuxNs3697
def auxDef_1219 : Prop := AuxStruct230 → AuxNs5088
def auxDef_8599 : Prop := AuxStruct230 → ringHomAlgHomDef_53
def auxDef_10274 : Prop := AuxStruct230 → schemeRingHomAlgHomDef_5
def auxDef_14055 : Prop := AuxStruct230 → auxDef_11116
def auxDef_7625 : Prop := AuxStruct230 → auxDef_10961
def auxDef_5389 : Prop := AuxStruct230 → schemeIdealRingHomDef_2
def auxDef_1756 : Prop := AuxStruct230 → subalgebraDef_10 → AuxNs5088 → ringHomAlgHomDef_53 → schemeRingHomAlgHomDef_5 → auxDef_8391
def auxDef_9044 : Prop := AuxStruct230 → finrankDef_72 → auxDef_11749 → algHomCoeffDef_2 → AuxNs5088 → auxDef_11116 → auxDef_10961 →
  schemeIdealRingHomDef_2 → auxDef_8416
def auxDef_3445 : Prop := AuxStruct230 → finrankDef_72 → AuxNs5088 → finrankDef_36
def auxDef_4013 : Prop := AuxStruct230 → finrankDef_72 → AuxNs5088 → idealDef_63
def auxDef_7535 : Prop := AuxStruct230 → finrankDef_72 → AuxNs5088 → AuxNs117
def auxDef_13559 : Prop := AuxStruct230 → laurentAlgHomDef_10 → AuxNs5088 → finrankDef_36 → idealDef_63 → polyDef_10
def auxDef_1668 : Prop := AuxStruct230 → idealDef_20 → idealDef_14 → laurentAlgHomDef_10 → polyAevalDef_4 → AuxNs5088 → auxDef_8391 →
  auxDef_8416 → numberFieldPlaceDef
def auxDef_11493 : Prop := AuxStruct230 → AuxNs5559 → auxDef_8416 → numberFieldPlaceDef → numberFieldDef_182

structure AuxNs3945 : Prop where
  fld_2173 : auxDef_2012
  fld_1022 : auxDef_3172
  fld_2978 : auxDef_5102
  fld_2078 : auxDef_1767
  fld_933 : auxDef_7373
  fld_2883 : auxDef_10990
  fld_957 : auxDef_10979
  fld_1387 : auxDef_5991
  fld_95 : auxDef_542
  fld_1856 : auxDef_10639
  fld_1180 : auxDef_10287
  fld_1611 : auxDef_5990
  fld_2954 : auxDef_13889
  fld_2118 : auxDef_5688
  fld_2765 : auxDef_9588
  fld_225 : auxDef_294
  fld_1543 : auxDef_6801
  fld_1339 : auxDef_13789
  fld_2646 : auxDef_11715
  fld_64 : auxDef_5752
  fld_168 : auxDef_1219
  fld_1925 : auxDef_8599
  fld_2443 : auxDef_10274
  fld_2947 : auxDef_14055
  fld_1520 : auxDef_7625
  fld_107 : auxDef_5389
  fld_1248 : auxDef_1756
  fld_1480 : auxDef_9044
  fld_59 : auxDef_3445
  fld_1087 : auxDef_4013
  fld_1860 : auxDef_7535
  fld_2281 : auxDef_13559
  fld_1263 : auxDef_1668
  fld_2733 : auxDef_11493

structure AuxStruct211 : Prop where
  aux_sym_3696 : finrankDef_36
  aux_sym_1868 : idealDef_63
  values : AuxNs117
  aux_sym_5083 : polyDef_10
  aux_sym_952 : numberFieldPlaceDef
  aux_sym_10733 : numberFieldDef_182
  aux_sym_10226 : AuxNs3697

theorem AuxNs3945.top (s : AuxNs3945) (b : AuxStruct230) : AuxStruct211 :=
  have h_step_34495 := s.fld_2173 b
  have h_step_19119 := s.fld_1022 b h_step_34495
  have h_step_26885 := s.fld_2978 b h_step_34495
  have h_step_12219 := s.fld_2078 b
  have h_step_47893 := s.fld_933 b
  have h_step_19570 := s.fld_2883 b h_step_34495
  have h_step_13099 := s.fld_957 b
  have h_step_36743 := s.fld_1387 b
  have h_step_39627 := s.fld_95 b h_step_13099 h_step_36743
  have h_step_46315 := s.fld_1856 b h_step_13099 h_step_36743 h_step_39627
  have h_step_37609 := s.fld_1180 b
  have h_step_29196 := s.fld_1611 b h_step_13099 h_step_39627 h_step_46315 h_step_37609
  have h_step_3711 := s.fld_2954 b h_step_34495 h_step_26885 h_step_47893 h_step_19570 h_step_29196
  have h_step_17335 := s.fld_2118 b h_step_26885 h_step_12219 h_step_19570
  have h_step_51605 := s.fld_2765 b h_step_34495
  have h_step_846 := s.fld_225 b h_step_19570 h_step_51605
  have h_step_26176 := s.fld_1543 b
  have h_step_31427 := s.fld_1339 b h_step_19119 h_step_26885 h_step_19570
  have h_step_8869 := s.fld_2646 b h_step_19119 h_step_26176 h_step_31427
  have h_step_54835 := s.fld_64 b
  have h_step_45933 := s.fld_168 b
  have h_step_46034 := s.fld_1925 b
  have h_step_12992 := s.fld_2443 b
  have h_step_16812 := s.fld_2947 b
  have h_step_32265 := s.fld_1520 b
  have h_step_29526 := s.fld_107 b
  have h_step_44075 := s.fld_1248 b h_step_3711 h_step_45933 h_step_46034 h_step_12992
  have h_step_56109 := s.fld_1480 b h_step_34495 h_step_12219 h_step_19570 h_step_45933 h_step_16812 h_step_32265 h_step_29526
  have h_step_19263 := s.fld_59 b h_step_34495 h_step_45933
  have h_step_31277 := s.fld_1087 b h_step_34495 h_step_45933
  have values' := s.fld_1860 b h_step_34495 h_step_45933
  have h_step_50302 := s.fld_2281 b h_step_19119 h_step_45933 h_step_19263 h_step_31277
  have h_step_9367 := s.fld_1263 b h_step_17335 h_step_846 h_step_19119 h_step_8869 h_step_45933 h_step_44075
    h_step_56109
  have h_step_51613 := s.fld_2733 b h_step_26885 h_step_56109 h_step_9367
  ⟨h_step_19263, h_step_31277, values', h_step_50302, h_step_9367, h_step_51613, h_step_54835⟩

end aux_sym_5167.AuxNs2369
