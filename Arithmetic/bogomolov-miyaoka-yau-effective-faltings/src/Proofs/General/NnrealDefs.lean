import Proofs.IntermediateField.IntermediateFieldValuationPoly13
import Proofs.IntermediateField.IntermediateFieldValuationDerivation30

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open scoped NNReal

structure AuxNs5867 : Prop where
  fld_183 : auxDef_1312
  fld_1947 : auxDef_2909
  fld_1421 : auxDef_13044
  fld_198 : auxDef_5069
  fld_964 : auxDef_5616
  fld_2758 : auxDef_3144
  fld_1051 : auxDef_5300
  fld_461 : auxDef_9034
  fld_1894 : auxDef_14094
  fld_2289 : auxDef_6123
  aux_sym_9491 : auxDef_4096
  fld_2647 : auxDef_12693
  fld_2094 : auxDef_10053
  fld_2357 : auxDef_2308
  fld_2607 : auxDef_8651
  fld_1647 : auxDef_1128
  fld_562 : auxDef_7000
  fld_559 : auxDef_13373
  fld_2133 : auxDef_1615
  fld_2341 : auxDef_8784
  fld_1191 : auxDef_13717
  fld_1362 : auxDef_4050
  fld_2084 : auxDef_4367
  fld_406 : auxDef_785
  fld_2040 : auxDef_13233
  fld_2900 : auxDef_8109
  fld_2487 : auxDef_3053
  fld_2957 : auxDef_8947
  fld_2079 : auxDef_7024
  fld_589 : auxDef_9129
  aux_sym_9319 : auxDef_5940
  fld_2397 : auxDef_13566
  fld_2445 : auxDef_3473
  fld_426 : auxDef_7133
  fld_623 : auxDef_4377
  fld_2689 : auxDef_10838
  fld_2088 : AuxNs5005
  aux_sym_1993 : auxDef_4051
  fld_266 : auxDef_13202
  fld_2280 : auxDef_572
  fld_48 : auxDef_8437
  fld_2182 : auxDef_10876
  fld_2972 : auxDef_10057
  fld_1578 : auxDef_297
  fld_1583 : auxDef_13307
  fld_2654 : auxDef_5926
  fld_317 : auxDef_738
  fld_383 : auxDef_3890
  fld_2365 : auxDef_1216
  fld_1803 : auxDef_6754
  fld_1448 : auxDef_5042
  fld_614 : auxDef_13792
  fld_452 : auxDef_3284
  fld_2140 : auxDef_5808
  fld_1350 : auxDef_4028
  fld_1205 : auxDef_4347
  aux_sym_10168 : auxDef_10510
  fld_460 : auxDef_8299
  fld_730 : auxDef_8684
  fld_355 : auxDef_3729
  fld_105 : auxDef_13419
  fld_2141 : auxDef_3510
  fld_2016 : auxDef_5927
  fld_2282 : auxDef_14118
  fld_1341 : auxDef_4231
  fld_287 : auxDef_1554
  fld_1959 : auxDef_586
  fld_359 : auxDef_14263
  fld_2004 : auxDef_4214
  fld_1769 : auxDef_11352
  fld_592 : auxDef_11293
  fld_977 : auxDef_10637
  fld_572 : auxDef_5107
  fld_1962 : auxDef_1641
  fld_1030 : auxDef_3698
  aux_sym_2619 : auxDef_9515
  fld_1761 : auxDef_1972
  fld_927 : auxDef_10253
  fld_2110 : auxDef_9108
  fld_1382 : auxDef_11664
  fld_411 : auxDef_11315

theorem aux_sym_8721 : auxDef_9043 := by
  intro hA hE hN L Ω F _ _ _ _ _ b hb _ X B hB hr
  obtain ⟨S, V, f, hV, hT, hw⟩ := hE L Ω F b hb X B hB hr
  obtain ⟨S', V', hV', hn, hrange, ht⟩ := hN L Ω F b S V hb hV X B f hT
  obtain ⟨sp, par, hM⟩ := hA L Ω F b S' V' hb hV' f X hn fun β hβ => (ht β hβ).elim fun a h => ⟨_, h⟩
  refine ⟨S', ⟨V', sp, par⟩, hM, fun w => ?_, fun β hβ => (ht β hβ).elim fun a h => ⟨a, h.2⟩⟩
  rw [← hw w]
  exact Set.ext_iff.1 hrange w

theorem aux_lem_324 (s : AuxNs5867) (hC : AuxNs2638) (hA : ValuationNormNnrealStruct) : auxDef_4424 ∧ auxDef_107 ∧ valuationDerivationSubmoduleDef := by
  have h_step_52747 := s.fld_183
  have h_step_15038 := s.fld_1947
  have h_step_15015 := s.fld_1421 h_step_52747
  have h_step_10608 := s.fld_198 h_step_52747
  have h_step_24327 := s.fld_964
  have h_step_10378 := s.fld_2758
  have h_step_11077 := s.fld_1051 h_step_52747 h_step_15015 h_step_10378
  have h_step_28572 := s.fld_461 h_step_52747
  have h_step_37163 := s.fld_1894 h_step_24327 h_step_10378 h_step_28572
  have h_step_34736 := s.fld_2289 h_step_10608 h_step_24327 h_step_11077 h_step_37163
  have h_step_7579 := s.aux_sym_9491 hC h_step_52747 h_step_15038 h_step_15015
  have h_step_41609 := s.fld_2647 h_step_28572
  have h_step_697 := s.fld_2094 h_step_41609
  have h_step_55154 := s.fld_2357 hA h_step_24327 h_step_10378 h_step_37163 h_step_697
  have h_step_3490 := s.fld_2607 h_step_11077 h_step_55154
  have h_step_14849 := s.fld_1647 hA h_step_52747 h_step_15015 h_step_3490
  have h_step_42156 := s.fld_562 h_step_15015 h_step_3490 h_step_11077
  have h_step_21300 := s.fld_559 h_step_15015 h_step_42156 h_step_11077
  have h_step_5848 := s.fld_2133 h_step_52747 h_step_15015
  have h_step_10585 := s.fld_2341 h_step_15015 h_step_11077 h_step_28572 h_step_34736 h_step_3490 h_step_21300 h_step_5848
  have h_step_35048 := s.fld_1191 hC h_step_15038 h_step_10585
  have h_step_7330 := s.fld_1362 hC h_step_15038 h_step_15015 h_step_11077 h_step_28572 h_step_34736 h_step_14849 h_step_35048
  have h_step_11064 := s.fld_2084 hA
  have h_step_13105 := s.fld_406 hC h_step_52747 h_step_15038 h_step_11077
  have h_step_28273 := s.fld_2040 hA h_step_7330 h_step_13105
  have h_step_5321 := s.fld_2900 hC h_step_52747 h_step_15038 h_step_15015 h_step_42156
  have h_step_43643 := s.fld_2487 hC h_step_52747 h_step_13105 h_step_5321
  have h_step_53712 := s.fld_2957 hC h_step_52747 h_step_15038 h_step_13105 h_step_43643
  have h_step_20976 := s.fld_2079
  have h_step_42046 := s.fld_589 h_step_20976
  have h_step_3250 := s.aux_sym_9319 hC h_step_52747 h_step_15038 h_step_15015 h_step_28572 h_step_3490 h_step_13105
  have h_step_5395 := s.fld_2397 h_step_52747 h_step_15015 h_step_13105 h_step_42046 h_step_3250
  have h_step_44449 := s.fld_2445 hC
  have h_step_49209 := s.fld_426 h_step_52747
  have h_step_36580 := s.fld_623 hC h_step_52747 h_step_15038 h_step_13105 h_step_5395 h_step_44449 h_step_49209
  have h_step_5157 := s.fld_2689 hC h_step_15038 h_step_13105 h_step_36580
  have h_step_53031 := s.fld_2088 h_step_53712
  have h_step_1340 := s.aux_sym_1993 hC h_step_52747 h_step_15015 h_step_13105 h_step_53712 h_step_36580 h_step_49209
  have h_step_26574 := s.fld_266 hC h_step_15038 h_step_53712 h_step_1340
  have h_step_20597 := s.fld_2280 hC h_step_15038 h_step_13105 h_step_53712
  have h_step_5485 := s.fld_48 hC h_step_15038 h_step_13105 h_step_53712
  have h_step_29589 := s.fld_2182 hC h_step_13105 h_step_53712 h_step_36580 h_step_53031 h_step_26574 h_step_5485
  have h_step_24196 := s.fld_2972 hC h_step_52747 h_step_15015 h_step_28572 h_step_13105 h_step_53712 h_step_29589
  have h_step_18264 := s.fld_1578 h_step_13105
  have h_step_43900 := s.fld_1583 hC
  have h_step_36669 := s.fld_2654 hC h_step_15038 h_step_14849 h_step_13105 h_step_53712 h_step_5157 h_step_18264 h_step_43900
  have h_step_42413 := s.fld_317 hC h_step_13105 h_step_53712 h_step_36669
  have h_step_22504 := s.fld_383 hC h_step_13105 h_step_53712 h_step_42413
  have h_step_5475 := s.fld_2365 hC h_step_13105 h_step_53712 h_step_22504
  have h_step_52274 := s.fld_1803 hC h_step_13105 h_step_53712 h_step_24196 h_step_42413 h_step_22504 h_step_5475
  have h_step_12192 := s.fld_1448 hC
  have h_step_38736 := s.fld_614 hC h_step_13105 h_step_12192
  have h_step_40796 := s.fld_452 hC h_step_13105
  have h_step_22968 := s.fld_2140 hC h_step_13105 h_step_38736 h_step_40796
  have h_step_14764 := s.fld_1350 h_step_20597
  have h_step_1010 := s.fld_1205 h_step_15038 h_step_53712 h_step_26574 h_step_5475
  have h_step_37631 := s.aux_sym_10168 hC h_step_53712 h_step_26574 h_step_20597 h_step_42413 h_step_52274 h_step_14764 h_step_1010
  have h_step_22638 := s.fld_460 hC h_step_15038 h_step_10585 h_step_13105 h_step_28273 h_step_42413 h_step_22968 h_step_37631
  have h_step_13265 := s.fld_730
  have h_step_15597 := s.fld_355 h_step_52747 h_step_15038 h_step_15015
  have h_step_4810 := s.fld_105 h_step_15038
  have h_step_39054 := s.fld_2141 hC
  have h_step_8654 := s.fld_2016 hC h_step_13105
  have h_step_17302 := s.fld_2282 hC h_step_15038 h_step_15015 h_step_34736 h_step_7579 h_step_13105 h_step_13265 h_step_15597
    h_step_4810 h_step_39054 h_step_8654
  have h_step_31192 := s.fld_1341 hC h_step_13105 h_step_53712
  have h_step_39852 := s.fld_287 hC h_step_15038 h_step_13105 h_step_53712 h_step_31192
  have h_step_19770 := s.fld_1959 hC
  have h_step_29042 := s.fld_359 hC h_step_13105 h_step_53712 h_step_24196 h_step_19770
  have h_step_23279 := s.fld_2004 hC h_step_13105 h_step_53712 h_step_24196 h_step_39852 h_step_19770 h_step_29042
  have h_step_2194 := s.fld_1769 hC h_step_53712 h_step_26574 h_step_19770
  have h_step_52968 := s.fld_592 h_step_53712 h_step_36669
  have h_step_11100 := s.fld_977 h_step_53712 h_step_23279 h_step_2194 h_step_52968
  have h_step_26047 := s.fld_572 h_step_53712 h_step_11100
  have h_step_1342 := aux_sym_8721 h_step_22638 h_step_17302 h_step_26047
  have h_step_20392 := s.fld_1962 hC h_step_13105
  have h_step_41086 := s.fld_1030 hC h_step_19770
  have h_step_16045 := s.aux_sym_2619
  have h_step_27285 := s.fld_1761 hA h_step_15038 h_step_11064
  have h_step_45955 := s.fld_927 hC hA h_step_52747 h_step_15015 h_step_11064
  have h_step_9545 := s.fld_2110 hA h_step_11064
  have h_step_34661 := s.fld_1382 hC hA h_step_52747 h_step_15015 h_step_34736 h_step_42156 h_step_11064 h_step_19770 h_step_45955
    h_step_9545
  have h_step_41298 := s.fld_411 hA h_step_11064 h_step_1342 h_step_20392 h_step_41086 h_step_27285 h_step_34661
  refine ⟨fun L Ω F _ _ _ _ _ _ t ht _ C => ⟨fun b => ?_, h_step_41298 L Ω F t ht C⟩,
    fun L Ω F _ _ _ _ _ _ t ht _ X b S M hM => h_step_20392 L Ω F b.1 (h_step_11064 L Ω t ht b) X S M hM,
    fun L Ω F _ _ _ _ _ _ t ht b w z hw => ?_⟩
  · obtain ⟨B, hB, hr, hγ⟩ := h_step_41086 L Ω F t ht C
    obtain ⟨S, M, hM, hw, -⟩ := h_step_1342 L Ω F b.1 (h_step_11064 L Ω t ht b) C.X B hB hr
    exact ⟨S, M, hM, h_step_16045 L Ω F t ht C b B S M hγ hw⟩
  · have hb := h_step_11064 L Ω t ht b
    have hfin := (hC.aux_sym_5160 Ω F z ((h_step_15038 L Ω F b.1 hb w z).2 hw).2.2.1).1
    refine ⟨((h_step_11077 L Ω F b.1 hb w z hw).2.2 inferInstance).2, fun a => h_step_10585 L Ω F b.1 hb w z a hw hfin,
      h_step_7330 L Ω F b.1 hb w z hw, ?_⟩
    obtain ⟨S, V, e, hV, he⟩ := h_step_7579 L Ω F b.1 hb Unit (fun _ => w) (fun _ => z)
      (fun _ _ _ => rfl) fun _ => hw
    exact ⟨S, V, hV, he⟩

end aux_sym_5167.AuxNs6291.AuxNs6813
