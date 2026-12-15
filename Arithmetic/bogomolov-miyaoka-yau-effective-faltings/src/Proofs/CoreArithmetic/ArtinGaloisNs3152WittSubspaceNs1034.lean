import Proofs.ArtinGalois.ArtinGaloisNs3152SchemesCurvesEq
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearPred70

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open scoped NNReal

structure WittSubspaceNs1034 : Prop where
  val_fld_380 : IsArtinGaloisEqPred164
  val_fld_4418 : IsArtinGaloisEqPred462
  val_fld_3186 : IsArtinGaloisEqPred2062
  val_fld_416 : IsArtinGaloisEqPred824
  val_fld_2162 : IsArtinGaloisEqPred902
  val_fld_6244 : IsArtinGaloisEqPred496
  val_fld_2358 : IsArtinGaloisEqPred858
  val_fld_1008 : IsWittSubspaceEqPred1024
  val_fld_4294 : IsArtinGaloisEqPred2232
  val_fld_5212 : IsArtinGaloisEqPred980
  val_fld_5782 : IsMatrixLinearEqPred518
  val_fld_5994 : IsArtinGaloisEqPred2014
  val_fld_4776 : IsArtinGaloisEqPred1572
  val_fld_5358 : IsArtinGaloisEqPred342
  val_fld_5910 : IsArtinGaloisEqPred1326
  val_fld_3708 : IsArtinGaloisEqPred134
  val_fld_1232 : IsArtinGaloisEqPred1096
  val_fld_1228 : IsArtinGaloisEqPred2120
  val_fld_4856 : IsArtinGaloisEqPred218
  val_fld_5324 : IsMatrixLinearEqPred1216
  val_fld_2668 : IsWittSubspaceEqPred1540
  val_fld_3042 : IsArtinGaloisEqPred668
  val_fld_4754 : IsArtinGaloisEqPred706
  val_fld_882 : IsArtinGaloisEqPred86
  val_fld_4654 : IsArtinGaloisEqPred2100
  val_fld_6540 : IsArtinGaloisEqPred1232
  val_fld_5650 : IsArtinGaloisEqPred484
  val_fld_6674 : IsPolynomialRingsEqPred1038
  val_fld_4744 : IsArtinGaloisEqPred1100
  val_fld_1288 : IsArtinGaloisEqPred1410
  val_fld_5680 : IsMatrixLinearEqPred804
  val_fld_5442 : IsArtinGaloisEqPred2150
  val_fld_5566 : IsArtinGaloisEqPred568
  val_fld_922 : IsArtinGaloisEqPred1112
  val_fld_1360 : IsArtinGaloisEqPred710
  val_fld_6068 : IsArtinGaloisEqPred1686
  val_fld_4760 : PolynomialRingsBoundsNs4
  val_fld_1046 : IsArtinGaloisEqPred670
  val_fld_572 : IsArtinGaloisEqPred2088
  val_fld_5180 : IsArtinGaloisEqPred40
  val_fld_112 : IsArtinGaloisEqPred1300
  val_fld_4952 : IsMatrixLinearEqPred1534
  val_fld_6700 : IsArtinGaloisEqPred1574
  val_fld_3570 : IsArtinGaloisEqPred6
  val_fld_3584 : IsArtinGaloisEqPred2108
  val_fld_6006 : IsArtinGaloisEqPred956
  val_fld_684 : IsArtinGaloisEqPred80
  val_fld_818 : IsArtinGaloisEqPred634
  val_fld_5368 : IsArtinGaloisEqPred152
  val_fld_4090 : IsCoreArithmeticEqPred1424
  val_fld_3240 : IsArtinGaloisEqPred814
  val_fld_1334 : IsArtinGaloisEqPred2194
  val_fld_980 : IsArtinGaloisEqPred532
  val_fld_4872 : IsArtinGaloisEqPred932
  val_fld_3014 : IsArtinGaloisEqPred664
  val_fld_2692 : IsArtinGaloisEqPred702
  val_fld_6228 : IsMonoNeZeroPred
  val_fld_1002 : IsArtinGaloisEqPred1268
  val_fld_1646 : IsArtinGaloisEqPred1334
  val_fld_770 : IsArtinGaloisEqPred608
  val_fld_238 : IsArtinGaloisEqPred2132
  val_fld_4874 : IsArtinGaloisEqPred574
  val_fld_4592 : IsArtinGaloisEqPred958
  val_fld_5186 : IsArtinGaloisEqPred2234
  val_fld_2996 : IsCoreArithmeticEqPred906
  val_fld_622 : IsArtinGaloisEqPred212
  val_fld_4458 : IsArtinGaloisEqPred44
  val_fld_778 : IsArtinGaloisEqPred2256
  val_fld_4560 : IsAbelianHeightsEqPred346
  val_fld_4026 : IsArtinGaloisEqPred1772
  val_fld_1294 : IsArtinGaloisEqPred1762
  val_fld_2200 : IsArtinGaloisEqPred1660
  val_fld_1250 : IsArtinGaloisEqPred828
  val_fld_4462 : IsArtinGaloisEqPred222
  val_fld_2312 : IsArtinGaloisEqPred604
  val_fld_1458 : IsMatrixLinearEqPred1326
  val_fld_4010 : IsArtinGaloisEqPred290
  val_fld_2092 : IsArtinGaloisEqPred1602
  val_fld_4802 : IsArtinGaloisEqPred1406
  val_fld_3092 : IsArtinGaloisEqPred1838
  val_fld_894 : IsArtinGaloisEqPred1766

theorem core_arithmetic_eq_lem_20250 : IsArtinGaloisEqPred1384 := by
  intro hA hE hN L Ω F _ _ _ _ _ b hb _ X B hB hr
  obtain ⟨S, V, f, hV, hT, hw⟩ := hE L Ω F b hb X B hB hr
  obtain ⟨S', V', hV', hn, hrange, ht⟩ := hN L Ω F b S V hb hV X B f hT
  obtain ⟨sp, par, hM⟩ := hA L Ω F b S' V' hb hV' f X hn fun β hβ => (ht β hβ).elim fun a h => ⟨_, h⟩
  refine ⟨S', ⟨V', sp, par⟩, hM, fun w => ?_, fun β hβ => (ht β hβ).elim fun a h => ⟨a, h.2⟩⟩
  rw [← hw w]
  exact Set.ext_iff.1 hrange w

theorem polynomial_rings_eq_lem_56 (s : WittSubspaceNs1034) (hC : LinearRecurrenceNs64) (hA : DegStruct10) : IsMatrixLinearExistsPred186 ∧ IsMvpolyPolyAbsNeZeroPred ∧ SubmoduleStruct74 := by
  have h_eq_hyp_9228 := s.val_fld_380
  have h_eq_hyp_2618 := s.val_fld_4418
  have h_eq_hyp_2614 := s.val_fld_3186 h_eq_hyp_9228
  have h_eq_hyp_1854 := s.val_fld_416 h_eq_hyp_9228
  have h_eq_hyp_4290 := s.val_fld_2162
  have h_eq_hyp_1818 := s.val_fld_6244
  have h_eq_hyp_1960 := s.val_fld_2358 h_eq_hyp_9228 h_eq_hyp_2614 h_eq_hyp_1818
  have h_step_hyp_32412 := s.val_fld_1008 h_eq_hyp_9228
  have h_eq_hyp_6444 := s.val_fld_4294 h_eq_hyp_4290 h_eq_hyp_1818 h_step_hyp_32412
  have h_eq_hyp_6048 := s.val_fld_5212 h_eq_hyp_1854 h_eq_hyp_4290 h_eq_hyp_1960 h_eq_hyp_6444
  have h_step_hyp_8610 := s.val_fld_5782 hC h_eq_hyp_9228 h_eq_hyp_2618 h_eq_hyp_2614
  have h_eq_hyp_7260 := s.val_fld_5994 h_step_hyp_32412
  have h_eq_hyp_94 := s.val_fld_4776 h_eq_hyp_7260
  have h_eq_hyp_9658 := s.val_fld_5358 hA h_eq_hyp_4290 h_eq_hyp_1818 h_eq_hyp_6444 h_eq_hyp_94
  have h_eq_hyp_572 := s.val_fld_5910 h_eq_hyp_1960 h_eq_hyp_9658
  have h_eq_hyp_2586 := s.val_fld_3708 hA h_eq_hyp_9228 h_eq_hyp_2614 h_eq_hyp_572
  have h_eq_hyp_7366 := s.val_fld_1232 h_eq_hyp_2614 h_eq_hyp_572 h_eq_hyp_1960
  have h_eq_hyp_3758 := s.val_fld_1228 h_eq_hyp_2614 h_eq_hyp_7366 h_eq_hyp_1960
  have h_eq_hyp_990 := s.val_fld_4856 h_eq_hyp_9228 h_eq_hyp_2614
  have h_step_hyp_12012 := s.val_fld_5324 h_eq_hyp_2614 h_eq_hyp_1960 h_step_hyp_32412 h_eq_hyp_6048 h_eq_hyp_572 h_eq_hyp_3758 h_eq_hyp_990
  have h_eq_hyp_6090 := s.val_fld_2668 hC h_eq_hyp_2618 h_step_hyp_12012
  have h_eq_hyp_1268 := s.val_fld_3042 hC h_eq_hyp_2618 h_eq_hyp_2614 h_eq_hyp_1960 h_step_hyp_32412 h_eq_hyp_6048 h_eq_hyp_2586 h_eq_hyp_6090
  have h_eq_hyp_1954 := s.val_fld_4754 hA
  have h_eq_hyp_2276 := s.val_fld_882 hC h_eq_hyp_9228 h_eq_hyp_2618 h_eq_hyp_1960
  have h_eq_hyp_4874 := s.val_fld_4654 hA h_eq_hyp_1268 h_eq_hyp_2276
  have h_eq_hyp_894 := s.val_fld_6540 hC h_eq_hyp_9228 h_eq_hyp_2618 h_eq_hyp_2614 h_eq_hyp_7366
  have h_eq_hyp_7616 := s.val_fld_5650 hC h_eq_hyp_9228 h_eq_hyp_2276 h_eq_hyp_894
  have h_eq_hyp_9412 := s.val_fld_6674 hC h_eq_hyp_9228 h_eq_hyp_2618 h_eq_hyp_2276 h_eq_hyp_7616
  have h_eq_hyp_3700 := s.val_fld_4744
  have h_eq_hyp_7344 := s.val_fld_1288 h_eq_hyp_3700
  have h_step_hyp_3696 := s.val_fld_5680 hC h_eq_hyp_9228 h_eq_hyp_2618 h_eq_hyp_2614 h_step_hyp_32412 h_eq_hyp_572 h_eq_hyp_2276
  have h_eq_hyp_910 := s.val_fld_5442 h_eq_hyp_9228 h_eq_hyp_2614 h_eq_hyp_2276 h_eq_hyp_7344 h_step_hyp_3696
  have h_eq_hyp_7736 := s.val_fld_5566 hC
  have h_eq_hyp_8608 := s.val_fld_922 h_eq_hyp_9228
  have h_step_hyp_41432 := s.val_fld_1360 hC h_eq_hyp_9228 h_eq_hyp_2618 h_eq_hyp_2276 h_eq_hyp_910 h_eq_hyp_7736 h_eq_hyp_8608
  have h_eq_hyp_868 := s.val_fld_6068 hC h_eq_hyp_2618 h_eq_hyp_2276 h_step_hyp_41432
  have h_eq_hyp_9264 := s.val_fld_4760 h_eq_hyp_9412
  have h_step_hyp_1566 := s.val_fld_1046 hC h_eq_hyp_9228 h_eq_hyp_2614 h_eq_hyp_2276 h_eq_hyp_9412 h_step_hyp_41432 h_eq_hyp_8608
  have h_step_hyp_30092 := s.val_fld_572 hC h_eq_hyp_2618 h_eq_hyp_9412 h_step_hyp_1566
  have h_eq_hyp_3628 := s.val_fld_5180 hC h_eq_hyp_2618 h_eq_hyp_2276 h_eq_hyp_9412
  have h_step_hyp_6282 := s.val_fld_112 hC h_eq_hyp_2618 h_eq_hyp_2276 h_eq_hyp_9412
  have h_eq_hyp_5094 := s.val_fld_4952 hC h_eq_hyp_2276 h_eq_hyp_9412 h_step_hyp_41432 h_eq_hyp_9264 h_step_hyp_30092 h_step_hyp_6282
  have h_eq_hyp_4266 := s.val_fld_6700 hC h_eq_hyp_9228 h_eq_hyp_2614 h_step_hyp_32412 h_eq_hyp_2276 h_eq_hyp_9412 h_eq_hyp_5094
  have h_eq_hyp_3210 := s.val_fld_3570 h_eq_hyp_2276
  have h_eq_hyp_7656 := s.val_fld_3584 hC
  have h_eq_hyp_6358 := s.val_fld_6006 hC h_eq_hyp_2618 h_eq_hyp_2586 h_eq_hyp_2276 h_eq_hyp_9412 h_eq_hyp_868 h_eq_hyp_3210 h_eq_hyp_7656
  have h_eq_hyp_7408 := s.val_fld_684 hC h_eq_hyp_2276 h_eq_hyp_9412 h_eq_hyp_6358
  have h_card_hyp_68 := s.val_fld_818 hC h_eq_hyp_2276 h_eq_hyp_9412 h_eq_hyp_7408
  have h_eq_hyp_926 := s.val_fld_5368 hC h_eq_hyp_2276 h_eq_hyp_9412 h_card_hyp_68
  have h_eq_hyp_9124 := s.val_fld_4090 hC h_eq_hyp_2276 h_eq_hyp_9412 h_eq_hyp_4266 h_eq_hyp_7408 h_card_hyp_68 h_eq_hyp_926
  have h_eq_hyp_2132 := s.val_fld_3240 hC
  have h_eq_hyp_6756 := s.val_fld_1334 hC h_eq_hyp_2276 h_eq_hyp_2132
  have h_eq_hyp_7090 := s.val_fld_980 hC h_eq_hyp_2276
  have h_eq_hyp_4066 := s.val_fld_4872 hC h_eq_hyp_2276 h_eq_hyp_6756 h_eq_hyp_7090
  have h_eq_hyp_2574 := s.val_fld_3014 h_eq_hyp_3628
  have h_eq_hyp_152 := s.val_fld_2692 h_eq_hyp_2618 h_eq_hyp_9412 h_step_hyp_30092 h_eq_hyp_926
  have h_step_hyp_42626 := s.val_fld_6228 hC h_eq_hyp_9412 h_step_hyp_30092 h_eq_hyp_3628 h_eq_hyp_7408 h_eq_hyp_9124 h_eq_hyp_2574 h_eq_hyp_152
  have h_eq_hyp_4004 := s.val_fld_1002 hC h_eq_hyp_2618 h_step_hyp_12012 h_eq_hyp_2276 h_eq_hyp_4874 h_eq_hyp_7408 h_eq_hyp_4066 h_step_hyp_42626
  have h_eq_hyp_2308 := s.val_fld_1646
  have h_eq_hyp_2708 := s.val_fld_770 h_eq_hyp_9228 h_eq_hyp_2618 h_eq_hyp_2614
  have h_eq_hyp_806 := s.val_fld_238 h_eq_hyp_2618
  have h_eq_hyp_6806 := s.val_fld_4874 hC
  have h_eq_hyp_1490 := s.val_fld_4592 hC h_eq_hyp_2276
  have h_eq_hyp_3020 := s.val_fld_5186 hC h_eq_hyp_2618 h_eq_hyp_2614 h_eq_hyp_6048 h_step_hyp_8610 h_eq_hyp_2276 h_eq_hyp_2308 h_eq_hyp_2708
    h_eq_hyp_806 h_eq_hyp_6806 h_eq_hyp_1490
  have h_step_hyp_35382 := s.val_fld_2996 hC h_eq_hyp_2276 h_eq_hyp_9412
  have h_eq_hyp_6950 := s.val_fld_622 hC h_eq_hyp_2618 h_eq_hyp_2276 h_eq_hyp_9412 h_step_hyp_35382
  have h_eq_hyp_3482 := s.val_fld_4458 hC
  have h_eq_hyp_5012 := s.val_fld_778 hC h_eq_hyp_2276 h_eq_hyp_9412 h_eq_hyp_4266 h_eq_hyp_3482
  have h_eq_hyp_4114 := s.val_fld_4560 hC h_eq_hyp_2276 h_eq_hyp_9412 h_eq_hyp_4266 h_eq_hyp_6950 h_eq_hyp_3482 h_eq_hyp_5012
  have h_eq_hyp_348 := s.val_fld_4026 hC h_eq_hyp_9412 h_step_hyp_30092 h_eq_hyp_3482
  have h_eq_hyp_9250 := s.val_fld_1294 h_eq_hyp_9412 h_eq_hyp_6358
  have h_eq_hyp_1966 := s.val_fld_2200 h_eq_hyp_9412 h_eq_hyp_4114 h_eq_hyp_348 h_eq_hyp_9250
  have h_eq_hyp_4512 := s.val_fld_1250 h_eq_hyp_9412 h_eq_hyp_1966
  have h_eq_hyp_208 := core_arithmetic_eq_lem_20250 h_eq_hyp_4004 h_eq_hyp_3020 h_eq_hyp_4512
  have h_eq_hyp_3588 := s.val_fld_4462 hC h_eq_hyp_2276
  have h_eq_hyp_7140 := s.val_fld_2312 hC h_eq_hyp_3482
  have h_step_hyp_18150 := s.val_fld_1458
  have h_eq_hyp_4716 := s.val_fld_4010 hA h_eq_hyp_2618 h_eq_hyp_1954
  have h_eq_hyp_7996 := s.val_fld_2092 hC hA h_eq_hyp_9228 h_eq_hyp_2614 h_eq_hyp_1954
  have h_eq_hyp_1650 := s.val_fld_4802 hA h_eq_hyp_1954
  have h_eq_hyp_6032 := s.val_fld_3092 hC hA h_eq_hyp_9228 h_eq_hyp_2614 h_eq_hyp_6048 h_eq_hyp_7366 h_eq_hyp_1954 h_eq_hyp_3482 h_eq_hyp_7996
    h_eq_hyp_1650
  have h_eq_hyp_7182 := s.val_fld_894 hA h_eq_hyp_1954 h_eq_hyp_208 h_eq_hyp_3588 h_eq_hyp_7140 h_eq_hyp_4716 h_eq_hyp_6032
  refine ⟨fun L Ω F _ _ _ _ _ _ t ht _ C => ⟨fun b => ?_, h_eq_hyp_7182 L Ω F t ht C⟩,
    fun L Ω F _ _ _ _ _ _ t ht _ X b S M hM => h_eq_hyp_3588 L Ω F b.1 (h_eq_hyp_1954 L Ω t ht b) X S M hM,
    fun L Ω F _ _ _ _ _ _ t ht b w z hw => ?_⟩
  · obtain ⟨B, hB, hr, hγ⟩ := h_eq_hyp_7140 L Ω F t ht C
    obtain ⟨S, M, hM, hw, -⟩ := h_eq_hyp_208 L Ω F b.1 (h_eq_hyp_1954 L Ω t ht b) C.X B hB hr
    exact ⟨S, M, hM, h_step_hyp_18150 L Ω F t ht C b B S M hγ hw⟩
  · have hb := h_eq_hyp_1954 L Ω t ht b
    have hfin := (hC.artinGaloisDef_748 Ω F z ((h_eq_hyp_2618 L Ω F b.1 hb w z).2 hw).2.2.1).1
    refine ⟨((h_eq_hyp_1960 L Ω F b.1 hb w z hw).2.2 inferInstance).2, fun a => h_step_hyp_12012 L Ω F b.1 hb w z a hw hfin,
      h_eq_hyp_1268 L Ω F b.1 hb w z hw, ?_⟩
    obtain ⟨S, V, e, hV, he⟩ := h_step_hyp_8610 L Ω F b.1 hb Unit (fun _ => w) (fun _ => z)
      (fun _ _ _ => rfl) fun _ => hw
    exact ⟨S, V, hV, he⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
