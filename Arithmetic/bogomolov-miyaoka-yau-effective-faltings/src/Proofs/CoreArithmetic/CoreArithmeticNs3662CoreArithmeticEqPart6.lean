import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

namespace Arithmetic2.CoreArithmeticNs3662

theorem core_arithmetic_eq_lem_4668 (s : ArtinGaloisStruct528) (c : LinearRecurrenceNs64) : DegStruct10 := by
  have h_step_hyp_7134 : SubmoduleStruct8 := s.sub
  have h_step_hyp_19930 : MatrixDetSumStruct4 := s.val_fld_3128
  have h_step_hyp_24094 : SubmoduleSumStruct8 := s.common h_step_hyp_7134 h_step_hyp_19930
  have h_step_hyp_3482 : SubmoduleStruct62 := s.inter h_step_hyp_24094
  have h_step_hyp_35696 : SubmoduleStruct18 := s.val_fld_3910 h_step_hyp_7134
  have h_step_hyp_42198 : FinrankSubmoduleStruct16 := s.val_fld_1236 h_step_hyp_7134 h_step_hyp_19930 h_step_hyp_24094 h_step_hyp_35696
  have h_step_hyp_47864 : SubmoduleMatrixDetStruct := s.val_fld_2496 h_step_hyp_19930 h_step_hyp_24094
  have h_step_hyp_54940 : GaloisStruct28 := s.level
  have h_step_hyp_7712 : ArtinGaloisStruct482 := s.move
  have h_step_hyp_26038 : ArtinGaloisStruct592 := s.extend c h_step_hyp_54940
  have h_step_hyp_39994 : ArtinGaloisStruct626 := s.restr c h_step_hyp_26038
  have h_step_hyp_8412 : ArtinGaloisStruct644 := s.deriv_norm_eventually_lem c h_step_hyp_39994
  have h_step_hyp_32292 : ArtinGaloisStruct586 := s.residue c h_step_hyp_39994
  have h_step_hyp_49616 : ArtinGaloisStruct672 := s.conj c h_step_hyp_54940 h_step_hyp_39994
  have h_step_hyp_548 : ArtinGaloisStruct52 := s.both c h_step_hyp_54940 h_step_hyp_39994 h_step_hyp_8412
  have h_step_hyp_36042 : ArtinGaloisStruct434 := s.map₂ h_step_hyp_54940 h_step_hyp_548
  have h_step_hyp_38044 : ArtinGaloisStruct54 := s.off c h_step_hyp_39994 h_step_hyp_8412
  have h_step_hyp_31014 : ArtinGaloisStruct660 := s.finite c h_step_hyp_54940 h_step_hyp_39994
  have h_step_hyp_53250 : ArtinGaloisStruct618 := s.val_fld_2324 c h_step_hyp_54940 h_step_hyp_39994 h_step_hyp_8412 h_step_hyp_31014 h_step_hyp_38044
  have h_step_hyp_44394 : FinrankStruct122 := s.sum c h_step_hyp_39994 h_step_hyp_8412 h_step_hyp_38044 h_step_hyp_53250
  have h_step_hyp_60848 : ArtinGaloisStruct622 := s.frame c h_step_hyp_39994 h_step_hyp_8412
  have h_step_hyp_55070 : ArtinGaloisStruct544 := s.product c h_step_hyp_54940 h_step_hyp_39994 h_step_hyp_8412 h_step_hyp_53250 h_step_hyp_44394
  have h_step_hyp_8040 : ArtinGaloisStruct114 := s.inv c h_step_hyp_54940 h_step_hyp_39994 h_step_hyp_8412 h_step_hyp_7712 h_step_hyp_49616 h_step_hyp_31014 h_step_hyp_53250 h_step_hyp_44394
  have h_step_hyp_18846 : ArtinGaloisStruct310 := s.core_arithmetic_prop_of_prime_lem_8 c h_step_hyp_54940 h_step_hyp_39994 h_step_hyp_8412 h_step_hyp_49616
  have h_step_hyp_22706 : ArtinGaloisStruct36 := by
    intro Ω V V' _ _ _ _ _ b
    exact ⟨h_step_hyp_7134 Ω V b, h_step_hyp_19930 Ω V b, h_step_hyp_24094 Ω V b, h_step_hyp_3482 Ω V b, h_step_hyp_35696 Ω V V' b, h_step_hyp_42198 Ω V b,
      h_step_hyp_47864 Ω V b⟩
  have h_step_hyp_8288 : ArtinGaloisStruct258 := by
    intro L Ω _ _ _ t hb
    exact { val_fld_2324 := h_step_hyp_53250 L Ω t hb, map₂ := h_step_hyp_36042 L Ω t hb, both := h_step_hyp_548 L Ω t hb, off := h_step_hyp_38044 L Ω t hb
            finite := h_step_hyp_31014 L Ω t hb, product := h_step_hyp_55070 L Ω t hb, move := h_step_hyp_7712 L Ω t hb
            conj := h_step_hyp_49616 L Ω t hb, inv := h_step_hyp_8040 L Ω t hb, residue := h_step_hyp_32292 L Ω t hb
            deriv_norm_eventually_lem := h_step_hyp_8412 L Ω t hb, level := h_step_hyp_54940 L Ω t hb, core_arithmetic_prop_of_prime_lem_8 := h_step_hyp_18846 L Ω t hb
            card_le_lem_860 := fun N => by
              obtain ⟨hc, π, hπ⟩ := h_step_hyp_39994 L Ω t hb N
              exact ⟨hc, π, hπ.1, hπ.2.1, hπ.2.2, h_step_hyp_44394 L Ω t hb N π hπ, h_step_hyp_60848 L Ω t hb N π hπ⟩ }
  have h_step_hyp_60036 : SubmoduleStruct86 := s.val_fld_218 h_step_hyp_22706 h_step_hyp_8288
  have h_step_hyp_23736 : LinIndepStruct2 := s.val_fld_3458 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036
  have h_step_hyp_29456 : SubmoduleStruct34 := s.val_fld_594 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036 h_step_hyp_23736
  have h_step_hyp_27550 : SubmoduleStruct48 := s.val_fld_3544 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_23736
  have h_step_hyp_8588 : SubmoduleStruct30 := s.dProd h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_23736
  have h_step_hyp_62338 : SubmoduleStruct38 := s.val_fld_1928 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_27550
  have h_step_hyp_24766 : SubmoduleStruct78 := s.val_fld_6746 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_62338
  have h_step_hyp_22488 : SubmoduleStruct42 := s.val_fld_1062 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_8588 h_step_hyp_62338 h_step_hyp_24766
  have h_step_hyp_33924 : SubmoduleStruct24 := s.val_fld_4516 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_29456
  have h_step_hyp_24470 : LinIndepMatrixStruct := s.val_fld_5960 h_step_hyp_22706 h_step_hyp_8288
  have h_step_hyp_19096 : LinIndepSumStruct8 := s.val_fld_1678 h_step_hyp_22706 h_step_hyp_8288 c h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_24470
  have h_step_hyp_26348 : LinIndepStruct6 := s.val_fld_130 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_24470
  have h_step_hyp_10322 : LinIndepSubmoduleStruct6 := s.val_fld_3140 h_step_hyp_22706 h_step_hyp_8288 c h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_29456
  have h_step_hyp_32198 : FinrankSubmoduleStruct20 := s.val_fld_5948 h_step_hyp_22706 h_step_hyp_8288 c h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_29456 h_step_hyp_26348 h_step_hyp_10322
  have h_step_hyp_13442 : FinrankSubmoduleStruct10 := s.val_fld_2670 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_29456 h_step_hyp_62338 h_step_hyp_33924 h_step_hyp_22488 h_step_hyp_32198
  have h_step_hyp_39706 : SubmoduleStruct6 := s.matrixLinearDef_1080 h_step_hyp_22706 h_step_hyp_8288 h_step_hyp_60036 h_step_hyp_23736 h_step_hyp_29456 h_step_hyp_62338 h_step_hyp_24766 h_step_hyp_33924 h_step_hyp_13442
  refine ⟨h_step_hyp_22706, h_step_hyp_8288, ?_⟩
  intro L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _
  exact ⟨h_step_hyp_60036 L Ω t hb V V' V'', h_step_hyp_23736 L Ω t hb V V' V'', h_step_hyp_29456 L Ω t hb V V' V'',
    h_step_hyp_27550 L Ω t hb V V' V'', h_step_hyp_62338 L Ω t hb V V' V'', h_step_hyp_24766 L Ω t hb V V' V'',
    h_step_hyp_22488 L Ω t hb V V' V'', h_step_hyp_8588 L Ω t hb V V' V'', h_step_hyp_13442 L Ω t hb V V' V'',
    h_step_hyp_33924 L Ω t hb V V' V'', h_step_hyp_39706 L Ω t hb V V' V'', h_step_hyp_24470 L Ω t hb V V' V'',
    h_step_hyp_19096 L Ω t hb V V' V''⟩

end Arithmetic2.CoreArithmeticNs3662
