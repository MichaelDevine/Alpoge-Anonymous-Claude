import Proofs.Submodule.FinrankSubmoduleLinearMap5
import Proofs.Finset.AlgHomFinsetEqZero
import Proofs.Polynomial.PolyMatrixFinrankLe2
import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero3
import Proofs.IntermediateField.IntermediateFieldPolyLinIndepNeZero
import Proofs.Finsupp.AlgHomFinsuppComapEq
import Proofs.Derivation.DerivationFinrankSubmodule2
import Proofs.IntermediateField.IntermediateFieldPolyLinIndepEq
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq18
import Proofs.IntermediateField.IntermediateFieldAlgHomFinsetEq
import Proofs.Submodule.FinrankSubmoduleEq
import Proofs.Submodule.SubmoduleFinsetFinsuppLe
import Proofs.IntermediateField.IntermediateFieldDerivationPoly18
import Proofs.Derivation.DerivationKaehlerLinearMap2
import Proofs.IntermediateField.IntermediateFieldDerivationPoly24
import Proofs.IntermediateField.IntermediateFieldDerivationAlgHom7
import Proofs.Derivation.DerivationSubmoduleLinearMapMem
import Proofs.Finset.AlgHomFinsetSumNeZero
import Proofs.Derivation.DerivationLaurentAlgHomEq
import Proofs.LaurentSeries.LaurentIdealLocalRing
import Proofs.IntermediateField.IntermediateFieldFinrankAlgHom
import Proofs.IntermediateField.IntermediateFieldDerivationRingHomEq2
import Proofs.Norm.AlgHomNormFinsetEq
import Proofs.IntermediateField.IntermediateFieldSubmoduleAlgHom6
import Proofs.Derivation.DerivationLaurentFinrankEqZero
import Proofs.Galois.GaloisSubmoduleLocalRingEq
import Proofs.General.AlgHom16
import Proofs.General.AlgHomSubalgebraSubring
import Proofs.Derivation.DerivationFinrankSubmoduleIff
import Proofs.IntermediateField.IntermediateFieldAlgHom7
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom14
import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero4
import Proofs.Derivation.DerivationAlgHomNe
import Proofs.Submodule.SubmoduleMod4
import Proofs.Submodule.FinrankSubmoduleAlgHom
import Proofs.Finsupp.AlgHomFinsuppNonempty
import Proofs.General.AlgHom12
import Proofs.IntermediateField.IntermediateFieldMod9
import Proofs.IntermediateField.IntermediateFieldPolyFinrankNeZero4
import Proofs.Ideal.IdealLocalRingAlgHomEq
import Proofs.Submodule.FinrankSubmoduleLinearMapMem2
import Proofs.Finsupp.FinsuppMod3
import Proofs.IntermediateField.IntermediateFieldFinrankAlgHomEq
import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq6
import Proofs.Finset.AlgHomFinsetSumLt
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleEq6
import Proofs.Submodule.FinrankSubmoduleLinearMapIff
import Proofs.General.AlgHom17
import Proofs.Derivation.DerivationAlgHomFinsuppNe
import Proofs.IntermediateField.IntermediateFieldFinrankAlgHomEq2
import Proofs.Derivation.DerivationKaehlerSubmoduleEq2
import Proofs.LaurentSeries.LaurentAlgHomFinsetEq
import Proofs.General.AuxLemmas766
import Proofs.Derivation.DerivationLaurentRingHomEqZero
import Proofs.Derivation.DerivationLaurentAlgHomNeZero
import Proofs.Submodule.SubmoduleLinearMapFinsetLe2
import Proofs.Submodule.SubmoduleLinearMapRingHom3
import Proofs.General.AuxLemmas785
import Proofs.Ideal.IdealLocalRingEq
import Proofs.Submodule.FinrankSubmoduleFinset3
import Proofs.IntermediateField.IntermediateFieldFinrankRingHomEq3
import Proofs.LaurentSeries.LaurentLinearMapAlgHomEqZero
import Proofs.Submodule.TraceSubmoduleLinearMap2
import Proofs.LinearMap.LinearMapIdealAlgHomNeZero
import Proofs.Submodule.TraceSubmoduleLinearMapMem
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler13
import Proofs.Ideal.IdealLocalRingRingHomIff
import Proofs.IntermediateField.IntermediateFieldPolyAlgHomMem2
import Proofs.Finset.FinsetSumNeZero2
import Proofs.Submodule.FinrankSubmoduleLinearMap9
import Proofs.General.AuxLemmas924
import Proofs.Valuation.ValuationPolyIdealEq
import Proofs.IntermediateField.IntermediateFieldPolyLinIndepNeZero2
import Proofs.Valuation.ValuationPolyIdealNe

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_20052 : AuxNs2638 := by
  have h_step_19346 : intermediateFieldAlgHomDef_10 := aux_lem_20323
  have h_step_50329 : derivationAlgHomDef_3 := aux_lem_10370
  have h_step_7209 : intermediateFieldDerivationAlgHomDef_7 := aux_lem_16467
  have h_step_853 : auxDef_9116 := aux_lem_29539
  have h_step_3979 : auxDef_7063 := aux_lem_12161 h_step_19346
  obtain ⟨h_step_50928, h_step_2903, h_step_44537, h_step_20828, h_step_24995⟩ := aux_lem_1569 h_step_3979
  have h_step_30433 : algHomDef_121 := aux_lem_15595 h_step_3979 h_step_19346 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_32877 : algHomDef_190 := aux_lem_21827 h_step_3979 h_step_19346 h_step_50928 h_step_20828
  have h_step_53286 : auxDef_6208 := aux_lem_15375 h_step_32877 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_16115 : auxDef_2960 := aux_lem_16135 h_step_3979 h_step_50928 h_step_20828
  have h_step_25371 : finsetDef_314 := aux_lem_24173 h_step_16115 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_12151 : finsetDef_17 := aux_lem_30078 h_step_25371 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995
  have h_step_3976 : intermediateFieldFinrankAlgHomDef_7 := aux_lem_15619 h_step_12151 h_step_19346 h_step_50928 h_step_2903 h_step_44537 h_step_20828
    h_step_24995 h_step_30433
  have h_step_16376 : auxDef_9554 := aux_lem_15615 h_step_3976 h_step_50928 h_step_44537
  have h_step_54059 : algHomDef_188 := aux_lem_3455 h_step_32877 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_51644 : auxDef_4706 := aux_lem_13001 h_step_50928 h_step_2903 h_step_44537
  obtain ⟨h_step_51782, h_step_44356⟩ := aux_lem_23591 h_step_51644 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995 h_step_30433
    h_step_54059
  have h_step_37885 : intermediateFieldFinrankAlgHomDef_8 := aux_lem_26028 h_step_19346 h_step_51644 h_step_51782 h_step_44356 h_step_50928 h_step_2903 h_step_44537
    h_step_20828 h_step_16376 h_step_12151
  have h_step_56039 : intermediateFieldFinrankAlgHomDef_3 := aux_lem_19311 h_step_37885 h_step_3976 h_step_51782 h_step_44356 h_step_19346 h_step_16376 h_step_50928
  have h_step_34933 : auxDef_6839 := aux_lem_17151 h_step_56039 h_step_16376 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_22837 : finrankDef_69 := aux_lem_24954 h_step_37885 h_step_56039 h_step_34933 h_step_51782 h_step_44356 h_step_51644 h_step_16376 h_step_50928
    h_step_2903 h_step_44537 h_step_20828 h_step_12151
  have h_step_35059 : finrankDef_16 := aux_lem_29054 h_step_12151 h_step_51782 h_step_44356 h_step_51644 h_step_50928 h_step_2903
    h_step_44537 h_step_20828 h_step_24995 h_step_30433
  have h_step_6114 : finrankDef_9 := aux_lem_22370 h_step_35059 h_step_22837 h_step_51782 h_step_44356 h_step_34933 h_step_51644 h_step_12151 h_step_50928 h_step_2903
    h_step_44537 h_step_20828 h_step_30433 h_step_24995
  have h_step_55714 : linearMapDef_10 := aux_lem_11217 h_step_6114 h_step_51782 h_step_44356 h_step_51644 h_step_34933 h_step_16376 h_step_50928
    h_step_2903 h_step_44537 h_step_20828
  obtain ⟨h_step_32470, h_step_2111⟩ := aux_lem_17166 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_30433 h_step_24995
  have h_step_30114 : laurentAlgHomDef_11 := aux_lem_18695 h_step_32470 h_step_2111 h_step_50928 h_step_2903 h_step_44537 h_step_20828
    h_step_30433
  have h_step_12122 : algHomDef_171 := aux_lem_26771 h_step_3979 h_step_16115 h_step_32877 h_step_50928 h_step_2903 h_step_44537 h_step_20828
    h_step_19346
  have h_step_9965 : auxDef_7911 := aux_lem_25452 h_step_19346 h_step_50329 h_step_7209
  have h_step_37893 : derivationDef_38 := aux_lem_4224 h_step_19346 h_step_50329
  have h_step_36599 : derivationAlgHomDef_9 := aux_lem_17222 h_step_12122 h_step_19346 h_step_9965 h_step_50928 h_step_2903 h_step_44537
    h_step_20828 h_step_30433 h_step_16115
  have h_step_4890 : derivationAlgHomFinsetDef := aux_lem_9232 h_step_36599 h_step_32470 h_step_2111 h_step_30114
    h_step_9965 h_step_37893 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_30433
  have h_step_39224 : auxDef_4293 := aux_lem_22833 h_step_16376 h_step_56039 h_step_4890 h_step_30114 h_step_37893 h_step_50928 h_step_2903
    h_step_44537 h_step_20828 h_step_24995
  have h_step_36464 : auxDef_10702 := aux_lem_16652 h_step_4890 h_step_30114 h_step_37893 h_step_50928 h_step_24995 h_step_39224 h_step_9965
    h_step_2903 h_step_44537 h_step_20828
  have h_step_5473 : auxDef_1102 := aux_lem_27715 h_step_30114 h_step_2111 h_step_32470 h_step_4890 h_step_37893
    h_step_9965 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_30433
  have h_step_4963 : auxDef_6746 := aux_lem_7751 h_step_37893
  obtain ⟨h_step_648, h_step_41264, h_step_2974⟩ := aux_lem_5565 h_step_30114 h_step_32470 h_step_2111 h_step_5473
    h_step_36464 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_30433 h_step_24995
  have h_step_30875 : auxDef_7927 := aux_lem_7992 h_step_30114 h_step_32470 h_step_4890 h_step_5473 h_step_37893 h_step_50928
    h_step_24995 h_step_2903 h_step_44537 h_step_20828
  have h_step_35638 : traceSubmoduleLinearMapDef := aux_lem_11986
  have h_step_40822 : submoduleLinearMapDef_13 := aux_lem_18053 h_step_35638
  have h_step_11245 : linearMapDef_104 := aux_lem_4916 h_step_35638 h_step_30114 h_step_32470 h_step_2111 h_step_4890
    h_step_37893 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_30433 h_step_24995
  have h_step_52715 : finsetSumDef_14 := aux_lem_24626 h_step_16376 h_step_40822 h_step_11245 h_step_35638 h_step_6114 h_step_54059 h_step_51644
    h_step_51782 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995 h_step_12151 h_step_4963
  have h_step_9999 : linearMapFinsetSumDef_5 := aux_lem_20732 h_step_52715 h_step_648 h_step_41264 h_step_39224 h_step_36464 h_step_50928 h_step_2903
    h_step_44537 h_step_20828
  have h_step_1151 : AuxNs266 := aux_lem_24652 h_step_55714 h_step_9999 h_step_6114 h_step_648 h_step_41264 h_step_2974 h_step_36464
    h_step_51644 h_step_12151 h_step_32470 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995 h_step_30433
  have h_step_24971 : finrankDef_45 := aux_lem_5442 h_step_1151 h_step_6114 h_step_9999 h_step_51644 h_step_51782 h_step_648
    h_step_41264 h_step_2974 h_step_36464 h_step_12151 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995
  have h_step_47714 : finrankDef_19 := aux_lem_7466 h_step_9965 h_step_37893 h_step_36464 h_step_51644 h_step_39224 h_step_4890
    h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995
  have h_step_34817 : auxDef_12509 := aux_lem_31097 h_step_6114 h_step_24971 h_step_47714 h_step_54059 h_step_51644
    h_step_51782 h_step_44537
  have h_step_16232 : auxDef_6064 := aux_lem_10473 h_step_34817 h_step_54059 h_step_51644 h_step_51782 h_step_44537
  have h_step_42870 : auxDef_12901 := aux_lem_2164 h_step_34933 h_step_16376 h_step_51644 h_step_50928
  obtain ⟨h_step_48672, h_step_23103, h_step_2792⟩ := aux_lem_26705 h_step_34817 h_step_16232 h_step_42870 h_step_51782 h_step_44356 h_step_51644
    h_step_34933 h_step_16376 h_step_50928 h_step_9965 h_step_53286
  have h_step_53836 : finsetDef_38 := aux_lem_17518 h_step_16376 h_step_34817 h_step_48672 h_step_12151 h_step_51644
    h_step_42870 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_9965
  have h_step_53362 : intermediateFieldDef_28 := aux_lem_789 h_step_34817 h_step_16232 h_step_48672 h_step_56039 h_step_51644 h_step_34933 h_step_16376 h_step_50928
    h_step_9965 h_step_2903 h_step_44537 h_step_20828
  have h_step_19823 : aux_decl_755 := aux_lem_7482 h_step_51644 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_33609 : auxDef_2102 := aux_lem_21251 h_step_19823 h_step_34817 h_step_48672 h_step_42870 h_step_51644 h_step_51782 h_step_50928
    h_step_9965
  have h_step_28700 : algHomDef_201 := aux_lem_27980 h_step_853 h_step_3979 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_22986 : auxDef_7198 := aux_lem_14902 h_step_853 h_step_28700 h_step_16232 h_step_36464 h_step_50928 h_step_2903 h_step_44537 h_step_20828
    h_step_24995 h_step_9965
  have h_step_21405 : auxDef_4813 := aux_lem_5169 h_step_19346
  have h_step_51253 : intermediateFieldDef_82 := aux_lem_15179 h_step_19346
  have h_step_5489 : algHomDef_252 := aux_lem_19238 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995
  have h_step_10723 : finrankFinsetSumDef := aux_lem_29822 h_step_5489 h_step_56039 h_step_53836 h_step_16376 h_step_54059 h_step_32877 h_step_50928
    h_step_2903 h_step_44537 h_step_20828
  have h_step_50373 : algHomDef_229 := aux_lem_10909 h_step_5489 h_step_10723 h_step_51644 h_step_50928 h_step_2903 h_step_44537 h_step_20828
    h_step_24995
  have h_step_8669 : normFinsetSumDef := aux_lem_14658 h_step_10723 h_step_5489 h_step_12122 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995
    h_step_30433 h_step_12151
  have h_step_36624 : polyLinearMapFinsetDef := aux_lem_21417 h_step_10723 h_step_5489 h_step_8669 h_step_12122 h_step_30433 h_step_50928
    h_step_2903 h_step_44537 h_step_20828 h_step_12151
  have h_step_48808 : auxDef_13867 := aux_lem_13118 h_step_10723 h_step_5489 h_step_16232 h_step_36464 h_step_9965 h_step_50329 h_step_39224
    h_step_4890 h_step_30114 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995 h_step_16376
  have h_step_15883 : intermediateFieldDef_39 := aux_lem_14320 h_step_34817 h_step_16232 h_step_48672 h_step_23103 h_step_51253 h_step_10723 h_step_5489
    h_step_48808 h_step_56039 h_step_51644 h_step_16376 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_12359 : AuxNs6409 := aux_lem_7802 h_step_19346
  have h_step_31295 : auxDef_7317 := aux_lem_5483 h_step_19346
  have h_step_23161 : algHomComapDef_5 := aux_lem_27483 h_step_3979 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_24995
    h_step_12122 h_step_32877 h_step_5489
  have h_step_6314 : derivationAlgHomDef_36 := aux_lem_26907 h_step_50329 h_step_7209
  have h_step_13637 : finrankAlgHomComapDef := aux_lem_13894 h_step_6314 h_step_36464 h_step_37893 h_step_20828 h_step_50928 h_step_2903 h_step_44537
    h_step_24995 h_step_30433 h_step_53286 h_step_39224 h_step_32470 h_step_4890 h_step_30114 h_step_23161 h_step_51644 h_step_51782
    h_step_34817 h_step_16232 h_step_48672 h_step_44356 h_step_9965
  have h_step_33964 : auxDef_9614 := aux_lem_2350 h_step_48672 h_step_53286 h_step_13637 h_step_6314
    h_step_23161 h_step_36464 h_step_34817 h_step_39224 h_step_9965
  have h_step_28196 : auxDef_5780 := aux_lem_12623 h_step_50928 h_step_2903 h_step_44537 h_step_20828
  have h_step_28356 : auxDef_11835 := aux_lem_21964 h_step_28196 h_step_19346
  have h_step_9546 : galoisAlgHomDef := aux_lem_17435 h_step_10723 h_step_5489 h_step_12151 h_step_28196 h_step_8669 h_step_50928
    h_step_2903 h_step_44537 h_step_20828
  have h_step_47241 : algHomDef_12 := aux_lem_4146 h_step_9546 h_step_10723 h_step_5489 h_step_28196 h_step_30114 h_step_2111
    h_step_32470 h_step_50928 h_step_2903 h_step_44537 h_step_20828 h_step_30433
  exact
    { aux_sym_7194 := h_step_50928
      aux_sym_3120 := h_step_2903
      fld_124 := h_step_44537
      aux_sym_1768 := h_step_20828
      fld_1474 := h_step_24995
      aux_sym_7926 := h_step_30433
      fld_2726 := h_step_16376
      fld_2902 := h_step_34933
      fld_1799 := h_step_54059
      fld_2430 := h_step_53286
      aux_sym_5160 := h_step_56039
      aux_sym_4124 := h_step_9965
      fld_949 := h_step_37893
      fld_1753 := h_step_51782
      aux_sym_3971 := h_step_51644
      aux_sym_3234 := h_step_34817
      fld_1093 := h_step_16232
      fld_2544 := h_step_22986
      aux_sym_675 := h_step_28700
      fld_2096 := h_step_30114
      fld_1823 := h_step_32470
      fld_1145 := h_step_2111
      fld_264 := h_step_4890
      fld_775 := h_step_5473
      fld_504 := h_step_4963
      fld_1305 := h_step_52715
      fld_1103 := h_step_30875
      aux_sym_982 := h_step_1151
      fld_520 := h_step_12151
      fld_2416 := h_step_53836
      fld_2777 := h_step_10723
      fld_1711 := h_step_5489
      aux_sym_1956 := h_step_48808
      fld_606 := h_step_8669
      fld_1410 := h_step_36624
      fld_2124 := h_step_9546
      inertia := h_step_47241
      fld_1290 := h_step_12122
      aux_sym_5631 := h_step_19823
      fld_1789 := h_step_15883
      fld_1594 := h_step_31295
      aux_sym_2980 := h_step_12359
      fld_2046 := h_step_33964
      aux_sym_3803 := h_step_23161
      fld_2782 := h_step_13637
      fld_1076 := h_step_6314
      fld_2163 := h_step_28196
      fld_1310 := h_step_28356
      fld_1197 := h_step_36464
      fld_2813 := h_step_21405
      fld_1821 := h_step_51253
      fld_2548 := h_step_648
      fld_2770 := h_step_41264
      fld_1124 := h_step_2974
      fld_544 := h_step_42870
      fld_1690 := h_step_48672
      fld_2718 := h_step_23103
      fld_1456 := h_step_2792
      fld_1930 := h_step_53362
      fld_2876 := h_step_33609
      fld_2275 := h_step_50373
      fld_2684 := h_step_50329
      fld_1995 := h_step_7209 }

end aux_sym_5167.AuxNs6291
