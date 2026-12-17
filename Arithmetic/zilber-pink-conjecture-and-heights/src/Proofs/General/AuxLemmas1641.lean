import Proofs.General.AuxDefs62
import Proofs.General.AuxDefs57
import Proofs.General.AuxDefs68
import Proofs.General.AuxDefs58
import Proofs.General.AuxDefs66
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero9
import Proofs.MvPolynomial.MvpolyMatrixRingHomExists3
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero18
import Proofs.MvPolynomial.MvpolyMatrixSubgroupEq
import Proofs.Matrix.MatrixDetFinrank16
import Proofs.Matrix.MatrixTraceSubmoduleLt2
import Proofs.Matrix.MatrixTraceSubmoduleEqZero3

set_option autoImplicit false
namespace aux_sym_2832.aux_sym_5475
open aux_sym_9078 aux_sym_9078.aux_sym_5475
theorem aux_lem_5668 (r : AuxNs5479) (e : Ext) : auxDef_63 ∧ auxDef_7488 ∧ auxDef_11421 :=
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
  ⟨aux_sym_8470, h_step_38610, h_step_55378⟩
end aux_sym_2832.aux_sym_5475
namespace AuxNs1671.AuxNs4002
open aux_sym_6671
theorem aux_decl_347 : aux_sym_2832.aux_sym_5475.auxDef_63 ∧ aux_sym_2832.aux_sym_5475.auxDef_7488 ∧ aux_sym_2832.aux_sym_5475.auxDef_11421 := aux_sym_2832.aux_sym_5475.aux_lem_5668 (AuxNs3166.aux_lem_12628 ⟨⟩) (AuxNs3166.aux_lem_11346 ⟨⟩)
theorem aux_sym_8060 : aux_sym_2281.auxDef_2992 := aux_sym_2281.MatrixTraceNs10.aux_lem_12873 (AuxNs3166.aux_lem_31696 ⟨⟩) (AuxNs3166.aux_lem_28979 ⟨⟩) (AuxNs3166.aux_lem_27959 ⟨⟩) (AuxNs3166.aux_lem_9904 ⟨⟩) (AuxNs3166.aux_lem_1049 ⟨⟩)
theorem aux_sym_1139 : aux_sym_2281.auxDef_3747 := aux_sym_2281.MatrixTraceNs6.aux_sym_1139 (AuxNs3166.aux_lem_31696 ⟨⟩) (AuxNs3166.aux_lem_28979 ⟨⟩)
theorem aux_sym_8210 : aux_sym_2902.linearMapDef_113 := aux_sym_2902.AuxNs2056.aux_sym_8210 (AuxNs3166.aux_lem_31696 ⟨⟩) (AuxNs3166.aux_lem_28979 ⟨⟩) aux_sym_8060 aux_sym_1139
theorem aux_sym_1539 : aux_sym_2902.auxDef_6171 := aux_sym_2902.AuxNs2056.aux_sym_1539 (AuxNs3166.aux_lem_31696 ⟨⟩) (AuxNs3166.aux_lem_4039 ⟨⟩)
theorem aux_sym_6922 : aux_sym_2902.auxDef_5028 := aux_sym_2902.AuxNs2056.aux_sym_6922
  (AuxNs3166.aux_lem_31696 ⟨⟩) (AuxNs3166.aux_lem_4039 ⟨⟩) (AuxNs3166.aux_lem_24675 ⟨⟩) (AuxNs3166.aux_lem_15759 ⟨⟩) (AuxNs3166.aux_lem_17997 ⟨⟩) (AuxNs813.aux_lem_24715 ⟨⟩)
theorem aux_sym_2220 : aux_sym_2902.matrixSubgroupComplexDef_2 := aux_sym_2902.AuxNs2056.aux_sym_6059
  (AuxNs3166.aux_lem_6782 ⟨⟩) (AuxNs3166.aux_lem_8387 ⟨⟩) (AuxNs3166.aux_lem_15575 ⟨⟩) (AuxNs3166.aux_lem_22455 ⟨⟩) (AuxNs3166.aux_lem_29107 ⟨⟩) (AuxNs3166.aux_lem_24675 ⟨⟩)
  (AuxNs3166.aux_lem_17997 ⟨⟩) (AuxNs3166.aux_lem_5190 ⟨⟩) (AuxNs3166.aux_lem_20992 ⟨⟩) (aux_sym_2281.AuxNs3645.aux_sym_7649 aux_sym_8060 aux_sym_1139) (AuxNs813.aux_lem_28796 ⟨⟩)
  (AuxNs813.aux_lem_24715 ⟨⟩)
theorem aux_decl_339 : aux_sym_2902.complexProdDef_12 := aux_sym_2902.AuxNs2664.aux_decl_339 (AuxNs813.aux_lem_32447 ⟨⟩)
theorem aux_decl_409 : aux_sym_2902.complexDef_113 := aux_sym_2902.AuxNs2664.aux_decl_409
  (AuxNs813.aux_lem_26296 ⟨⟩) (AuxNs813.aux_lem_9878 ⟨⟩) (AuxNs813.aux_lem_6423 ⟨⟩) (AuxNs813.aux_lem_24715 ⟨⟩) (AuxNs813.aux_lem_5194 ⟨⟩)
  (AuxNs813.aux_lem_7468 ⟨⟩) (AuxNs813.aux_lem_28796 ⟨⟩) (AuxNs813.aux_lem_3175 ⟨⟩) (AuxNs813.aux_lem_16239 ⟨⟩) (AuxNs813.aux_lem_20745 ⟨⟩)
  (AuxNs813.aux_lem_27751 ⟨⟩) (AuxNs813.aux_lem_13183 ⟨⟩) (AuxNs813.aux_lem_31624 ⟨⟩)
theorem aux_sym_6886 : aux_sym_2902.aux_sym_4958 := aux_sym_2902.AuxNs2664.aux_sym_6886
  (AuxNs813.aux_lem_24715 ⟨⟩) (AuxNs813.aux_lem_3857 ⟨⟩) (AuxNs813.aux_lem_6745 ⟨⟩) (AuxNs813.aux_lem_32447 ⟨⟩) (AuxNs813.aux_lem_5622 ⟨⟩)
  (AuxNs813.aux_lem_30656 ⟨⟩) aux_decl_409 aux_decl_339 aux_sym_2220
theorem aux_lem_3419 : aux_sym_2832.aux_sym_7288.auxDef_1879 := AuxNs3166.aux_lem_28073 ⟨⟩
section
open aux_sym_6671.Z
theorem aux_sym_5449 : Z.complexDef_655 := aux_sym_3900.aux_lem_5274 (AuxNs813.aux_lem_5774 ⟨⟩) aux_sym_2832.aux_sym_7288.K.aux_lem_26566 (AuxNs813.aux_lem_28594 ⟨⟩) (AuxNs813.aux_sym_7851 ⟨⟩) A.aux_decl_349 A.aux_lem_27601 A.aux_lem_28125 A.aux_sym_6495
theorem aux_sym_7594 : Z.AuxNs6879 := AuxNs34.aux_sym_7594 (AuxNs813.aux_lem_17541 ⟨⟩) (AuxNs813.aux_lem_1559 ⟨⟩)
theorem aux_sym_5807 : Z.AuxNs4880 := AuxNs34.aux_sym_5807 (AuxNs813.aux_lem_9656 ⟨⟩) (AuxNs813.aux_lem_27324 ⟨⟩) (AuxNs813.aux_sym_1984 ⟨⟩) A.aux_lem_14740 aux_sym_7594
theorem aux_sym_2410 : Z.complexDef_82 := AuxNs34.aux_sym_2410 (AuxNs813.aux_lem_9656 ⟨⟩) (AuxNs813.aux_lem_27324 ⟨⟩) A.den A.aux_sym_8639
theorem aux_decl_306 : Z.auxDef_6612 :=
  have cn := AuxNs813.aux_lem_9656 ⟨⟩
  have aux_sym_1771 := AuxNs813.aux_lem_27324 ⟨⟩
  have aux_sym_6249 := AuxNs813.aux_lem_28376 ⟨⟩
  have aux_sym_5355 := AuxNs813.aux_lem_20021 ⟨⟩
  aux_sym_360.aux_lem_21445 aux_sym_6867.aux_sym_2774 aux_sym_6867.aux_sym_7368 A.aux_decl_349 aux_sym_1771 aux_sym_5355 cn (AuxNs813.aux_lem_21355 ⟨⟩) L.aux_lem_8125 (AuxNs813.aux_lem_7165 ⟨⟩) (aux_sym_4567.aux_sym_199 cn aux_sym_1771) aux_sym_4567.aux_sym_7148
    (aux_sym_6867.aux_decl_19 cn aux_sym_4567.mid aux_sym_4567.aux_sym_7148) (aux_sym_9554.aux_sym_525 (AuxNs366.aux_lem_9457 cn aux_sym_1771 aux_sym_6249) cn) (aux_sym_6867.aux_sym_7230 (AuxNs366.aux_sym_242 cn aux_sym_1771 aux_sym_6249 (AuxNs813.aux_lem_11156 ⟨⟩))
      (aux_sym_9554.aux_sym_2255 (AuxNs366.low cn aux_sym_1771 aux_sym_6249) (AuxNs366.aux_lem_9457 cn aux_sym_1771 aux_sym_6249) aux_sym_4567.aux_sym_7148 (AuxNs813.aux_lem_21662 ⟨⟩) aux_sym_5355 cn)) (AuxNs34.aux_sym_7063 aux_sym_5355 (AuxNs813.aux_lem_12559 ⟨⟩))
    (MvpolyPolyNs42.aux_sym_5929 (AuxNs813.aux_lem_23241 ⟨⟩) L.aux_lem_6194 L.aux_lem_11768 (AuxNs813.aux_lem_645 ⟨⟩) (AuxNs813.aux_lem_14567 ⟨⟩) (AuxNs813.aux_lem_13477 ⟨⟩)) AuxNs34.aux_sym_7976 aux_sym_5807
end
theorem aux_sym_822 (S : aux_sym_10109) (e : auxDef_37 S) : aux_sym_7375 S := AuxNs813.aux_lem_29248 ⟨⟩ S e (AuxNs813.aux_lem_7823 ⟨⟩ S e) (AuxNs813.aux_lem_11005 ⟨⟩ S)
theorem aux_sym_3763 : aux_sym_4730.auxDef_3040 := AuxNs813.aux_lem_31779 ⟨⟩
theorem aux_sym_2269 : aux_sym_2832.aux_sym_7288.numberFieldRingHomAlgHomDef_14 := AuxNs3166.aux_lem_29667 ⟨⟩
theorem aux_sym_84 : aux_sym_9078.mvpolyIdealComplexDef_48 := AuxNs813.aux_lem_26296 ⟨⟩
theorem aux_sym_1814 (S : aux_sym_10109) (D : AuxStruct54) : H.auxDef_2716 (S.C D) := AuxNs813.aux_lem_11226 ⟨⟩ (AuxNs813.aux_lem_5194 ⟨⟩) (AuxNs813.aux_lem_4920 ⟨⟩) (AuxNs813.aux_lem_32252 ⟨⟩) S D
end AuxNs1671.AuxNs4002
namespace AuxNs1671
open AuxNs4002
theorem aux_lem_4410 : AuxStruct182 := ⟨
  (AuxNs3166.aux_lem_6567 ⟨⟩), (AuxNs3166.aux_lem_10203 ⟨⟩), (AuxNs3166.aux_lem_12905 ⟨⟩), (AuxNs3166.aux_lem_16103 ⟨⟩), (AuxNs3166.aux_lem_30045 ⟨⟩), (AuxNs3166.aux_lem_19467 ⟨⟩),
  aux_decl_347.1, (AuxNs3166.aux_lem_20124 ⟨⟩), (AuxNs3166.aux_lem_28594 ⟨⟩)⟩
theorem aux_lem_6225 : AuxStruct44 := ⟨
  (AuxNs813.aux_lem_9878 ⟨⟩), (AuxNs813.aux_lem_6423 ⟨⟩), (AuxNs813.aux_lem_24715 ⟨⟩), (AuxNs813.aux_lem_5194 ⟨⟩), (AuxNs813.aux_lem_7468 ⟨⟩),
  (AuxNs813.aux_lem_31280 ⟨⟩), (AuxNs813.aux_lem_27947 ⟨⟩), (AuxNs813.aux_lem_29894 ⟨⟩), (AuxNs813.aux_lem_7316 ⟨⟩), (AuxNs813.aux_lem_20496 ⟨⟩),
  (AuxNs813.aux_lem_5283 ⟨⟩), (AuxNs813.aux_lem_5692 ⟨⟩), (AuxNs813.aux_lem_10511 ⟨⟩), (AuxNs813.aux_lem_21001 ⟨⟩), (AuxNs813.aux_lem_26857 ⟨⟩),
  (AuxNs813.aux_lem_1895 ⟨⟩), (AuxNs813.aux_lem_27751 ⟨⟩), (AuxNs813.aux_lem_25270 ⟨⟩), (AuxNs813.aux_lem_25444 ⟨⟩), (AuxNs813.aux_lem_28377 ⟨⟩),
  (AuxNs813.aux_lem_10535 ⟨⟩), (AuxNs813.aux_lem_26233 ⟨⟩), (AuxNs813.aux_lem_14719 ⟨⟩), (AuxNs813.aux_lem_11364 ⟨⟩), (AuxNs813.aux_lem_25946 ⟨⟩),
  (AuxNs813.aux_lem_9656 ⟨⟩), (AuxNs813.aux_lem_31240 ⟨⟩), (AuxNs813.aux_lem_27324 ⟨⟩), (AuxNs813.aux_lem_20021 ⟨⟩),
  (AuxNs813.aux_lem_7797 ⟨⟩), (AuxNs813.aux_lem_21662 ⟨⟩), (AuxNs813.aux_lem_20490 ⟨⟩), (AuxNs5283.aux_lem_5359 ⟨⟩), (AuxNs5283.aux_lem_10710 ⟨⟩),
  (AuxNs813.aux_lem_14567 ⟨⟩), (AuxNs813.aux_lem_28796 ⟨⟩), (AuxNs813.aux_lem_3175 ⟨⟩), (AuxNs813.aux_lem_16239 ⟨⟩),
  (AuxNs813.aux_lem_20745 ⟨⟩), (AuxNs813.aux_lem_3857 ⟨⟩), (AuxNs813.aux_lem_31624 ⟨⟩), (AuxNs813.aux_lem_14610 ⟨⟩)⟩
theorem aux_sym_6483 : AuxStruct119 := ⟨
  (AuxNs813.aux_lem_6745 ⟨⟩), (AuxNs813.aux_lem_32447 ⟨⟩), (AuxNs813.aux_lem_23568 ⟨⟩), aux_sym_8210, aux_sym_1539, aux_sym_6922, aux_sym_2220, aux_decl_339, aux_decl_409, aux_sym_6886,
  (AuxNs813.aux_lem_1559 ⟨⟩), (AuxNs813.aux_lem_9337 ⟨⟩), (AuxNs813.aux_lem_18456 ⟨⟩), (AuxNs813.aux_lem_16371 ⟨⟩),
  (AuxNs813.aux_lem_27032 ⟨⟩), (AuxNs813.aux_lem_7741 ⟨⟩), (AuxNs813.aux_lem_25501 ⟨⟩), (AuxNs813.aux_lem_3614 ⟨⟩), (AuxNs813.aux_lem_31084 ⟨⟩),
  (AuxNs813.aux_lem_14496 ⟨⟩), (AuxNs813.aux_lem_30656 ⟨⟩), (AuxNs813.aux_lem_21337 ⟨⟩), (AuxNs813.aux_lem_23402 ⟨⟩), (AuxNs813.aux_lem_4920 ⟨⟩),
  (AuxNs813.aux_lem_17966 ⟨⟩)⟩
theorem o : AuxStruct4 := ⟨
  (AuxNs813.aux_lem_26201 ⟨⟩), (AuxNs813.aux_lem_30856 ⟨⟩), (AuxNs813.aux_lem_8019 ⟨⟩), (AuxNs813.aux_lem_32863 ⟨⟩), aux_decl_347.2.1, aux_decl_347.2.2,
  (AuxNs5283.aux_lem_9431 ⟨⟩), (AuxNs3166.aux_lem_1062 ⟨⟩), aux_lem_3419, aux_sym_2269, aux_sym_5449, aux_decl_306, aux_sym_5807, aux_sym_7594, aux_sym_2410, aux_sym_6671.Z.A.aux_lem_2220,
  (AuxNs813.aux_lem_26864 ⟨⟩), aux_sym_822, aux_sym_3763, aux_sym_1814, aux_sym_84⟩
end AuxNs1671
