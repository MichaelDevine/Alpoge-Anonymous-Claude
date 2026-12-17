import Proofs.General.AuxLemmas868
import Proofs.General.AuxLemmas759
import Proofs.Topology.ComplexTendstoNhdsEq
import Proofs.Topology.TendstoNhdsFilter14
import Proofs.Finset.FinsetEq5
import Proofs.Polynomial.PolyComplexTendstoEq5
import Proofs.Polynomial.PolyComplexTendsto3
import Proofs.Topology.ComplexTendstoEventually
import Proofs.Polynomial.PolyComplexTendstoIff
import Proofs.Convex.ConvexPolyComplexLe
import Proofs.Polynomial.PolyComplexFilterEq4
import Proofs.Polynomial.PolyComplexFilter6
import Proofs.Polynomial.PolyComplexDeriv2
import Proofs.Polynomial.PolyComplexEventually5
import Proofs.Polynomial.PolyComplexEventually4
import Proofs.Polynomial.PolyComplexEventually6
import Proofs.Polynomial.PolyComplexTendstoIff2
import Proofs.Polynomial.PolyMatrixDetLt2
import Proofs.Convex.ConvexMvpolyPolyEq
import Proofs.Topology.Continuous2
import Proofs.Topology.ComplexFilterContinuousEq
import Proofs.Polynomial.PolyComplexEventuallyEq3
import Proofs.Topology.ComplexTendstoEventuallyLe2
import Proofs.Topology.TendstoEventuallyNhds12
import Proofs.Polynomial.PolyComplexNormEq2
import Proofs.Polynomial.PolyComplexEventuallyEq2
import Proofs.Topology.ContinuousFinsetListLe
import Proofs.Polynomial.PolyMatrixDet26
import Proofs.Polynomial.PolyComplexTendsto2
import Proofs.Topology.ComplexEventuallyFrequentlyEq
import Proofs.Topology.ComplexFilterContinuous5
import Proofs.Polynomial.PolyComplexEventuallyEq4
import Proofs.Polynomial.PolyComplexEventually2
import Proofs.Polynomial.PolyComplexAnalytic5
import Proofs.Analytic.ComplexAnalyticTendstoNeZero3
import Proofs.Topology.ComplexTendstoEventuallyEq3

namespace aux_sym_5167.aux_sym_7962.AuxNs5779

theorem aux_sym_7389 : AuxNs5867 where
  aux_sym_6177 := aux_lem_12365
  aux_sym_4888 := aux_lem_26311
  aux_sym_1774 := aux_lem_4216
  aux_sym_6301 := aux_lem_12315
  aux_sym_900 := aux_lem_21425
  aux_sym_8283 := aux_lem_30351
  aux_sym_6138 := aux_lem_20768
  nested := aux_lem_8986
  infinity := aux_lem_6321
  aux_sym_10737 := aux_lem_10029
  aux_sym_4124 := aux_lem_32946
  aux_sym_7662 := aux_lem_4559
  aux_sym_7158 := aux_lem_25437
  aux_sym_451 := aux_lem_30554
  aux_sym_6109 := AuxNs1329
  aux_sym_8102 := aux_lem_26159
  aux_sym_1261 := aux_lem_28043
  aux_sym_3278 := aux_lem_12257
  aux_sym_5887 := aux_lem_11024
  aux_sym_4516 := aux_lem_2857
  aux_sym_1138 := aux_lem_17094
  aux_sym_3702 := aux_lem_3418
  aux_sym_8824 := aux_lem_30582
  aux_sym_8094 := aux_lem_30731
  aux_sym_4606 := aux_lem_30874
  separated := aux_lem_26372
  aux_sym_3603 := aux_lem_3288
  aux_sym_695 := aux_lem_27426
  aux_sym_10385 := aux_lem_17915
  aux_sym_10193 := aux_lem_19673
  aux_sym_6105 := aux_lem_22716
  aux_sym_1941 := aux_lem_14573
  aux_sym_4517 := aux_lem_9069

theorem aux_sym_6138 : complexAnalyticEventuallyDef_20 := aux_sym_7389.aux_sym_6138 aux_sym_7389.aux_sym_1774

theorem aux_sym_8102 (aux_sym_8186 : AuxNs263) : mvpolyComplexEventuallyDef_5 :=
  aux_sym_7389.aux_sym_8102 aux_sym_8186 (aux_sym_7389.aux_sym_10737 aux_sym_7389.aux_sym_1774 (aux_sym_7389.infinity aux_sym_7389.aux_sym_1774))

theorem aux_lem_10904 (aux_sym_8186 : AuxNs263) : continuousDef_8 := by
  have aux_sym_6177 : continuousDef_24 := aux_sym_7389.aux_sym_6177 Order.aux_sym_7389.aux_sym_10906
  have aux_sym_4888 : AuxNs6016 := aux_sym_7389.aux_sym_4888 Order.aux_sym_7389.aux_sym_1356 Order.aux_sym_7389.aux_sym_4349
  have aux_sym_1774 : polyComplexEventuallyDef_2 := aux_sym_7389.aux_sym_1774
  have aux_sym_6301 : auxDef_8737 := aux_sym_7389.aux_sym_6301 aux_sym_4888 aux_sym_1774
  have aux_sym_900 : AuxNs4590 := aux_sym_7389.aux_sym_900
  have aux_sym_8283 : complexContinuousNormDef_3 := aux_sym_7389.aux_sym_8283
  have aux_sym_6138 : complexAnalyticEventuallyDef_20 := aux_sym_7389.aux_sym_6138 aux_sym_1774
  have nested : complexAnalyticEventuallyDef_17 := aux_sym_7389.nested aux_sym_6177 aux_sym_1774 aux_sym_900 aux_sym_8283
  have infinity : complexContinuousNormDef := aux_sym_7389.infinity aux_sym_1774
  have aux_sym_10737 : aux_decl_857 := aux_sym_7389.aux_sym_10737 aux_sym_1774 infinity
  have aux_sym_4124 : auxDef_7911 := aux_sym_7389.aux_sym_4124 infinity aux_sym_10737
  have aux_sym_7662 : auxDef_5234 := aux_sym_7389.aux_sym_7662 aux_sym_10737
  have aux_sym_7158 : complexEventuallyNhdsDef := aux_sym_7389.aux_sym_7158 aux_sym_10737 aux_sym_7662
  have aux_sym_451 : complexEventuallyNhdsDef_2 := aux_sym_7389.aux_sym_451 aux_sym_10737 aux_sym_7662
  have aux_sym_6109 : auxDef_1866 := aux_sym_7389.aux_sym_6109 aux_sym_1774
  have aux_sym_1261 : continuousDef_16 := aux_sym_7389.aux_sym_1261
  have aux_sym_3278 : continuousDef_2 := aux_sym_7389.aux_sym_3278
  have aux_sym_5887 : auxDef_8011 := aux_sym_7389.aux_sym_5887 AuxNs102.aux_sym_3050 aux_sym_10737 aux_sym_7662 aux_sym_7158
  have aux_sym_4516 : eventuallyNhdsContinuousDef := aux_sym_7389.aux_sym_4516 AuxNs102.aux_sym_3050 aux_sym_10737 aux_sym_7662
  have aux_sym_1138 : auxDef_6677 := aux_sym_7389.aux_sym_1138 AuxNs102.aux_sym_3050 Order.aux_sym_7389.aux_sym_10906 aux_sym_4516
  have aux_sym_3702 : complexExpDef_2 := aux_sym_7389.aux_sym_3702 aux_sym_1774 aux_sym_10737 aux_sym_6109
  have aux_sym_8824 : nhdsFinsetCardDef := aux_sym_7389.aux_sym_8824 AuxNs102.aux_sym_3050 aux_sym_1774 aux_sym_10737 aux_sym_7662 aux_sym_7158
  have aux_sym_8094 : continuousDef_17 := aux_sym_7389.aux_sym_8094 aux_sym_900
  have aux_sym_4606 : auxDef_10291 := aux_sym_7389.aux_sym_4606 aux_sym_10737
  have separated : AuxNs264 := aux_sym_7389.separated
    AuxNs102.aux_sym_3050 aux_sym_1774 aux_sym_10737 aux_sym_7662 aux_sym_7158 aux_sym_451 aux_sym_4606
  have aux_sym_3603 : complexEventuallyNhdsDef_24 := aux_sym_7389.aux_sym_3603 AuxNs102.aux_sym_3050 aux_sym_8824 separated
  have aux_sym_695 : nhdsDef_2 := aux_sym_7389.aux_sym_695
    AuxNs102.aux_sym_3050 aux_sym_6177 aux_sym_6109 aux_sym_1261 aux_sym_4516 aux_sym_3702 aux_sym_8824 aux_sym_8094
  have aux_sym_10385 : complexContinuousDef_9 := aux_sym_7389.aux_sym_10385 aux_sym_1774 aux_sym_1261 (AuxNs896.aux_lem_220 aux_sym_8186).fld_749 (AuxNs896.aux_lem_220 aux_sym_8186).family aux_sym_695
  have aux_sym_10193 : complexAnalyticEventuallyDef_15 := aux_sym_7389.aux_sym_10193
    aux_sym_6177 aux_sym_1774 aux_sym_900 aux_sym_8283 aux_sym_6109 aux_sym_1261 aux_sym_3702 aux_sym_8824 aux_sym_8094 aux_sym_3603
  have aux_sym_6105 : complexAnalyticEventuallyDef_13 := aux_sym_7389.aux_sym_6105
    AuxNs102.aux_sym_3050 aux_sym_6177 aux_sym_6138 nested aux_sym_6109 aux_sym_1261 aux_sym_3702 aux_sym_8824
  have aux_sym_1941 : complexEventuallyNhdsDef_21 := aux_sym_7389.aux_sym_1941
    aux_sym_6109 aux_sym_1261 aux_sym_695 aux_sym_10385 aux_sym_10193 aux_sym_6105
  have aux_sym_4517 : continuousDef_7 := aux_sym_7389.aux_sym_4517
    aux_sym_6301 aux_sym_4124 aux_sym_5887 aux_sym_3278 aux_sym_1138 aux_sym_1941
  exact aux_lem_32087 aux_sym_6301 aux_sym_4124 aux_sym_5887 aux_sym_3278 aux_sym_1138 aux_sym_1941 aux_sym_4517

end aux_sym_5167.aux_sym_7962.AuxNs5779
