import Proofs.ConvexMeasure.WittSubspaceNs138AbelianHeightsNs166

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Order MatrixLinearNs110

def IsCoreArithmeticEqPred900 : Prop := CoreArithmeticNs134 → IsContExistsPred10

def IsCoreArithmeticEqPred2722 : Prop := CoreArithmeticNs134 → IsContSumLePred → IsContLtPred4 → IsContLtPred

def IsCoreArithmeticEqPred2150 : Prop := CoreArithmeticNs134 → IsContSumLePred → ContSumIntegralStruct → IsContLtPred → IsAbsEventuallyPred6

def IsCoreArithmeticEqPred2206 : Prop := CoreArithmeticNs134 → MvpolyPolyConvexStruct → IsSubadditiveTensorNorm → IsLogExistsPred → IsContSumLePred → IsMvpolyPolyLogHeightNeZeroPred4 → IsAbsEventuallyPred6 → IsAbsSumLePred34

def IsCoreArithmeticEqPred3056 : Prop := CoreArithmeticNs134 → AbsStruct86 → IsWittSubspaceExistsPred2 → IsAbsSumLePred34 → IsConvexMeasureExistsPred8

def IsCoreArithmeticEqPred3064 : Prop := CoreArithmeticNs134 → PolynomialRingsNs518 → IsMvpolyPolyFinrankExistsPred48 → Order.WittSubspaceNs58 → ArtinGaloisNs1702 → ConvexMeasureStruct122

def IsCoreArithmeticEqPred1202 : Prop := CoreArithmeticNs134 → IsMvpolyPolyConvexEventuallyPred → ArtinGaloisNs1996 → ArtinGaloisNs1702 → IsContExistsPred10 → IsConvexMeasureExistsPred8 → ConvexMeasureStruct122 → IsCoreArithmeticEqPred1630

def IsCoreArithmeticEqPred486 : Prop := CoreArithmeticNs134 → IsContExistsPred10 → IsCoreArithmeticEqPred1514

def IsCoreArithmeticEqPred1746 : Prop := CoreArithmeticStruct136 → ContStruct2 → ContConvexStruct

def IsCoreArithmeticEqPred508 : Prop := ContConvexStruct → ContAbsStruct → IsDiffOnDiffContEventuallyPred

def IsCoreArithmeticEqPred2590 : Prop := CoreArithmeticNs134 → IsContExistsPred10 → IsAnalyticOrderSumProdEqPred

def IsCoreArithmeticEqPred2090 : Prop := CoreArithmeticNs134 → IsContExistsPred10 → IsConvexMeasureFrequentlyPred

def IsCoreArithmeticEqPred572 : Prop := IsDiffOnDiffContEventuallyPred → IsAnalyticOrderSumProdEqPred → IsAnalyticOrderProdExistsPred

def IsCoreArithmeticEqPred1788 : Prop := ArtinGaloisNs1702 → IsAnalyticOrderSumProdEqPred → IsConvexMeasureFrequentlyPred → IsAnalyticOrderProdExistsPred → IsProdEqPred4

def IsCoreArithmeticEqPred484 : Prop := CoreArithmeticNs134 → IsAbsExistsPred272 → IsContExpNormExistsPred2 → ArtinGaloisNs1702 → IsDiffOnDiffContEventuallyPred → IsAnalyticOrderSumProdEqPred → IsContProdEqPred

structure WittSubspaceNs1034 : Prop where
  polynomial_rings_le_of_finrank_log_lem : ArtinGaloisNs1702
  val_fld_4028 : IsCoreArithmeticEqPred900
  val_fld_3272 : IsCoreArithmeticEqPred2722
  val_fld_5030 : IsCoreArithmeticEqPred2150
  val_fld_2554 : IsCoreArithmeticEqPred2206
  val_fld_5612 : IsCoreArithmeticEqPred3056
  val_fld_5082 : IsCoreArithmeticEqPred3064
  val_fld_648 : IsCoreArithmeticEqPred1202
  val_fld_5576 : IsCoreArithmeticEqPred486
  val_fld_4336 : ContStruct2
  val_fld_3794 : IsCoreArithmeticEqPred1746
  val_fld_960 : ContAbsStruct
  val_fld_994 : IsCoreArithmeticEqPred508
  val_fld_6364 : IsCoreArithmeticEqPred2590
  val_fld_2298 : IsCoreArithmeticEqPred2090
  val_fld_1520 : IsCoreArithmeticEqPred572
  val_fld_1284 : IsCoreArithmeticEqPred1788
  val_fld_6426 : IsCoreArithmeticEqPred484

structure CoreArithmeticStruct240 : Prop where
  level : ArtinGaloisNs1702
  abs_ne_zero_of_mvpoly_poly_lem_22 : IsContExistsPred10
  bound : IsCoreArithmeticEqPred1630
  val_fld_6756 : IsCoreArithmeticEqPred1514
  IsAbsExistsPred328 : IsProdEqPred4
  combinatoricsGraphDef_72 : IsContProdEqPred
  val_fld_1702 : ContConvexStruct
  family : ContAbsStruct

theorem core_arithmetic_prop_lem_3836 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) (o : Order.WittSubspaceNs1034) (h_step_hyp_46738 : IsAbsExistsPred272) (h_step_hyp_43894 : IsContExpNormExistsPred2)
    (h : WittSubspaceNs1034) : CoreArithmeticStruct240 := by
  have val_fld_6686 : Order.CoreArithmeticStruct136 := o.val_fld_6686
  have val_fld_4694 : Order.DiffOnDiffNormStruct := o.val_fld_4694
  have logNorm : Order.DerivLogNormStruct := o.logNorm
  have val_fld_4964 : Order.HasSumDerivLogStruct := o.val_fld_4964 val_fld_4694 logNorm
  have val_fld_2038 : Order.HasSumNormAbsStruct := o.val_fld_2038
  have val_fld_6104 : Order.HasSumLogNormStruct := o.val_fld_6104 val_fld_4964 val_fld_2038
  have val_fld_6292 : Order.IsIntegrableNormSumNePred := o.val_fld_6292 witt_subspace_eq_of_mvpoly_poly_lem_350
  have val_fld_1214 : Order.IsDerivLogFrequentlyPred := o.val_fld_1214
  have mass : Order.ConvexMeasureNs760 := o.mass val_fld_6292 val_fld_1214
  have val_fld_340 : Order.IsContIntegrableNormFrequentlyPred := o.val_fld_340
  have sumDef_630 : Order.IsMvpolyPolyLogHeightNeZeroPred4 := o.sumDef_630 val_fld_6292 mass val_fld_340
  have val_fld_3266 : Order.IsNcardAbsExistsPred30 := o.val_fld_3266
  have partition : Order.IsSumExistsPred6 := o.partition
  have val_fld_2202 : Order.IsDiffOnDiffTendstoEventuallyPred2 := o.val_fld_2202 witt_subspace_eq_of_mvpoly_poly_lem_350
  have val_fld_2070 : Order.FinrankMeasurableSubmoduleStruct4 := o.val_fld_2070
  have val_fld_3158 : Order.IsMvpolyPolyConvexEventuallyPred := o.val_fld_3158 witt_subspace_eq_of_mvpoly_poly_lem_350
  have abelianHeightsDef_108 : Order.PolynomialRingsNs518 := o.abelianHeightsDef_108 witt_subspace_eq_of_mvpoly_poly_lem_350
  have core_arithmetic_eq_lem_18432 : Order.IsMvpolyPolyFinrankExistsPred48 := o.core_arithmetic_eq_lem_18432 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_2070
  have limit : Order.WittSubspaceNs58 := o.limit witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_3158 val_fld_2202
  have generic : Order.ArtinGaloisNs1996 := o.generic witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_3158
  have val_fld_4518 : Order.MvpolyPolyConvexStruct := o.val_fld_4518 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_3158
  have val_fld_4500 : Order.AbsStruct86 := o.val_fld_4500 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4518 val_fld_4694 val_fld_3266
  have shrink : Order.IsWittSubspaceExistsPred2 := o.shrink witt_subspace_eq_of_mvpoly_poly_lem_350
  have gauge : Order.IsSubadditiveTensorNorm := o.gauge witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4518 val_fld_6104 partition
  have connection : Order.IsLogExistsPred := o.connection val_fld_4518 val_fld_6104
  have val_fld_5900 : Order.IsContSumLePred := o.val_fld_5900 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4518
  have matrixLinearDef_348 : Order.IsContLtPred4 := o.matrixLinearDef_348 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4518 val_fld_5900
  have val_fld_4992 : Order.ContSumIntegralStruct := o.val_fld_4992
  have polynomial_rings_le_of_finrank_log_lem : ArtinGaloisNs1702 := h.polynomial_rings_le_of_finrank_log_lem
  have val_fld_4028 : IsContExistsPred10 := h.val_fld_4028 witt_subspace_eq_of_mvpoly_poly_lem_350
  have val_fld_3272 : IsContLtPred := h.val_fld_3272 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_5900 matrixLinearDef_348
  have val_fld_5030 : IsAbsEventuallyPred6 := h.val_fld_5030 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_5900 val_fld_4992 val_fld_3272
  have val_fld_2554 : IsAbsSumLePred34 := h.val_fld_2554 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4518 gauge connection val_fld_5900 sumDef_630 val_fld_5030
  have val_fld_5612 : IsConvexMeasureExistsPred8 := h.val_fld_5612 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4500 shrink val_fld_2554
  have val_fld_5082 : ConvexMeasureStruct122 := h.val_fld_5082 witt_subspace_eq_of_mvpoly_poly_lem_350 abelianHeightsDef_108 core_arithmetic_eq_lem_18432 limit polynomial_rings_le_of_finrank_log_lem
  have val_fld_648 : IsCoreArithmeticEqPred1630 := h.val_fld_648 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_3158 generic polynomial_rings_le_of_finrank_log_lem val_fld_4028 val_fld_5612 val_fld_5082
  have val_fld_5576 : IsCoreArithmeticEqPred1514 := h.val_fld_5576 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4028
  have val_fld_4336 : ContStruct2 := h.val_fld_4336
  have val_fld_3794 : ContConvexStruct := h.val_fld_3794 val_fld_6686 val_fld_4336
  have val_fld_960 : ContAbsStruct := h.val_fld_960
  have val_fld_994 : IsDiffOnDiffContEventuallyPred := h.val_fld_994 val_fld_3794 val_fld_960
  have val_fld_6364 : IsAnalyticOrderSumProdEqPred := h.val_fld_6364 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4028
  have val_fld_2298 : IsConvexMeasureFrequentlyPred := h.val_fld_2298 witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4028
  have val_fld_1520 : IsAnalyticOrderProdExistsPred := h.val_fld_1520 val_fld_994 val_fld_6364
  have val_fld_1284 : IsProdEqPred4 := h.val_fld_1284 polynomial_rings_le_of_finrank_log_lem val_fld_6364 val_fld_2298 val_fld_1520
  have val_fld_6426 : IsContProdEqPred := h.val_fld_6426 witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_46738 h_step_hyp_43894 polynomial_rings_le_of_finrank_log_lem val_fld_994 val_fld_6364
  exact ⟨polynomial_rings_le_of_finrank_log_lem, val_fld_4028, val_fld_648, val_fld_5576, val_fld_1284, val_fld_6426, val_fld_3794, val_fld_960⟩

end Arithmetic2.MilnorWood.WittSubspaceNs138
