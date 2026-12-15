import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

namespace Arithmetic2.Parshin.Scheme

theorem polynomial_rings_eq_lem_56 (h_step_hyp_24980 : IsSchemesCurvesEqPred130) (h_step_hyp_54362 : IsSchemesCurvesEqPred376) (h_step_hyp_14696 : IsSchemesCurvesEqPred314)
    (h_step_hyp_1950 : IsSchemesCurvesEqPred154) (h_step_hyp_39694 : WittSubspaceNs1030) (h_step_hyp_5500 : IsArtinGaloisEqPred548) (h_step_hyp_40214 : IsSchemesCurvesEqPred176)
    (h_step_hyp_13118 : IsSchemesCurvesEqPred348) (h_step_hyp_20934 : ArtinGaloisNs2830) (h_step_hyp_41432 : IsArtinGaloisEqPred710) (h_step_hyp_51848 : IsSchemesCurvesEqPred70)
    (h_step_hyp_626 : IsSchemesCurvesEqPred40) (h_step_hyp_12352 : IsMatrixLinearEqPred1614) (h_step_hyp_22806 : IsSchemesCurvesEqPred174) (h_step_hyp_6818 : IsSchemesCurvesEqPred34)
    (h_step_hyp_55598 : IsSchemesCurvesEqPred350) (h_step_hyp_59954 : IsSchemesCurvesEqPred388) (h_step_hyp_32906 : IsSchemesCurvesEqPred366) (h_step_hyp_50064 : IsSchemesCurvesEqPred24)
    (h_step_hyp_63226 : IsSchemesCurvesEqPred320) (h_step_hyp_38024 : IsSchemesCurvesEqPred88) (h_step_hyp_51760 : IsSchemesCurvesEqPred362) (h_step_hyp_22046 : IsSchemesCurvesEqPred306)
    (h_step_hyp_57128 : IsSchemesCurvesEqPred378) (h_step_hyp_61024 : IsSchemesCurvesEqPred236) (h_step_hyp_32852 : IsArtinGaloisEqPred550) (h_step_hyp_52572 : WittSubspaceNs1038) :
    SchemesCurvesStruct36 → CoreArithmeticNs3662.LinearRecurrenceNs64 → (∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g) → IsAbelianHeightsExistsPred270 → IsPrimeSpectrumFinrankLogExistsPred := fun k c sp fb =>
  have h_step_hyp_1316 : ArtinGaloisCoreNs := h_step_hyp_24980
  have h_step_hyp_47698 : InjStruct12 := h_step_hyp_54362 k
  have h_step_hyp_24854 : IdealPrimeStruct12 := h_step_hyp_14696 k
  have h_step_hyp_9962 : LinIndepCardStruct := h_step_hyp_1950
  have h_step_hyp_54912 : CardNatDegStruct := h_step_hyp_39694 k h_step_hyp_1316
  have h_step_hyp_3078 : CombinatoricsGraphNs40 := h_step_hyp_5500 h_step_hyp_1316 h_step_hyp_54912
  have h_step_hyp_63292 : CombinatoricsGraphNs42 := h_step_hyp_40214
  have h_step_hyp_15978 : MvpolyPolyAbsStruct2 := h_step_hyp_13118
  have h_step_hyp_22102 : Closed2 := h_step_hyp_20934 h_step_hyp_1316 h_step_hyp_15978
  have h_step_hyp_31878 : CoreArithmeticNs1128 := h_step_hyp_41432
  have h_step_hyp_17864 : SchemeStruct70 := h_step_hyp_51848 k
  have h_step_hyp_61018 : ConvexMeasureNs1584 := h_step_hyp_626 k h_step_hyp_1316 h_step_hyp_47698 h_step_hyp_24854 h_step_hyp_31878 h_step_hyp_17864
  have h_step_hyp_19814 : WittSubspaceNs1084 := h_step_hyp_12352 k h_step_hyp_1316 h_step_hyp_9962 h_step_hyp_61018
  have h_step_hyp_26162 : SchemesCurvesStruct48 := h_step_hyp_22806 k h_step_hyp_1316
  have h_step_hyp_41242 : SchemesCurvesStruct162 := h_step_hyp_6818 k
  have h_step_hyp_28870 : PolynomialRingsNs24 := h_step_hyp_55598 k
  have h_step_hyp_53536 : IsSchemesCurvesIffPred38 := h_step_hyp_59954 c k
  have h_step_hyp_58160 : IsFinrankLinIndepSubmoduleIffPred := h_step_hyp_32906 c h_step_hyp_28870 h_step_hyp_53536
  have h_step_hyp_34192 : SchemesCurvesStruct98 := h_step_hyp_50064
  have h_step_hyp_50698 : IsSumIffPred22 := h_step_hyp_63226 h_step_hyp_1316 h_step_hyp_15978 h_step_hyp_28870 h_step_hyp_34192
  have h_step_hyp_7436 : IsFinPlaceIffPred2 := h_step_hyp_38024 h_step_hyp_1316 h_step_hyp_3078 h_step_hyp_63292 h_step_hyp_22102 h_step_hyp_58160 h_step_hyp_50698
  have h_step_hyp_6024 : IsPolyNormIntegralLePred2 := h_step_hyp_51760 k
  have h_step_hyp_33566 : IsSchemesCurvesLePred4 := h_step_hyp_22046 c k h_step_hyp_6024
  have h_step_hyp_31514 : IsMvpolyPolyFinrankIffPred := h_step_hyp_57128 h_step_hyp_28870
  have h_step_hyp_13462 : SchemesCurvesStruct124 := h_step_hyp_61024 k
  have h_step_hyp_37874 : TowerConstants := h_step_hyp_32852 c k
  h_step_hyp_52572 k h_step_hyp_19814 h_step_hyp_26162 h_step_hyp_41242 h_step_hyp_28870 h_step_hyp_58160 h_step_hyp_7436 h_step_hyp_33566 h_step_hyp_31514 h_step_hyp_13462 h_step_hyp_37874 sp fb

end Arithmetic2.Parshin.Scheme
