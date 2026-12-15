import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2

namespace CoreArithmeticNs2522.AbelianHeightsNs4

structure CoreArithmeticNs2976 : Prop where
  matrix_linear_eq_lem_5830 : MatrixLinearNs1206
  matrix_linear_eq_lem_1464 : MatrixLinearNs1206 → PolynomialRingsNs180
  matrix_linear_eq_lem_13430 : MatrixLinearNs1206 → MatrixLinearNs1326
  matrix_linear_eq_lem_10620 : MatrixLinearNs1206 → PolynomialRingsNs180 → MatrixLinearNs1326 → CoreArithmeticNs3486
  artinGaloisDef_914 : CoreArithmeticNs3852
  artin_galois_eq_lem_4400 : ArtinGaloisNs808
  compare : MatrixLinearNs1206 → CoreArithmeticNs152
  abelian_heights_eq_lem_210 : MatrixLinearNs1326 → ArtinGaloisNs808 → CoreArithmeticNs152 → AbelianHeightsNs248
  abelian_heights_exists_lem_2 : PolynomialRingsNs180 → MatrixLinearNs1326 → CoreArithmeticNs3852 → AbelianHeightsNs248 → ConvexMeasureNs1498
  core_arithmetic_eq_lem_24566 : CoreArithmeticNs2288
  core_arithmetic_exists_lem_166 : PolynomialRingsNs180 → MatrixLinearNs1326 → CoreArithmeticNs3486 → CoreArithmeticNs2474
  core_arithmetic_eq_lem_23456 : CoreArithmeticNs3444
  abelian_heights_ne_zero_lem_124 : AbelianHeightsNs54
  polynomial_rings_eq_lem_7342 : MatrixLinearNs1326 → CoreArithmeticNs3852 → AbelianHeightsNs248 → PolynomialRingsNs516
  artin_galois_eq_lem_1382 : ArtinGaloisReductionNs
  abelian_heights_eq_lem_2644 : AbelianHeightsNs556
  abelian_heights_prop_lem_502 : MatrixLinearNs1326 → CoreArithmeticNs3852 → AbelianHeightsNs248 → AbelianHeightsNs54 → PolynomialRingsNs516 → ArtinGaloisReductionNs → AbelianHeightsNs556 →
    CoreArithmeticNs500
  core_arithmetic_eq_lem_11024 : AbelianHeightsNs248 → ConvexMeasureNs1498 → CoreArithmeticNs2474 → CoreArithmeticNs3444 → CoreArithmeticNs500 → IsSubmoduleMatrixNeZeroPred
  core_arithmetic_eq_lem_6852 : MatrixLinearNs2020
  MatrixLinearNs2798 : MatrixLinearNs2020 → CoreArithmeticNs48
  inside : MatrixLinearNs2020 → MatrixLinearNs1024
  core_arithmetic_eq_lem_11004 : SchemesCurvesNs854
  schemes_curves_eq_lem_1654 : CoreArithmeticNs3638
  schemes_curves_eq_lem_2054 : MatrixLinearNs1206 → PolynomialRingsNs180 → MatrixLinearNs1326 → SchemesCurvesNs230
  core_arithmetic_eq_lem_20738 : SchemesCurvesNs230 → SchemesCurvesNs98
  schemes_curves_eq_lem_3834 : SchemesCurvesNs230 → ComplexAnalyticNs206
  matrix_exists_lem_196 : SchemesCurvesNs154
  schemes_curves_eq_lem_2016 : SchemesCurvesNs850
  artin_galois_eq_lem_4358 : ArtinGaloisNs3184
  abelian_heights_eq_lem_2602 : CoreArithmeticNs298
  IsCombinatoricsGraphIffPred16 : MatrixLinearNs1326 → CoreArithmeticNs3852 → ArtinGaloisNs808 → CoreArithmeticNs152 → AbelianHeightsNs248 → SchemesCurvesNs854 → CoreArithmeticNs3638 → SchemesCurvesNs230 →
    SchemesCurvesNs98 → CoreArithmeticNs298 → AbelianSetting.AbelianHeightsNs140
  named : AbelianSetting.AbelianHeightsNs140 → ArtinGaloisNs808 → AbelianHeightsNs248 → ConvexMeasureNs1498 → CoreArithmeticNs2288 → AbelianHeightsNs556 → IsSubmoduleMatrixNeZeroPred →
    CoreArithmeticNs48 → MatrixLinearNs1024 → SchemesCurvesNs854 → CoreArithmeticNs3638 → SchemesCurvesNs230 → SchemesCurvesNs98 → ComplexAnalyticNs206 → SchemesCurvesNs154 → SchemesCurvesNs850 →
    ArtinGaloisNs3184 → ExplicitInequalities
  sizes : ConvexMeasureNs2232
  monotone : IsAbelianHeightsLePred2

theorem CoreArithmeticNs2976.core_arithmetic_eq_lem_14858 (h : CoreArithmeticNs2976) : IsComputableEqPred :=
  have ex := h.matrix_linear_eq_lem_1464 h.matrix_linear_eq_lem_5830
  have un := h.matrix_linear_eq_lem_13430 h.matrix_linear_eq_lem_5830
  have co := h.compare h.matrix_linear_eq_lem_5830
  have finrank_exists_lem_34 := h.abelian_heights_eq_lem_210 un h.artin_galois_eq_lem_4400 co
  have pa := h.abelian_heights_exists_lem_2 ex un h.artinGaloisDef_914 finrank_exists_lem_34
  have polynomial_rings_eq_lem_2330 := h.schemes_curves_eq_lem_2054 h.matrix_linear_eq_lem_5830 ex un
  have wo := h.IsCombinatoricsGraphIffPred16 un h.artinGaloisDef_914 h.artin_galois_eq_lem_4400 co finrank_exists_lem_34 h.core_arithmetic_eq_lem_11004 h.schemes_curves_eq_lem_1654 polynomial_rings_eq_lem_2330 (h.core_arithmetic_eq_lem_20738 polynomial_rings_eq_lem_2330) h.abelian_heights_eq_lem_2602
  ⟨wo, h.named wo h.artin_galois_eq_lem_4400 finrank_exists_lem_34 pa h.core_arithmetic_eq_lem_24566 h.abelian_heights_eq_lem_2644
    (h.core_arithmetic_eq_lem_11024 finrank_exists_lem_34 pa (h.core_arithmetic_exists_lem_166 ex un (h.matrix_linear_eq_lem_10620 h.matrix_linear_eq_lem_5830 ex un)) h.core_arithmetic_eq_lem_23456
      (h.abelian_heights_prop_lem_502 un h.artinGaloisDef_914 finrank_exists_lem_34 h.abelian_heights_ne_zero_lem_124 (h.polynomial_rings_eq_lem_7342 un h.artinGaloisDef_914 finrank_exists_lem_34) h.artin_galois_eq_lem_1382 h.abelian_heights_eq_lem_2644))
    (h.MatrixLinearNs2798 h.core_arithmetic_eq_lem_6852) (h.inside h.core_arithmetic_eq_lem_6852) h.core_arithmetic_eq_lem_11004 h.schemes_curves_eq_lem_1654 polynomial_rings_eq_lem_2330 (h.core_arithmetic_eq_lem_20738 polynomial_rings_eq_lem_2330) (h.schemes_curves_eq_lem_3834 polynomial_rings_eq_lem_2330)
    h.matrix_exists_lem_196 h.schemes_curves_eq_lem_2016 h.artin_galois_eq_lem_4358, h.sizes, h.monotone⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
