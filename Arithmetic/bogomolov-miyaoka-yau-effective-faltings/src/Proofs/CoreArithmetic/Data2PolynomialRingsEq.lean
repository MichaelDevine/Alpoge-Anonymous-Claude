import Proofs.ArtinGalois.Data2SumProdStruct

namespace Arithmetic2.Parshin.Data2

open CoreArithmeticNs3662

theorem polynomial_rings_eq_lem_56 (h1 : IsArtinGaloisEqPred1992) (h2 : IsMatrixLinearEqPred570) (h3 : IsArtinGaloisEqPred1082) (h4 : IsArtinGaloisEqPred968) (h5 : IsMatrixLinearEqPred1636) (core_arithmetic_eq_lem_23628 : IsArtinGaloisEqPred1294)
    (h7 : ConvexMeasureNs1516) (h_dvd_hyp_98 : CoreArithmeticNs720) (h_eq_hyp_32 : IsMatrixLinearEqPred1006) (h_step_hyp_48100 : IsArtinGaloisEqPred486) (h_step_hyp_13094 : IsArtinGaloisEqPred1522) (h12 : IsCoreArithmeticEqPred2788)
    (h13 : IsArtinGaloisEqPred936) (h_step_hyp_27294 : IsArtinGaloisEqPred2142) (h_norm_lt_hyp_10 : IsArtinGaloisEqPred194) (h_norm_lt_hyp_22 : IsArtinGaloisEqPred1940) (h_le_hyp_4630 : IsMatrixLinearEqPred90) (h_step_hyp_41014 : IsArtinGaloisEqPred698) (h_eq_hyp_1574 : IsArtinGaloisEqPred354)
    (h_le_hyp_11598 : IsArtinGaloisEqPred2196) (h21 : IsArtinGaloisEqPred852) (h_step_hyp_13280 : IsCoreArithmeticEqPred1928) (h23 : IsArtinGaloisEqPred628) (h_le_hyp_12202 : IsWittSubspaceEqPred1214) (h_le_hyp_6742 : IsArtinGaloisEqPred1858) (h_step_hyp_31432 : IsArtinGaloisEqPred1452)
    (h_eq_hyp_3496 : PolynomialRingsBoundsNs4) (h_eq_hyp_7938 : IsArtinGaloisEqPred640) (h_step_hyp_53966 : IsWittSubspaceLtPred18) (h_le_hyp_10858 : IsSchemesCurvesEqPred132) (h31 : IsSchemesCurvesEqPred26) (h32 : IsArtinGaloisEqPred2130)
    (h_step_hyp_36580 : IsArtinGaloisEqPred370) (complex_analytic_lt_lem_12 : IsMatrixLinearEqPred1262) (h_step_hyp_20874 : IsMatrixLinearEqPred36) (h_eq_hyp_8478 : IsMatrixLinearEqPred822) (h_dvd_hyp_30 : IsCoreArithmeticEqPred520) (h_le_hyp_14880 : IsCoreArithmeticEqPred1626)
    (h_eq_hyp_7130 : IsArtinGaloisEqPred944) :
    ArtinGaloisNs206 → IsCoreArithmeticEqPred2592 → Val.CoreArithmeticNs134 → WittSubspaceNs2.WittSubspaceNs188 → LinearRecurrenceNs8.CoreArithmeticNs134 → CoreArithmeticNs48.CoreArithmeticNs134 → Local2 → PolynomialRingsNs368 → SchemesCurvesGaloisNs ∧ IsMvpolyPolyExistsPred216 := fun k n v p t s l f =>
  have h_step_hyp_56520 : SumProdStruct := h1 v.poly
  have h_step_hyp_37386 : Regular2 := h2 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992
  have h_step_hyp_50008 : IsArtinGaloisNeZeroPred20 := h3 k.polynomial_rings_mem_of_has_deriv_deriv_lem v h_step_hyp_37386
  have h_step_hyp_63008 : IsArtinGaloisLePred6 := h4 k.polynomial_rings_mem_of_has_deriv_deriv_lem v v.val_fld_5476 h_step_hyp_56520 h_step_hyp_37386
  have points' : PointBounds := h5 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.val_fld_5240 h_step_hyp_37386 h_step_hyp_50008 h_step_hyp_63008
  have h_step_hyp_31254 : ConvexMeasureNs44 := core_arithmetic_eq_lem_23628 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992
  have h_step_hyp_10122 : PolynomialRingsNs74 := h7 t.polynomial_rings_eq_lem_4394 points'
  have h_step_hyp_29222 : IsSumIffPred := h_dvd_hyp_98 k.polynomial_rings_mem_of_has_deriv_deriv_lem t h_step_hyp_37386 points'
  have h_step_hyp_34304 : IsFinPlaceFinrankExistsPred2 := h_eq_hyp_32 l.1 t points' h_step_hyp_29222
  have h_step_hyp_29784 : IsArtinGaloisEqPred768 := h_step_hyp_48100 t
  have h_step_hyp_36874 : ArtinGaloisStruct340 := h_step_hyp_13094 t h_step_hyp_29784
  have prop_fld_1704 : Tangent2 := h12 t.polynomial_rings_eq_lem_4394
  have h_step_hyp_59290 : ArtinGaloisStruct388 := h13 k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have volume' : CoreArithmeticNs56 := h_step_hyp_27294 k.val_fld_1726 l.2.1 t points'
  have h_eq_hyp_5642 : CoreArithmeticNs1034 := h_norm_lt_hyp_10 k n l.1 l.2.2.1 f h_step_hyp_34304 prop_fld_1704 h_step_hyp_59290 volume'
  have h_step_hyp_34916 : IsArtinGaloisEventuallyPred16 := h_norm_lt_hyp_22 s
  have inner' : ArtinGaloisDegreeNs := h_le_hyp_4630 t s h_step_hyp_36874 prop_fld_1704 h_eq_hyp_5642 h_step_hyp_34916
  have h_step_hyp_44944 : IsFinrankLePred := h_step_hyp_41014 v.val_fld_5240 p
  have h_step_hyp_18220 : CoreArithmeticNs202 := h_eq_hyp_1574 p h_step_hyp_44944
  have h_step_hyp_47826 : CombinatoricsGraphNs72 := h_le_hyp_11598 p h_step_hyp_44944
  have h_step_hyp_44348 : IsArtinGaloisEqPred412 := h21 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992 t.polynomial_rings_eq_lem_4394
  have level' : CoreArithmeticNs172 := h_step_hyp_13280 t s h_step_hyp_31254 h_step_hyp_36874 h_step_hyp_44348
  have h_step_hyp_57998 : IsArtinGaloisExistsPred464 := h23 p t.polynomial_rings_eq_lem_4394 points' h_step_hyp_31254 h_step_hyp_44944 h_step_hyp_47826 h_step_hyp_44348 level'
  have upper' : IsLogHeightDiscrFinrankExistsPred14 := h_le_hyp_12202 t.polynomial_rings_eq_lem_4394 points' h_step_hyp_10122 h_step_hyp_34304 h_step_hyp_44944 h_step_hyp_44348
  have h_step_hyp_27162 : FinrankStruct2 := h_le_hyp_6742 k.polynomial_rings_mem_of_has_deriv_deriv_lem k.val_fld_4818
  have h_step_hyp_25320 : IsArtinGaloisExistsPred420 := h_step_hyp_31432 k.polynomial_rings_mem_of_has_deriv_deriv_lem v.coreArithmeticDef_992 h_step_hyp_37386
  have val_fld_3988 : IsSchemesCurvesEqPred78 := h_eq_hyp_3496 k.polynomial_rings_mem_of_has_deriv_deriv_lem v v.val_fld_5476 h_step_hyp_37386
  have h_step_hyp_60602 : IsMatrixDetExistsPred2 := h_eq_hyp_7938 t.polynomial_rings_eq_lem_4394 h_step_hyp_25320 val_fld_3988
  have first' : WittSubspaceNs1036 := h_step_hyp_53966 s h_step_hyp_27162 h_step_hyp_60602
  have down' : SchemesCurvesNs42 := h_le_hyp_10858 s
  have up' : CoreArithmeticNs3786 := h31 k.polynomial_rings_mem_of_has_deriv_deriv_lem s h_step_hyp_60602
  have core_arithmetic_eq_lem_24812 : WittSubspaceNs60 := h32 s h_step_hyp_60602 down'
  have close' : CoreArithmeticNs3040 := h_step_hyp_36580 t s points' h_step_hyp_31254 h_step_hyp_36874 down'
  have start' : IsMatrixLinearExistsPred472 := complex_analytic_lt_lem_12 p t s first' down' core_arithmetic_eq_lem_24812 close'
  have h_step_hyp_62624 : CoreArithmeticNs3330 := h_step_hyp_20874 s h_step_hyp_31254 h_step_hyp_10122
  have h_step_hyp_30390 : CombinatoricsGraphNs26 := h_eq_hyp_8478 l.1 s points' h_step_hyp_31254 h_step_hyp_10122
  have h_step_hyp_23648 : CoreArithmeticNs94 := h_dvd_hyp_30 p s prop_fld_1704 h_step_hyp_34916 inner' h_step_hyp_18220 upper' up' h_step_hyp_62624 h_step_hyp_30390
  have second' : WittSubspaceNs4 := h_le_hyp_14880 l.2.2.2 level' start' h_step_hyp_23648
  have h_step_hyp_17116 : SchemesCurvesGaloisNs := h_eq_hyp_7130 p h_step_hyp_57998 second'
  ⟨h_step_hyp_17116, second'⟩

end Arithmetic2.Parshin.Data2
