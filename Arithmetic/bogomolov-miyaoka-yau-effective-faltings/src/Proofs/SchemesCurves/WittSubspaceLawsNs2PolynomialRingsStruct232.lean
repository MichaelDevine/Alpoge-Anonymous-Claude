import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open WittSubspaceNs2

structure PolynomialRingsStruct232 : Prop where
  polynomial_rings_mem_of_has_deriv_deriv_lem : CoreArithmeticNs3662.LinearRecurrenceNs64
  val : Val.CoreArithmeticNs134
  val_fld_4332 : Val.InjNatDegValStruct
  place : WittSubspaceNs188
  val_fld_4736 : MatrixLinearStruct278
  val_fld_2814 : IsMatrixDetSumLePred
  rat : IsLinIndepSumEqZeroPred
  scheme_eq_lem_210 : Scheme.SchemesCurvesStruct36
  change : SmoothCurve.SchemesCurvesStruct40
  val_fld_6100 : Scheme.SchemesCurvesStruct162
  val_fld_3984 : Scheme.IsSchemesCurvesLePred4
  galois_finrank_exists_lem_2 : Scheme.PolynomialRingsNs24
  val_fld_5086 : Scheme.IsSchemesCurvesIffPred38
  val_fld_4454 : Scheme.IsFinrankLinIndepSubmoduleIffPred
  val_fld_5466 : Scheme.SchemesCurvesStruct98
  val_fld_6662 : Scheme.SchemesCurvesStruct124
  val_fld_5400 : Scheme.IsMvpolyPolyFinrankIffPred
  tower : Scheme.TowerConstants
  artin_galois_iff_of_mvpoly_poly_lem_72 : Scheme.WittSubspaceNs1084
  val_fld_5884 : Scheme.IsFinPlaceIffPred2
  scheme_eq_lem_232 : Scheme.SchemesCurvesStruct48

theorem polynomial_rings_eq_lem_56 (h_eq_hyp_3728 : IsWittSubspaceEqPred526) (h_step_hyp_2182 : IsWittSubspaceEqPred94) (h_step_hyp_34324 : IsWittSubspaceEqPred788) (h_step_hyp_46590 : IsWittSubspaceEqPred1464)
    (h_step_hyp_41704 : IsWittSubspaceEqPred488) (h_eq_hyp_1392 : IsWittSubspaceEqPred110) (h_step_hyp_48692 : IsCoreArithmeticEqPred2890) (h_step_hyp_48408 : IsWittSubspaceEqPred398)
    (h_step_hyp_41100 : IsWittSubspaceEqPred340) (h_step_hyp_43006 : IsWittSubspaceEqPred1034) (h_step_hyp_8778 : IsWittSubspaceEqPred40) (h_step_hyp_22208 : IsWittSubspaceEqPred452)
    (h_step_hyp_18346 : IsWittSubspaceEqPred358) (h_step_hyp_23044 : IsWittSubspaceEqPred1154) (h_step_hyp_14936 : IsWittSubspaceEqPred852) (h_step_hyp_44238 : IsSchemeEqPred6)
    (h_step_hyp_7988 : IsSchemeEqPred14) (h_step_hyp_3902 : IsWittSubspaceEqPred1214) (h_step_hyp_34768 : IsCoreArithmeticEqPred2614) (h_step_hyp_40992 : IsSchemeEqPred16)
    (h_exists_hyp_322 : CoreArithmeticNs2410) (h_step_hyp_9608 : IsSchemeEqPred12) (h_step_hyp_59204 : IsSchemeEqPred8) (val_fld_6234 : IsCoreArithmeticEqPred2288)
    (h_step_hyp_37096 : IsWittSubspaceEqPred824) (h_step_hyp_7894 : IsSchemeLePred2) :
    PolynomialRingsStruct232 → AbelianHeightsStruct180 ∧ ((∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g) → IsFinPlaceFinrankExistsPred16 → IsPrimeSpectrumIdealNormIdealExistsPred4) := fun g =>
  have h_step_hyp_14464 : CoreArithmeticNs2422 := h_eq_hyp_3728 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val
  have h_step_hyp_22136 : MatrixDetSumStruct := h_step_hyp_2182
  have h_step_hyp_2058 : IsCardNatDegNeZeroPred := h_step_hyp_34324
  have h_step_hyp_61616 : IsWittSubspaceExistsPred210 := h_step_hyp_46590 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val g.val_fld_4736.eq h_step_hyp_2058
  have h_step_hyp_8538 : IsWittSubspaceExistsPred304 := h_step_hyp_41704 g.val g.val_fld_4332 h_step_hyp_61616
  have h_step_hyp_46446 : WittSubspaceVanishingNs2 := h_eq_hyp_1392 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val
  have h_step_hyp_9480 : ArtinGaloisNs76 := h_step_hyp_48692
  have h_step_hyp_21056 : IsNormExistsPred46 := h_step_hyp_48408 g.val h_step_hyp_61616 h_step_hyp_46446 h_step_hyp_9480
  have h_step_hyp_60756 : IsNormIntegralExistsPred := h_step_hyp_41100
  have h_step_hyp_17516 : IsNormAbsExistsPred4 := h_step_hyp_43006 g.val h_step_hyp_21056 h_step_hyp_60756
  have h_step_hyp_31536 : IsTendstoExistsPred6 := h_step_hyp_8778
  have h_step_hyp_8296 : IsInfPlaceFinrankLogExistsPred4 := h_step_hyp_22208 g.place
  have h_step_hyp_46466 : IsLinIndepMatrixDetExistsPred := h_step_hyp_18346 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val_fld_4736.eq h_step_hyp_14464 h_step_hyp_22136
  have h_step_hyp_45448 : IsMvpolyPolyFinrankExistsPred102 := h_step_hyp_23044 g.place h_step_hyp_8538 h_step_hyp_17516 h_step_hyp_31536 h_step_hyp_8296 h_step_hyp_46466
  have h_step_hyp_46918 : IsWittSubspaceExistsPred96 := h_step_hyp_14936 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.rat
  have h_step_hyp_28242 : IsWittSubspaceEqPred1348 := h_step_hyp_44238 g.scheme_eq_lem_210
  have h_step_hyp_10056 : IsWittSubspaceLePred186 := h_step_hyp_7988 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.scheme_eq_lem_210 g.val_fld_6100 g.val_fld_3984 h_step_hyp_28242
  have h_step_hyp_18738 : IsLogHeightDiscrFinrankExistsPred14 := h_step_hyp_3902 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.place g.val_fld_4736 g.val_fld_2814 h_step_hyp_14464 h_step_hyp_10056
  have h_step_hyp_16932 : IsArtinGaloisExistsPred8 :=
    h_step_hyp_34768 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.place g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_5086 g.val_fld_4454 g.val_fld_5466 g.val_fld_6662 h_step_hyp_28242
  have h_step_hyp_18720 : MvpolyPolyStruct390 := h_step_hyp_40992 g.scheme_eq_lem_210
  have h_step_hyp_54370 : Base := h_exists_hyp_322 g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_4454 g.val_fld_5400 g.tower
  have h_step_hyp_54668 : IsFinPlaceIdealValIffPred := h_step_hyp_9608 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.scheme_eq_lem_210 g.val_fld_6100 g.artin_galois_iff_of_mvpoly_poly_lem_72 g.val_fld_5884
  have h_step_hyp_38684 : ArtinGaloisDefsNs := h_step_hyp_59204 g.scheme_eq_lem_210 g.place
  have h_step_hyp_29362 : CoreArithmeticNs152 := val_fld_6234 g.change g.place h_step_hyp_45448 h_step_hyp_16932 h_step_hyp_38684
  have h_step_hyp_9112 : AbelianHeightsStruct180 :=
    h_step_hyp_37096 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.change g.place h_step_hyp_45448 h_step_hyp_46918 h_step_hyp_18738 h_step_hyp_16932 h_step_hyp_18720 h_step_hyp_54370 h_step_hyp_38684
  ⟨h_step_hyp_9112, h_step_hyp_7894 g.place g.scheme_eq_lem_232 h_step_hyp_10056 h_step_hyp_16932 h_step_hyp_54370 h_step_hyp_54668 h_step_hyp_38684 h_step_hyp_29362
    h_step_hyp_9112⟩

end Arithmetic2.Parshin.WittSubspaceLawsNs2
