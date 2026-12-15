import Proofs.ArtinGalois.DMvpolyPoly276

open SmoothHypersurfaces ProjectiveVarieties.B

namespace ProjectiveVarieties.D

structure CoreArithmeticStruct316 : Prop extends CoreArithmeticNs14 where
  val_fld_5140 : IsPolynomialRingsIffPred42
  val_fld_1660 : SmoothHypersurfaces.ArtinGaloisStruct560
  witt_subspace_eq_of_mvpoly_poly_lem_350 : W.CoreArithmeticNs134
  val_fld_3058 : W.IsMatrixLinearExistsPred548

structure CoreArithmeticStruct100 : Prop extends PolynomialRingsStruct298 where
  val_fld_6150 : IsPolynomialRingsMemPred24
  val_fld_3558 : IsPolynomialRingsEqPred734
  val_fld_4734 : IsAbelianHeightsExistsPred240
  val_fld_1260 : IsPrimeExistsPred184
  val_fld_4018 : IsMvpolyPolyExistsPred118
  ideal_det_eq_lem_2 : ArtinGaloisNs490
  val_fld_30 : IsAbelianHeightsExistsPred70
  val_fld_1512 : PolynomialRingsStruct240

structure CoreArithmeticStruct484 : Prop where
  val_fld_200 : CoreArithmeticStruct316 → LogHeightFinrankSumStruct4 → LogHeightDiscrFinrankStruct2 → MvpolyPolyMatrixStruct32
  val_fld_4096 : CoreArithmeticStruct316 → IsMvpolyPolyEqZeroPred36
  val_fld_3146 : CoreArithmeticStruct316 → IsMvpolyPolyAbsExistsPred6
  val_fld_5380 : CoreArithmeticStruct316 → IsMvpolyPolyAbsExistsPred6 → IsMvpolyPolyExistsPred130
  summand : CoreArithmeticStruct316 → IsIdealSubmoduleCardIffPred
  content : CoreArithmeticStruct316 → IsIdealSubmoduleCardIffPred → IsPrimeExistsPred
  proper : CoreArithmeticStruct316 → IsPolynomialRingsPropPred2
  val_fld_4168 : CoreArithmeticStruct316 → IsPolynomialRingsPropPred2 → IsSubmoduleIffPred30
  val_fld_5824 : CoreArithmeticStruct316 → IsIdealMemPred20
  val_fld_4916 : CoreArithmeticStruct316 → IsIdealSubmoduleCardIffPred → IsArtinGaloisMemPred18
  val_fld_2768 : CoreArithmeticStruct316 → IsPrimeExistsPred → IsPolynomialRingsPropPred2 → IsIdealMemPred20 → IsArtinGaloisExistsPred102
  val_fld_5698 : CoreArithmeticStruct316 → IsIdealSubmoduleCardIffPred → IsSubmoduleIffPred30 → IsIdealMemPred20 → IsArtinGaloisMemPred18 → IsArtinGaloisExistsPred102 → IsIdealExistsPred20
  IsAbsEqPred26 : CoreArithmeticStruct316 → IsMvpolyPolyEqZeroPred36 → IsMvpolyPolyMatrixIffPred12
  val_fld_3170 : CoreArithmeticStruct316 → IsMvpolyPolyCoeffExistsPred36
  prop_fld_1506 : CoreArithmeticStruct316 → (∀ a, 0 < a → MatrixLinearNs206 a 0) → IsTensorLiouvilleEventuallyPred6 → ProjectiveVarieties.PolynomialRingsNs368 → IsPolynomialRingsEqPred1536 → ∀ a, 0 < a → IsMvpolyPolyCoeffExistsPred2 a 0
  prop_fld_2378 : CoreArithmeticStruct316 → IsMatrixLinearExistsPred146 → IsMvpolyPolyEqPred72 → ∀ a b, 0 < a → 0 < b → IsMvpolyPolyCoeffExistsPred2 a b
  val_fld_620 : CoreArithmeticStruct316 → MvpolyPolyMatrixStruct32 → IsMvpolyPolyExistsPred130 → IsMvpolyPolyMatrixIffPred12 → IsMvpolyPolyCoeffExistsPred36 → IsArtinGaloisExistsPred118
  val_fld_1274 : CoreArithmeticStruct316 → IsAbsEqPred38
  val_fld_2812 : CoreArithmeticStruct316 → IsMatrixValExistsPred
  val_fld_1362 : CoreArithmeticStruct316 → IsMatrixValExistsPred → IsValExistsPred76
  val_fld_538 : CoreArithmeticStruct316 → IsAbsEqPred38 → IsValExistsPred76 → IsMvpolyPolyExistsPred192
  linear : CoreArithmeticStruct316 → IsIdealExistsPred20 → IsArtinGaloisExistsPred118 → IsMvpolyPolyExistsPred192 → ∀ a b, 0 < a → IsMvpolyPolyCoeffExistsPred2 a b → CoreArithmeticNs3902.PolynomialRingsNs100 a b

structure CoreArithmeticStruct486 : Prop where
  val_fld_4060 : CoreArithmeticStruct100 → ValAbsSumStruct2 → PolynomialRingsStruct198
  polynomial_rings_eq_of_mvpoly_poly_lem_238 : CoreArithmeticStruct100 → IsMvpolyPolyEqZeroPred36 → IsMvpolyPolyIffPred40
  val_fld_6164 : CoreArithmeticStruct100 → IsIdealSubmoduleCardIffPred → IsSubmoduleIffPred30 → IsIdealExistsPred52
  val_fld_1190 : CoreArithmeticStruct100 → IsMvpolyPolyExistsPred198
  val_fld_5584 : CoreArithmeticStruct100 → IsPolynomialRingsExistsPred294 → IsMvpolyPolyEqPred72 → MvpolyPolyMatrixStruct32 → IsMvpolyPolyExistsPred130 → IsMvpolyPolyIffPred40 → IsIdealExistsPred52 → IsMvpolyPolyExistsPred198 → IsIdealExistsPred22
  components : CoreArithmeticStruct100 → MatrixLinearNs1894
  val_fld_5264 : CoreArithmeticStruct100 → IsPrimeExistsPred → IsArtinGaloisExistsPred188
  val_fld_5786 : CoreArithmeticStruct100 → IsPrimeExistsPred → IsPolynomialRingsPropPred2 → IsArtinGaloisEqPred1808
  val_fld_2400 : CoreArithmeticStruct100 → IsValExistsPred74
  val_fld_3314 : CoreArithmeticStruct100 → ValStruct26
  val_fld_1146 : CoreArithmeticStruct100 → IsArtinGaloisExistsPred188 → IsArtinGaloisEqPred1808 → IsValExistsPred74 → ValStruct26 → IsIdealCardValMemPred
  core_arithmetic_eq_lem_6186 : CoreArithmeticStruct100 → IsIdealExistsPred22 → MatrixLinearNs1894 → IsIdealCardValMemPred → CoreArithmeticNs3902.General

theorem abelian_heights_eq_lem_2838 (o : CoreArithmeticStruct316) (q : CoreArithmeticStruct484) (h_step_hyp_10030 : LogHeightFinrankSumStruct4) (h_step_hyp_55440 : LogHeightDiscrFinrankStruct2) :
    ∀ a b, 0 < a → IsMvpolyPolyCoeffExistsPred2 a b → CoreArithmeticNs3902.PolynomialRingsNs100 a b :=
  have h_eq_hyp_7098 := q.val_fld_200 o h_step_hyp_10030 h_step_hyp_55440
  have h_eq_hyp_8258 := q.val_fld_4096 o
  have h_eq_hyp_20 := q.val_fld_3146 o
  have h_eq_hyp_8712 := q.val_fld_5380 o h_eq_hyp_20
  have h_eq_hyp_7294 := q.summand o
  have h_eq_hyp_3144 := q.content o h_eq_hyp_7294
  have h_eq_hyp_288 := q.proper o
  have h_eq_hyp_8456 := q.val_fld_4168 o h_eq_hyp_288
  have h_eq_hyp_1712 := q.val_fld_5824 o
  have h_eq_hyp_2844 := q.val_fld_4916 o h_eq_hyp_7294
  have h_eq_hyp_5022 := q.val_fld_2768 o h_eq_hyp_3144 h_eq_hyp_288 h_eq_hyp_1712
  have h_eq_hyp_398 := q.val_fld_5698 o h_eq_hyp_7294 h_eq_hyp_8456 h_eq_hyp_1712 h_eq_hyp_2844 h_eq_hyp_5022
  have h_eq_hyp_2518 := q.IsAbsEqPred26 o h_eq_hyp_8258
  have h_eq_hyp_876 := q.val_fld_3170 o
  have h_eq_hyp_9830 := q.val_fld_620 o h_eq_hyp_7098 h_eq_hyp_8712 h_eq_hyp_2518 h_eq_hyp_876
  have h_eq_hyp_7858 := q.val_fld_1274 o
  have h_eq_hyp_7526 := q.val_fld_2812 o
  have h_eq_hyp_6760 := q.val_fld_1362 o h_eq_hyp_7526
  have h_eq_hyp_5402 := q.val_fld_538 o h_eq_hyp_7858 h_eq_hyp_6760
  have h_eq_hyp_5948 := q.linear o h_eq_hyp_398 h_eq_hyp_9830 h_eq_hyp_5402
  h_eq_hyp_5948

theorem core_arithmetic_prop_lem_1172 (o : CoreArithmeticStruct316) (o' : CoreArithmeticStruct100) (q : CoreArithmeticStruct484) (q' : CoreArithmeticStruct486) (h_step_hyp_10030 : LogHeightFinrankSumStruct4) (h_step_hyp_55440 : LogHeightDiscrFinrankStruct2)
    (h_step_hyp_12060 : IsPolynomialRingsExistsPred294) (h_step_hyp_42888 : IsMvpolyPolyEqPred72) : CoreArithmeticNs3902.General :=
  have h_eq_hyp_7098 := q.val_fld_200 o h_step_hyp_10030 h_step_hyp_55440
  have h_eq_hyp_8258 := q.val_fld_4096 o
  have h_eq_hyp_20 := q.val_fld_3146 o
  have h_eq_hyp_8712 := q.val_fld_5380 o h_eq_hyp_20
  have h_eq_hyp_7294 := q.summand o
  have h_eq_hyp_3144 := q.content o h_eq_hyp_7294
  have h_eq_hyp_288 := q.proper o
  have h_eq_hyp_8456 := q.val_fld_4168 o h_eq_hyp_288
  have h_eq_hyp_6808 := q'.polynomial_rings_eq_of_mvpoly_poly_lem_238 o' h_eq_hyp_8258
  have h_eq_hyp_5650 := q'.val_fld_6164 o' h_eq_hyp_7294 h_eq_hyp_8456
  have h_eq_hyp_8772 := q'.val_fld_1190 o'
  have h_eq_hyp_716 := q'.val_fld_5584 o' h_step_hyp_12060 h_step_hyp_42888 h_eq_hyp_7098 h_eq_hyp_8712 h_eq_hyp_6808 h_eq_hyp_5650 h_eq_hyp_8772
  have h_eq_hyp_2450 := q'.components o'
  have h_eq_hyp_4698 := q'.val_fld_5264 o' h_eq_hyp_3144
  have h_eq_hyp_8972 := q'.val_fld_5786 o' h_eq_hyp_3144 h_eq_hyp_288
  have h_eq_hyp_3400 := q'.val_fld_2400 o'
  have h_eq_hyp_3376 := q'.val_fld_3314 o'
  have h_eq_hyp_1256 := q'.val_fld_1146 o' h_eq_hyp_4698 h_eq_hyp_8972 h_eq_hyp_3400 h_eq_hyp_3376
  have h_eq_hyp_4142 := q'.core_arithmetic_eq_lem_6186 o' h_eq_hyp_716 h_eq_hyp_2450 h_eq_hyp_1256
  h_eq_hyp_4142

end ProjectiveVarieties.D
