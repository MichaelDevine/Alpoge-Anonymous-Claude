import Proofs.SchemesCurves.SmoothCurveAbelianHeightsNs2

namespace Arithmetic2.SmoothCurve

structure PolynomialRingsStruct232 : Prop extends CoreArithmeticStruct334, CoreArithmeticStruct306 where
  val_fld_1172 : IsFinrankIffPred10
  polynomial_rings_le_lem_78 : WittSubspaceVanishingNs2

theorem CoreArithmeticNs2310.core_arithmetic_eq_lem_136 (s : CoreArithmeticNs2310) (b : CoreArithmeticStruct334) : PolynomialRingsStruct232 := ⟨b, s.top b, s.val_fld_4928 b, s.val_fld_354 b⟩

def IsMatrixLinearEqPred1198 : Prop := PolynomialRingsStruct232 → MatrixLinearNs118
def IsCoreArithmeticEqPred2302 : Prop := PolynomialRingsStruct232 → MatrixLinearNs118 → LinearRecurrenceNs140
def IsCoreArithmeticEqPred2362 : Prop := PolynomialRingsStruct232 → LinearRecurrenceNs140 → IsSchemesCurvesLtPred18
def IsCoreArithmeticEqPred2080 : Prop := PolynomialRingsStruct232 → SchemesCurvesStruct102
def IsMatrixLinearExistsPred340 : Prop := PolynomialRingsStruct232 → IsArtinGaloisLePred26
def IsCoreArithmeticEqPred972 : Prop := PolynomialRingsStruct232 → Chain2
def IsCoreArithmeticEqPred248 : Prop := PolynomialRingsStruct232 → IsSchemesCurvesLtPred18 → Chain2 → IsDerivIffPred
def IsCoreArithmeticEqPred1094 : Prop := PolynomialRingsStruct232 → IsArtinGaloisLePred26 → Chain2 → IsDerivIffPred2
def IsCoreArithmeticEqPred2172 : Prop := PolynomialRingsStruct232 → IsArtinGaloisLePred26 → IsSchemesCurvesIffPred6
def IsCoreArithmeticEqPred472 : Prop := PolynomialRingsStruct232 → IsArtinGaloisLePred26 → Chain2 → IsSchemesCurvesIffPred6 → ArtinGaloisRegularNs
def IsCoreArithmeticEqPred1448 : Prop := PolynomialRingsStruct232 → IsArtinGaloisLePred26 → Chain2 → IsSchemesCurvesIffPred6 → ArtinGaloisRegularNs → IsDerivValIffPred
def IsCoreArithmeticEqPred2294 : Prop := PolynomialRingsStruct232 → CoeffStruct20
def IsCoreArithmeticEqPred1370 : Prop := PolynomialRingsStruct232 → IsSchemesCurvesEqPred230
def IsCoreArithmeticEqPred82 : Prop := PolynomialRingsStruct232 → IsSchemesCurvesEqPred230 → IsSchemesCurvesIffPred42
def IsCoreArithmeticEqPred622 : Prop := PolynomialRingsStruct232 → SchemesCurvesStruct134
def IsCoreArithmeticEqPred86 : Prop := PolynomialRingsStruct232 → InjStruct60
def IsCoreArithmeticEqPred1712 : Prop := PolynomialRingsStruct232 → IsSchemesCurvesLtPred18 → SchemesCurvesStruct102 → IsArtinGaloisLePred26 → CoeffStruct20 → BijStruct
def IsCoreArithmeticEqPred2908 : Prop := PolynomialRingsStruct232 → IsSchemesCurvesIffPred42 → SchemesCurvesStruct134 → InjStruct60 → SchemesCurvesStruct40
def IsCoreArithmeticEqPred698 : Prop := PolynomialRingsStruct232 → SchemesCurvesStruct102 → Chain2 → IsDerivIffPred → IsDerivIffPred2 → IsDerivValIffPred →
  CoeffStruct20 → SchemesCurvesStruct120
def IsCoreArithmeticEqPred2472 : Prop := PolynomialRingsStruct232 → InjStruct60 → SchemesCurvesStruct40 → SchemesCurvesStruct120 → IsSchemesCurvesIffPred8

structure CoreArithmeticNs3074 : Prop where
  val_fld_2908 : IsMatrixLinearEqPred1198
  val_fld_5284 : IsCoreArithmeticEqPred2302
  val_fld_4976 : IsCoreArithmeticEqPred2362
  val_fld_6654 : IsCoreArithmeticEqPred2080
  val_fld_6274 : IsMatrixLinearExistsPred340
  val_fld_6494 : IsCoreArithmeticEqPred972
  val_fld_5138 : IsCoreArithmeticEqPred248
  val_fld_1750 : IsCoreArithmeticEqPred1094
  val_fld_5434 : IsCoreArithmeticEqPred2172
  val_fld_4504 : IsCoreArithmeticEqPred472
  val_fld_198 : IsCoreArithmeticEqPred1448
  val_fld_5360 : IsCoreArithmeticEqPred2294
  val_fld_608 : IsCoreArithmeticEqPred1370
  val_fld_5066 : IsCoreArithmeticEqPred82
  val_fld_1986 : IsCoreArithmeticEqPred622
  val_fld_3916 : IsCoreArithmeticEqPred86
  val_fld_1258 : IsCoreArithmeticEqPred1712
  val_fld_4238 : IsCoreArithmeticEqPred2908
  val_fld_2272 : IsCoreArithmeticEqPred698
  val_fld_5450 : IsCoreArithmeticEqPred2472

structure CoreArithmeticStruct288 : Prop where
  core_arithmetic_eq_lem_11654 : BijStruct
  core_arithmetic_eq_lem_21906 : SchemesCurvesStruct40
  core_arithmetic_eq_lem_5060 : SchemesCurvesStruct120
  val_fld_6582 : IsSchemesCurvesIffPred8
  val_fld_1562 : InjStruct60

theorem CoreArithmeticNs3074.top (s : CoreArithmeticNs3074) (b : PolynomialRingsStruct232) : CoreArithmeticStruct288 :=
  have branch' := s.val_fld_2908 b
  have h_eq_hyp_3194 := s.val_fld_5284 b branch'
  have h_eq_hyp_466 := s.val_fld_4976 b h_eq_hyp_3194
  have h_eq_hyp_5464 := s.val_fld_6654 b
  have h_eq_hyp_3840 := s.val_fld_6274 b
  have deriv_sum_eq_of_mvpoly_poly_lem_62 := s.val_fld_6494 b
  have h_eq_hyp_650 := s.val_fld_5138 b h_eq_hyp_466 deriv_sum_eq_of_mvpoly_poly_lem_62
  have h_eq_hyp_6596 := s.val_fld_1750 b h_eq_hyp_3840 deriv_sum_eq_of_mvpoly_poly_lem_62
  have h_eq_hyp_8528 := s.val_fld_5434 b h_eq_hyp_3840
  have h_eq_hyp_942 := s.val_fld_4504 b h_eq_hyp_3840 deriv_sum_eq_of_mvpoly_poly_lem_62 h_eq_hyp_8528
  have h_eq_hyp_5830 := s.val_fld_198 b h_eq_hyp_3840 deriv_sum_eq_of_mvpoly_poly_lem_62 h_eq_hyp_8528 h_eq_hyp_942
  have h_eq_hyp_2292 := s.val_fld_5360 b
  have h_eq_hyp_3592 := s.val_fld_608 b
  have h_eq_hyp_4956 := s.val_fld_5066 b h_eq_hyp_3592
  have h_eq_hyp_8102 := s.val_fld_1986 b
  have h_eq_hyp_8888 := s.val_fld_3916 b
  have h_eq_hyp_4858 := s.val_fld_1258 b h_eq_hyp_466 h_eq_hyp_5464 h_eq_hyp_3840 h_eq_hyp_2292
  have h_eq_hyp_9736 := s.val_fld_4238 b h_eq_hyp_4956 h_eq_hyp_8102 h_eq_hyp_8888
  have h_eq_hyp_8962 := s.val_fld_2272 b h_eq_hyp_5464 deriv_sum_eq_of_mvpoly_poly_lem_62 h_eq_hyp_650 h_eq_hyp_6596 h_eq_hyp_5830
    h_eq_hyp_2292
  have h_eq_hyp_124 := s.val_fld_5450 b h_eq_hyp_8888 h_eq_hyp_9736 h_eq_hyp_8962
  ⟨h_eq_hyp_4858, h_eq_hyp_9736, h_eq_hyp_8962, h_eq_hyp_124, h_eq_hyp_8888⟩

end Arithmetic2.SmoothCurve
