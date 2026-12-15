import Proofs.SchemesCurves.SchemePolynomialRingsEq
import Proofs.SchemesCurves.SchemeZmodZmod
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart7
import Proofs.SchemesCurves.SchemeConvexMeasureMem
import Proofs.SchemesCurves.SchemeBasisSchemesCurvesMem
import Proofs.SchemesCurves.SchemeMatrixLinearEq
import Proofs.SchemesCurves.SchemeCoreArithmeticEq
import Proofs.SchemesCurves.SchemeConst
import Proofs.SchemesCurves.SchemeSchemesCurvesMem
import Proofs.SchemesCurves.SchemeSchemesCurvesFinite
import Proofs.SchemesCurves.SchemeIdealIffFin
import Proofs.SchemesCurves.SchemeMatrixLinear4
import Proofs.SchemesCurves.SchemeGaloisEq16
import Proofs.SchemesCurves.SchemeSchemesCurves692
import Proofs.SchemesCurves.SchemeConvexMeasureLe
import Proofs.SchemesCurves.SchemeSumLe172
import Proofs.SchemesCurves.SchemeSchemesCurves1646
import Proofs.SchemesCurves.SchemeSchemesCurvesEq
import Proofs.SchemesCurves.SchemeEq
import Proofs.SchemesCurves.SchemeInfPlaceProd
import Proofs.SchemesCurves.SchemeSchemesCurvesIff
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart8
import Proofs.SchemesCurves.SchemeGalois
import Proofs.SchemesCurves.SchemeOrdArtinGaloisEq
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart3
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart4
import Proofs.MatrixLinear.SchemeMvpolyPolyStruct6
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart9

namespace Arithmetic2.Parshin.Scheme

structure CoreArithmeticNs2976 : Prop where
  val_fld_6100 : SchemesCurvesStruct162
  val_fld_3984 : IsSchemesCurvesLePred4
  galois_finrank_exists_lem_2 : PolynomialRingsNs24
  val_fld_5086 : IsSchemesCurvesIffPred38
  val_fld_4454 : IsFinrankLinIndepSubmoduleIffPred
  val_fld_5466 : SchemesCurvesStruct98
  val_fld_6662 : SchemesCurvesStruct124
  val_fld_5400 : IsMvpolyPolyFinrankIffPred
  tower : TowerConstants
  artin_galois_iff_of_mvpoly_poly_lem_72 : WittSubspaceNs1084
  val_fld_5884 : IsFinPlaceIffPred2
  scheme_eq_lem_232 : SchemesCurvesStruct48

theorem core_arithmetic_eq_lem_304 (k : SchemesCurvesStruct36) (c : CoreArithmeticNs3662.LinearRecurrenceNs64) : CoreArithmeticNs2976 :=
  have h_step_hyp_1316 : ArtinGaloisCoreNs := SchemesCurvesNs104
  have h_step_hyp_47698 : InjStruct12 := schemes_curves_eq_lem_3270 k
  have h_step_hyp_24854 : IdealPrimeStruct12 := schemes_curves_eq_lem_2636 k
  have h_step_hyp_9962 : LinIndepCardStruct := SchemesCurvesNs940
  have h_step_hyp_54912 : CardNatDegStruct := SchemesCurvesNs272 k h_step_hyp_1316
  have h_step_hyp_3078 : CombinatoricsGraphNs40 := SchemesCurvesNs380 h_step_hyp_1316 h_step_hyp_54912
  have h_step_hyp_63292 : CombinatoricsGraphNs42 := SchemesCurvesNs328
  have h_step_hyp_15978 : MvpolyPolyAbsStruct2 := SchemesCurvesNs784
  have h_step_hyp_22102 : Closed2 := SchemesCurvesNs298 h_step_hyp_1316 h_step_hyp_15978
  have h_step_hyp_31878 : CoreArithmeticNs1128 := SchemesCurvesNs626
  have h_step_hyp_17864 : SchemeStruct70 := SchemesCurvesNs482 k
  have h_step_hyp_61018 : ConvexMeasureNs1584 := SchemesCurvesNs612 k h_step_hyp_1316 h_step_hyp_47698 h_step_hyp_24854 h_step_hyp_31878 h_step_hyp_17864
  have h_step_hyp_19814 : WittSubspaceNs1084 := SchemesCurvesNs682 k h_step_hyp_1316 h_step_hyp_9962 h_step_hyp_61018
  have h_step_hyp_26162 : SchemesCurvesStruct48 := SchemesCurvesNs428 k h_step_hyp_1316
  have h_step_hyp_41242 : SchemesCurvesStruct162 := SchemesCurvesNs404 k
  have h_step_hyp_28870 : PolynomialRingsNs24 := galois_eq_lem_8 k
  have h_step_hyp_53536 : IsSchemesCurvesIffPred38 := SchemesCurvesOrdNs c k
  have h_step_hyp_58160 : IsFinrankLinIndepSubmoduleIffPred := SchemesCurvesNs664 c h_step_hyp_28870 h_step_hyp_53536
  have h_step_hyp_34192 : SchemesCurvesStruct98 := SchemesCurvesNs652
  have h_step_hyp_50698 : IsSumIffPred22 := matrix_linear_eq_lem_3980 h_step_hyp_1316 h_step_hyp_15978 h_step_hyp_28870 h_step_hyp_34192
  have h_step_hyp_7436 : IsFinPlaceIffPred2 := SchemesCurvesBasisNs h_step_hyp_1316 h_step_hyp_3078 h_step_hyp_63292 h_step_hyp_22102 h_step_hyp_58160 h_step_hyp_50698
  have h_step_hyp_6024 : IsPolyNormIntegralLePred2 := SchemesCurvesNs628 k
  have h_step_hyp_33566 : IsSchemesCurvesLePred4 := SchemesCurvesNs820 c k h_step_hyp_6024
  have h_step_hyp_31514 : IsMvpolyPolyFinrankIffPred := SchemesCurvesNs946 h_step_hyp_28870
  have h_step_hyp_13462 : SchemesCurvesStruct124 := schemes_curves_eq_lem_2322 k
  have h_step_hyp_37874 : TowerConstants := SchemesCurvesNs382 c k
  ⟨h_step_hyp_41242, h_step_hyp_33566, h_step_hyp_28870, h_step_hyp_53536, h_step_hyp_58160, h_step_hyp_34192, h_step_hyp_13462,
    h_step_hyp_31514, h_step_hyp_37874, h_step_hyp_19814, h_step_hyp_7436, h_step_hyp_26162⟩

theorem done : SchemesCurvesStruct36 → CoreArithmeticNs3662.LinearRecurrenceNs64 → (∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g) → IsAbelianHeightsExistsPred270 → IsPrimeSpectrumFinrankLogExistsPred :=
  polynomial_rings_eq_lem_56 SchemesCurvesNs104 schemes_curves_eq_lem_3270 schemes_curves_eq_lem_2636 SchemesCurvesNs940 SchemesCurvesNs272 SchemesCurvesNs380 SchemesCurvesNs328 SchemesCurvesNs784 SchemesCurvesNs298 SchemesCurvesNs626
    SchemesCurvesNs482 SchemesCurvesNs612 SchemesCurvesNs682 SchemesCurvesNs428 SchemesCurvesNs404 galois_eq_lem_8 SchemesCurvesOrdNs SchemesCurvesNs664 SchemesCurvesNs652 matrix_linear_eq_lem_3980 SchemesCurvesBasisNs SchemesCurvesNs628
    SchemesCurvesNs820 SchemesCurvesNs946 schemes_curves_eq_lem_2322 SchemesCurvesNs382 SchemesCurvesNs488

end Arithmetic2.Parshin.Scheme
