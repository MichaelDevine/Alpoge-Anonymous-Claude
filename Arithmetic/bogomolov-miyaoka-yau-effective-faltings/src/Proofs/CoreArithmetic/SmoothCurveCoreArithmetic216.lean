import Proofs.CoreArithmetic.SmoothCurveCoreArithmetic2590Part2
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart17
import Proofs.ArtinGalois.SmoothCurveArtinGaloisEqPart3
import Proofs.SchemesCurves.SmoothCurveTransfer
import Proofs.MatrixLinear.SmoothCurveMatrixLinearEqPart3
import Proofs.SchemesCurves.SmoothCurveConvexMeasureLe
import Proofs.ArtinGalois.SmoothCurveMatrixIff
import Proofs.CoreArithmetic.SmoothCurveCoeffEq1028
import Proofs.SchemesCurves.SmoothCurveWittSubspaceMem
import Proofs.SchemesCurves.SmoothCurveSchemesCurvesEqPart12
import Proofs.SchemesCurves.SmoothCurveArtinGaloisEq
import Proofs.SchemesCurves.SmoothCurveWittSubspaceLe
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticMemPart2
import Proofs.ArtinGalois.SmoothCurveConvexMeasureLe
import Proofs.ArtinGalois.SmoothCurveArtinGaloisEqPart4
import Proofs.ArtinGalois.SmoothCurveGaussMatrixLinearNs120
import Proofs.ArtinGalois.SmoothCurveDiscrEq74
import Proofs.ArtinGalois.SmoothCurveArtinGaloisNe
import Proofs.WittSubspace.SmoothCurveDetEq278
import Proofs.SchemesCurves.SmoothCurveSchemesCurves192
import Proofs.CoreArithmetic.SmoothCurveDiscrDerivCoprime
import Proofs.ArtinGalois.SmoothCurveArtinGalois40
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart9
import Proofs.CoreArithmetic.SmoothCurveTransfer
import Proofs.CoreArithmetic.SmoothCurveIff92
import Proofs.MatrixLinear.SmoothCurveTensorLiouvilleEq
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticFinite
import Proofs.ArtinGalois.SmoothCurveArtinGaloisMemPart3
import Proofs.SchemesCurves.SmoothCurveLt144
import Proofs.MatrixLinear.SmoothCurveMatrixLinearExists
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticMem
import Proofs.MatrixLinear.SmoothCurveLt36Part2
import Proofs.MatrixLinear.SmoothCurveLt36
import Proofs.CoreArithmetic.SmoothCurveIff102
import Proofs.SchemesCurves.SmoothCurveToW
import Proofs.WittSubspace.SmoothCurveWittSubspace140

namespace Arithmetic2.SmoothCurve

theorem core_arithmetic_prop_lem_216 : CoreArithmeticNs2310 where
  val_fld_4928 := ArtinGaloisNs2876
  val_fld_2296 := ArtinGaloisNs2230
  val_fld_6714 := artin_galois_eq_lem_3526
  val_fld_4742 := ArtinGaloisNs2580
  val_fld_2104 := CoreArithmeticNs2064
  val_fld_6498 := core_arithmetic_eq_lem_4110
  val_fld_2148 := SchemesCurvesNs862
  val_fld_3100 := MatrixLinearNs2514
  val_fld_220 := MatrixLinearNs1400
  val_fld_4208 := CoreArithmeticNs3948
  val_fld_2638 := SchemesCurvesNs832
  val_fld_3644 := MatrixLinearNs1034
  val_fld_6664 := core_arithmetic_eq_lem_24428
  val_fld_4824 := MatrixLinearNs1322
  val_fld_6254 := ArtinGaloisNs2192
  val_fld_482 := CoreArithmeticNs2972
  val_fld_3470 := CoreArithmeticNs3390
  val_fld_2992 := ArtinGaloisGaussNs4
  val_fld_5992 := ArtinGaloisNs190
  val_fld_152 := WittSubspaceNs1206
  val_fld_354 := SchemesCurvesNs942
  val_fld_4372 := SchemesCurvesNs944
  val_fld_5558 := SchemesCurvesNs284
  val_fld_6652 := SchemesCurvesNs666
  val_fld_3404 := SchemesCurvesNs638
  val_fld_240 := SchemesCurvesNs110
  val_fld_2796 := WittSubspaceNs104
  val_fld_3318 := SchemesCurvesNs728
  val_fld_142 := MatrixLinearNs592
  val_fld_2432 := ArtinGaloisNs1460
  val_fld_4220 := CoreArithmeticNs642
  val_fld_5184 := ArtinGaloisNs160
  val_fld_2830 := CoreArithmeticNs476
  val_fld_6176 := CoreArithmeticNs802

theorem core_arithmetic_eq_lem_13530 : CoreArithmeticStruct306 := core_arithmetic_prop_lem_216.top (core_arithmetic_prop_lem_2590.before core_arithmetic_eq_lem_15968)

theorem core_arithmetic_eq_lem_8334 : FinrankStruct58 := core_arithmetic_eq_lem_13530.core_arithmetic_eq_lem_8334

theorem core_arithmetic_eq_lem_3958 : IdealStruct56 := core_arithmetic_eq_lem_13530.core_arithmetic_eq_lem_3958

theorem mvpolyPolyCoeffDef : CoreArithmeticNs64 := core_arithmetic_eq_lem_13530.values

theorem core_arithmetic_eq_lem_11450 : SeparableNatDegStruct2 := core_arithmetic_eq_lem_13530.core_arithmetic_eq_lem_11450

theorem core_arithmetic_eq_lem_1640 : FinPlaceStruct := core_arithmetic_eq_lem_13530.core_arithmetic_eq_lem_1640

theorem schemesCurvesDef_848 : IsMvpolyPolyFinrankNeZeroPred8 := core_arithmetic_eq_lem_13530.schemesCurvesDef_848

end Arithmetic2.SmoothCurve
