import Proofs.CoreArithmetic.SchemeSettingMatrixLinearMvpoly
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart15
import Proofs.SchemesCurves.SchemeSettingWittSubspaceExists
import Proofs.SchemesCurves.SchemeSettingIdealSurjStruct2
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart13
import Proofs.SchemesCurves.SchemeSettingCoreArithmeticExists
import Proofs.MatrixLinear.SchemeSettingSplit
import Proofs.SchemesCurves.SchemeSettingIdealEq270
import Proofs.SchemesCurves.SchemeSettingWittSubspaceLe
import Proofs.SchemesCurves.SchemeSettingExtend2
import Proofs.AbelianHeights.SchemeSettingAbelianHeightsEq
import Proofs.CoreArithmetic.SchemeSettingSchemesCurvesNs474
import Proofs.SchemesCurves.SchemeSettingIrreducible

namespace Arithmetic2.Parshin.SchemeSetting

theorem core_arithmetic_eq_lem_24586 (k : ArtinGaloisNs206) : IdealSchemeStruct18 := SchemesCurvesNs904 k MatrixLinearNs1780 SchemesCurvesNs896

theorem core_arithmetic_eq_lem_22526 (k : ArtinGaloisNs206) : NodeIdentities :=
  SchemesCurvesNs938 k.convex_measure_le_lem_18 (SchemesCurvesNs218 k) (SchemesCurvesNs474 k.convex_measure_le_lem_18 (SchemesCurvesNs218 k)) MatrixLinearNs1780 (SchemesCurvesNs840 k) SchemesCurvesNs896


theorem core_arithmetic_eq_lem_15716 (k : ArtinGaloisNs206) : PrimeSpectrumIdealCardStruct :=
  SchemesCurvesNs82 k (SchemesCurvesNs218 k) (SchemesCurvesNs678 k (SchemesCurvesNs218 k)) (core_arithmetic_eq_lem_22526 k) (SchemesCurvesNs170 k.convex_measure_le_lem_18 (SchemesCurvesNs218 k) (core_arithmetic_eq_lem_22526 k))

theorem core_arithmetic_eq_lem_22692 (k : ArtinGaloisNs206) : PrimeSpectrumIdealValStruct6 := SchemesCurvesNs518 k (SchemesCurvesNs218 k) (SchemesCurvesNs678 k (SchemesCurvesNs218 k)) (core_arithmetic_eq_lem_22526 k)
  (SchemesCurvesNs170 k.convex_measure_le_lem_18 (SchemesCurvesNs218 k) (core_arithmetic_eq_lem_22526 k)) (SchemesCurvesNs962 k) (core_arithmetic_eq_lem_24586 k) (core_arithmetic_eq_lem_15716 k)

theorem core_arithmetic_eq_lem_14328 (k : ArtinGaloisNs206) : IsFinrankLePred16 := abelian_heights_eq_lem_2700 (core_arithmetic_eq_lem_22526 k) (core_arithmetic_eq_lem_22692 k)
  (SchemesCurvesNs460 k.convex_measure_le_lem_18 (SchemesCurvesNs218 k) (SchemesCurvesNs474 k.convex_measure_le_lem_18 (SchemesCurvesNs218 k)) (SchemesCurvesNs962 k))

theorem core_arithmetic_eq_lem_8238 (k : ArtinGaloisNs206) : IsSchemesCurvesLePred := abelian_heights_eq_lem_934 (core_arithmetic_eq_lem_17806 k) (core_arithmetic_eq_lem_18354 k) (core_arithmetic_eq_lem_22692 k) (core_arithmetic_eq_lem_14328 k)

theorem core_arithmetic_eq_lem_24482 (k : ArtinGaloisNs206) : IsSchemesCurvesEqPred270 := abelian_heights_eq_lem_162 (core_arithmetic_eq_lem_8238 k) (core_arithmetic_eq_lem_22692 k)

end Arithmetic2.Parshin.SchemeSetting
