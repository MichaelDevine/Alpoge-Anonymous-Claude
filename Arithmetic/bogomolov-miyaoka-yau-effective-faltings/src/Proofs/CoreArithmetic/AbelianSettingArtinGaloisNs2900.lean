import Proofs.PolynomialRings.AbelianSettingPolynomialRingsNs1340
import Proofs.ArtinGalois.LogCotangentMvpolyPolyIdeal
import Proofs.ArtinGalois.LogCotangentMvpolyPolyEqPart2
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs708

namespace AbelianSetting

open Corollaries.LogCotangent Arithmetic2.V.EffectiveForm

def ArtinGaloisNs2900 : Prop := SchemesCurvesNs398 → WittSubspaceNs72 → SchemesCurvesNs708 →
  ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyLePred48 G → IsMvpolyPolyEqPred106 G → IsMvpolyPolyNeZeroPred32 G'

def IsCoreArithmeticEqPred1862 : Prop := SchemesCurvesNs398 → WittSubspaceNs72 → SchemesCurvesNs708 →
  ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyLePred48 G → IsDiscrFinrankLogExistsPred20 G (wittSubspaceDef_390 G) → IsMvpolyPolyExistsPred144 G'

def ArtinGaloisNs1722 : Prop := SchemesCurvesNs398 → WittSubspaceNs72 → SchemesCurvesNs708 → MvpolyPolyStruct232 →
  MvpolyPolyStruct224 → ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyLePred48 G → IsMvpolyPolyEqPred10 G (wittSubspaceDef_390 G) → IsMvpolyPolyExistsPred180 G'

def IsCoreArithmeticEqPred1510 : Prop := SchemesCurvesNs398 → SchemesCurvesNs668 → WittSubspaceNs72 → SchemesCurvesNs708 → MvpolyPolyStruct232 →
  MvpolyPolyStruct224 → ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyLePred48 G → IsMvpolyPolyEqPred44 G (wittSubspaceDef_390 G) → IsMvpolyPolyClosedExistsPred2 G'

def ArtinGaloisNs888 : Prop := AdditionLawsExist → IsMvpolyPolyExistsPred256

end AbelianSetting
